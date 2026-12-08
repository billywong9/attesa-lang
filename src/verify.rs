//! The checker: type checking, effect checking, and proof obligations
//! discharged by the solver. Unproven obligations are handled according to
//! the module's strictness level.

use crate::ast::*;
use crate::ctx::{op_key, Ctx};
use crate::interp::{val_text, Interp, RunErr, Val};
use crate::smt::{parse_all, run_z3, value_text, S};
use std::collections::{HashMap, HashSet};
use std::time::Instant;

/// Names in scope while translating: solver term and base type.
type Env = HashMap<String, (String, Ty)>;

fn tenv_of(env: &Env) -> HashMap<String, Ty> {
    env.iter().map(|(k, (_, t))| (k.clone(), t.clone())).collect()
}

#[derive(Debug, Clone)]
pub struct Diag {
    pub code: &'static str,
    pub severity: &'static str,
    pub kind: &'static str,
    pub function: String,
    pub line: usize,
    pub clause: String,
    pub message: String,
    pub counterexample: Vec<(String, String)>,
    pub confirmed: Option<bool>,
    pub suggestions: Vec<String>,
}

impl Diag {
    pub fn new(
        code: &'static str,
        severity: &'static str,
        kind: &'static str,
        function: &str,
        line: usize,
        message: String,
    ) -> Diag {
        Diag {
            code,
            severity,
            kind,
            function: function.to_string(),
            line,
            clause: String::new(),
            message,
            counterexample: vec![],
            confirmed: None,
            suggestions: vec![],
        }
    }
}

#[derive(Debug, Clone)]
pub struct FnSummary {
    pub name: String,
    pub proven: usize,
    pub checked: usize,
    pub failed: usize,
    /// Error diagnostics attributed to this function, of any kind.
    pub errors: usize,
    /// Unproven obligations not reported because the function already has a
    /// confirmed failure, which is the likely cause.
    pub deferred: usize,
    pub skipped: bool,
}

/// One thing the checker had to establish, and how it turned out.
#[derive(Debug, Clone)]
pub struct ObRecord {
    pub function: String,
    pub kind: &'static str,
    pub clause: String,
    /// proven, runtime_checked, refuted, not_proven or deferred
    pub status: &'static str,
}

pub struct Report {
    pub module: String,
    pub obligations: Vec<ObRecord>,
    pub level: Level,
    pub diags: Vec<Diag>,
    pub fns: Vec<FnSummary>,
    pub examples_run: usize,
    pub examples_failed: usize,
    pub gen_ms: f64,
    pub solver_ms: f64,
    pub total_ms: f64,
}

impl Report {
    pub fn errors(&self) -> usize {
        self.diags.iter().filter(|d| d.severity == "error").count()
    }
}

/// The solver sort for a type. Declares it on first use, after anything it
/// depends on, so `ctx.decls` ends up in a valid order.
fn sort(ctx: &Ctx, t: &Ty) -> String {
    match ctx.base(t) {
        Ty::Int => "Int".into(),
        Ty::Bool => "Bool".into(),
        Ty::Float => "F64".into(),
        // Statements have no value, so this sort is never used in a formula.
        Ty::Unit => "Bool".into(),
        Ty::App(..) | Ty::Inst(..) => "Int".into(),
        Ty::Array(e, _) => {
            let es = sort(ctx, &e);
            let name = format!("A_{}", es);
            if ctx.declared.borrow_mut().insert(name.clone()) {
                ctx.decls.borrow_mut().push(format!(
                    "(declare-datatypes (({n} 0)) (((mk_{n} (len_{n} Int) (data_{n} (Array Int {es}))))))",
                    n = name,
                    es = es
                ));
            }
            name
        }
        Ty::Named(n) => {
            let name = format!("T_{}", n);
            if !ctx.declared.borrow_mut().insert(name.clone()) {
                return name;
            }
            let td = match ctx.types.get(&n) {
                Some(td) => *td,
                None => return name,
            };
            let decl = match &td.kind {
                TypeKind::Alias(_) => return name,
                TypeKind::Record(fs) => {
                    let fields: Vec<String> = fs
                        .iter()
                        .map(|(f, t)| format!("(f_{}_{} {})", n, f, sort(ctx, t)))
                        .collect();
                    format!("(declare-datatypes ((T_{} 0)) (((mk_{} {}))))", n, n, fields.join(" "))
                }
                TypeKind::Sum(vs) => {
                    let ctors: Vec<String> = vs
                        .iter()
                        .map(|v| {
                            let fields: Vec<String> = v
                                .fields
                                .iter()
                                .map(|(f, t)| format!(" (a_{}_{} {})", v.name, f, sort(ctx, t)))
                                .collect();
                            format!("(c_{}{})", v.name, fields.join(""))
                        })
                        .collect();
                    format!("(declare-datatypes ((T_{} 0)) (({})))", n, ctors.join(" "))
                }
            };
            ctx.decls.borrow_mut().push(decl);
            name
        }
    }
}

/// The opaque model of floating-point numbers: a sort and uninterpreted
/// operations. The prover can show shapes and bounds for code that uses
/// floats, and nothing about the numbers themselves.
///
/// `==` on floats means "the same value" and is the solver's own equality.
/// That is sound because every operation gives the same result for the same
/// inputs. It is why 0.0 and -0.0 must count as different (1.0 / x tells
/// them apart) while every NaN may count as one value (nothing does). The
/// IEEE comparison, under which NaN is unequal to itself, is `f_eq`.
const FLOAT_PRELUDE: &str = "(declare-sort F64 0)
(declare-fun f_add (F64 F64) F64)
(declare-fun f_sub (F64 F64) F64)
(declare-fun f_mul (F64 F64) F64)
(declare-fun f_div (F64 F64) F64)
(declare-fun f_neg (F64) F64)
(declare-fun f_of_int (Int) F64)
(declare-fun f_lt (F64 F64) Bool)
(declare-fun f_le (F64 F64) Bool)
(declare-fun f_eq (F64 F64) Bool)
";

fn float_lit(ctx: &Ctx, x: f64) -> String {
    let text = format!("{:?}", x);
    let mut lits = ctx.float_lits.borrow_mut();
    let i = match lits.iter().position(|t| *t == text) {
        Some(i) => i,
        None => {
            lits.push(text);
            lits.len() - 1
        }
    };
    format!("fl{}", i)
}

/// True when `==` on this type is plain solver equality.
fn plain(ctx: &Ctx, t: &Ty) -> bool {
    match ctx.base(t) {
        Ty::Int | Ty::Bool | Ty::Float => true,
        Ty::Array(..) | Ty::Unit | Ty::App(..) | Ty::Inst(..) => false,
        Ty::Named(n) => match ctx.types.get(&n).map(|td| &td.kind) {
            Some(TypeKind::Record(fs)) => fs.iter().all(|(_, t)| plain(ctx, t)),
            Some(TypeKind::Sum(vs)) => {
                vs.iter().all(|v| v.fields.iter().all(|(_, t)| plain(ctx, t)))
            }
            _ => false,
        },
    }
}

/// True when two values of this type can be compared with `==`.
fn comparable(ctx: &Ctx, t: &Ty) -> bool {
    match ctx.base(t) {
        Ty::Float => true,
        Ty::Array(e, _) => comparable(ctx, &e),
        Ty::Named(n) => match ctx.types.get(&n).map(|td| &td.kind) {
            // A record is compared field by field.
            Some(TypeKind::Record(fs)) => fs.iter().all(|(_, t)| comparable(ctx, t)),
            _ => plain(ctx, &Ty::Named(n)),
        },
        other => plain(ctx, &other),
    }
}

/// Read element `i` of a solver array value written with `store` and `const`.
fn array_at(data: &S, i: i128) -> Option<&S> {
    if let S::L(v) = data {
        if v.len() == 4 && matches!(&v[0], S::A(a) if a == "store") {
            let idx = value_text(&v[2]).parse::<i128>().ok()?;
            return if idx == i { Some(&v[3]) } else { array_at(&v[1], i) };
        }
        if v.len() == 2 {
            if let S::L(h) = &v[0] {
                if h.len() == 3 && matches!(&h[1], S::A(a) if a == "const") {
                    return Some(&v[1]);
                }
            }
        }
    }
    None
}

/// Turn a solver value into an interpreter value of the given type.
fn val_from_s(ctx: &Ctx, ty: &Ty, s: &S) -> Option<Val> {
    match ctx.base(ty) {
        Ty::Unit | Ty::App(..) | Ty::Inst(..) => None,
        // Float values are opaque to the prover, so any number will do for a replay.
        Ty::Float => Some(Val::Float(0.0)),
        Ty::Array(e, _) => {
            let args = match s {
                S::L(v) if v.len() == 3 => &v[1..],
                _ => return None,
            };
            let n = value_text(&args[0]).parse::<i128>().ok()?;
            if !(0..=4096).contains(&n) {
                return None;
            }
            let mut vals = vec![];
            for i in 0..n {
                vals.push(val_from_s(ctx, &e, array_at(&args[1], i)?)?);
            }
            Some(Val::Array(vals))
        }
        Ty::Int => value_text(s).parse::<i128>().ok().map(Val::Int),
        Ty::Bool => match s {
            S::A(a) if a == "true" => Some(Val::Bool(true)),
            S::A(a) if a == "false" => Some(Val::Bool(false)),
            _ => None,
        },
        Ty::Named(n) => {
            let (head, args): (&str, &[S]) = match s {
                S::A(a) => (a.as_str(), &[]),
                S::L(v) => match v.first() {
                    Some(S::A(a)) => (a.as_str(), &v[1..]),
                    _ => return None,
                },
            };
            let td = ctx.types.get(&n)?;
            match &td.kind {
                TypeKind::Record(fs) => {
                    if head != format!("mk_{}", n) || args.len() != fs.len() {
                        return None;
                    }
                    let mut vals = vec![];
                    for ((f, fty), a) in fs.iter().zip(args) {
                        vals.push((f.clone(), val_from_s(ctx, fty, a)?));
                    }
                    Some(Val::Record(n.clone(), vals))
                }
                TypeKind::Sum(vs) => {
                    let v = vs.iter().find(|v| head == format!("c_{}", v.name))?;
                    if args.len() != v.fields.len() {
                        return None;
                    }
                    let mut vals = vec![];
                    for ((f, fty), a) in v.fields.iter().zip(args) {
                        vals.push((f.clone(), val_from_s(ctx, fty, a)?));
                    }
                    Some(Val::Variant(v.name.clone(), vals))
                }
                TypeKind::Alias(_) => None,
            }
        }
    }
}

fn and_all(parts: &[String]) -> String {
    let v: Vec<&String> = parts.iter().filter(|p| p.as_str() != "true").collect();
    match v.len() {
        0 => "true".into(),
        1 => v[0].clone(),
        _ => format!("(and {})", v.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(" ")),
    }
}

fn and2(a: &str, b: &str) -> String {
    and_all(&[a.to_string(), b.to_string()])
}

// ---------------------------------------------------------------- types

fn want(found: &Ty, expected: &Ty, what: &str) -> Result<(), String> {
    if found == expected {
        Ok(())
    } else {
        Err(format!("{} must be {}, found {}", what, ty_name(expected), ty_name(found)))
    }
}

pub fn infer(e: &Expr, tenv: &HashMap<String, Ty>, ctx: &Ctx) -> Result<Ty, String> {
    infer_m(e, tenv, &HashSet::new(), ctx, None)
}

/// Infer the type of an expression used for its value, given the type its
/// surroundings expect. The expectation is only a hint: it settles what
/// cannot be worked out from the expression alone, such as the type of
/// `None`, and the caller still compares the result with what it needs.
fn infer_x(
    e: &Expr,
    tenv: &HashMap<String, Ty>,
    ctx: &Ctx,
    exp: Option<&Ty>,
) -> Result<Ty, String> {
    infer_m(e, tenv, &HashSet::new(), ctx, exp)
}

/// For `Name { ... }` or a bare variant name that belongs to a generic type:
/// the expanded constructor name to use, worked out from the expected type
/// or from the fields given.
fn generic_ctor(
    e: &Expr,
    name: &str,
    inits: &[(String, Expr)],
    tenv: &HashMap<String, Ty>,
    ctx: &Ctx,
    exp: Option<&Ty>,
) -> Result<Option<String>, String> {
    let g = match ctx.gen {
        Some(g) => g,
        None => return Ok(None),
    };
    let (gt, decl) = match g.ctor_fields(name) {
        Some(x) => x,
        None => return Ok(None),
    };
    let from_exp = match exp {
        Some(Ty::Named(i)) => match g.instances.get(i) {
            Some((g0, _)) if *g0 == gt.name && ctx.types.contains_key(i) => Some(i.clone()),
            _ => None,
        },
        _ => None,
    };
    let inst = match from_exp {
        Some(i) => i,
        None => {
            let mut bind = HashMap::new();
            for (f, v) in inits {
                let fty = match decl.iter().find(|(n, _)| n == f) {
                    Some((_, t)) => t,
                    None => return Err(format!("'{}' has no field '{}'", name, f)),
                };
                if let Ok(tv) = infer(v, tenv, ctx) {
                    g.unify(fty, &tv, &gt.tparams, &mut bind);
                }
            }
            let mut args = vec![];
            for p in &gt.tparams {
                match bind.get(p) {
                    Some(t) => args.push(t.clone()),
                    None => {
                        return Err(format!(
                            "the type of '{}' cannot be worked out here: it depends on type parameter '{}' of {}, so give the value a type, as in 'let x: {}<...> = ...'",
                            name, p, gt.name, gt.name
                        ))
                    }
                }
            }
            let iname = inst_name(&gt.name, &args);
            if !ctx.types.contains_key(&iname) {
                g.request(false, &gt.name, &args);
                return Err(crate::generic::PENDING.into());
            }
            iname
        }
    };
    let lit = format!("{}{}", name, &inst[gt.name.len()..]);
    g.note(e, &lit);
    Ok(Some(lit))
}

/// A call to a generic function: works out the type arguments from the
/// arguments and the expected result, and returns the expanded function's
/// name. The caller then checks the call against that function as usual.
fn generic_call(
    e: &Expr,
    name: &str,
    args: &[Expr],
    tenv: &HashMap<String, Ty>,
    ctx: &Ctx,
    exp: Option<&Ty>,
) -> Result<Option<String>, String> {
    let g = match ctx.gen {
        Some(g) => g,
        None => return Ok(None),
    };
    let gf = match g.fns.get(name) {
        Some(f) => f,
        None => return Ok(None),
    };
    if gf.params.len() != args.len() {
        return Err(format!(
            "'{}' takes {} argument(s), {} given",
            name,
            gf.params.len(),
            args.len()
        ));
    }
    let mut bind = HashMap::new();
    let mut later = vec![];
    for (a, (_, pt)) in args.iter().zip(&gf.params) {
        match infer(a, tenv, ctx) {
            Ok(ta) => g.unify(pt, &ta, &gf.type_params, &mut bind),
            Err(_) => later.push((a, pt)),
        }
    }
    if let Some(x) = exp {
        g.unify(&gf.ret, x, &gf.type_params, &mut bind);
    }
    for (a, pt) in later {
        // This argument needs to be told its type, such as a bare `None`.
        let ta = match g.close(pt, &gf.type_params, &bind, ctx) {
            Some(want) => infer_x(a, tenv, ctx, Some(&want))?,
            None => infer(a, tenv, ctx)?,
        };
        g.unify(pt, &ta, &gf.type_params, &mut bind);
    }
    let mut targs = vec![];
    for p in &gf.type_params {
        match bind.get(p) {
            Some(t) => targs.push(t.clone()),
            None => {
                return Err(format!(
                    "type parameter '{}' of '{}' cannot be worked out at this call: give the result a type, as in 'let x: ... = {}(...)'",
                    p, name, name
                ))
            }
        }
    }
    let iname = inst_name(name, &targs);
    if !ctx.fns.contains_key(&iname) {
        g.request(true, name, &targs);
        return Err(crate::generic::PENDING.into());
    }
    g.note(e, &iname);
    Ok(Some(iname))
}

/// The trait and sign of an operator that an impl may define.
fn op_trait(op: BinOp) -> Option<(&'static str, &'static str)> {
    match op {
        BinOp::Add => Some(("Add", "+")),
        BinOp::Sub => Some(("Sub", "-")),
        BinOp::Mul => Some(("Mul", "*")),
        BinOp::Div => Some(("Div", "/")),
        _ => None,
    }
}

fn unused_name(tenv: &HashMap<String, Ty>, n: &str) -> Result<(), String> {
    if tenv.contains_key(n) {
        Err(format!("'{}' is already defined here; reusing a name is not allowed", n))
    } else {
        Ok(())
    }
}

/// Infer a type. `mset` holds the variables that may be assigned at this
/// point. Sub-expressions used for their value get an empty set, so a value
/// can never change a variable declared outside it.
fn infer_m(
    e: &Expr,
    tenv: &HashMap<String, Ty>,
    mset: &HashSet<String>,
    ctx: &Ctx,
    exp: Option<&Ty>,
) -> Result<Ty, String> {
    Ok(match e {
        Expr::Quant(_, v, lo, hi, body) => {
            unused_name(tenv, v)?;
            want(&infer(lo, tenv, ctx)?, &Ty::Int, "the start of a range")?;
            want(&infer(hi, tenv, ctx)?, &Ty::Int, "the end of a range")?;
            let mut env2 = tenv.clone();
            env2.insert(v.clone(), Ty::Int);
            want(&infer(body, &env2, ctx)?, &Ty::Bool, "the condition of forall or exists")?;
            Ty::Bool
        }
        Expr::Float(_) => Ty::Float,
        Expr::ArrayLit(items, _) => {
            let elem_exp = match exp {
                Some(Ty::Array(e, _)) => Some(&**e),
                _ => None,
            };
            let first = match items.first() {
                Some(x) => infer_x(x, tenv, ctx, elem_exp)?,
                None => {
                    return Err("an empty array literal has no element type: use fill(0, value)".into())
                }
            };
            for it in &items[1..] {
                let t = infer_x(it, tenv, ctx, Some(&first))?;
                if t != first {
                    return Err(format!(
                        "array elements differ: {} and {}",
                        ty_name(&first),
                        ty_name(&t)
                    ));
                }
            }
            Ty::Array(Box::new(first), None)
        }
        Expr::Index(a, i, _) => {
            let ta = infer(a, tenv, ctx)?;
            want(&infer(i, tenv, ctx)?, &Ty::Int, "an index")?;
            match ta {
                Ty::Array(e, _) => *e,
                other => return Err(format!("{} is not an array, so it cannot be indexed", ty_name(&other))),
            }
        }
        Expr::AssignIndex(n, idxs, v, rest, _) => {
            let mut t = match tenv.get(n) {
                Some(t) => t.clone(),
                None => return Err(format!("unknown name '{}'", n)),
            };
            if !mset.contains(n) {
                return Err(format!(
                    "cannot assign to '{}' here: only a 'var' can be changed, and not from inside an expression used for its value",
                    n
                ));
            }
            for i in idxs {
                want(&infer(i, tenv, ctx)?, &Ty::Int, "an index")?;
                t = match t {
                    Ty::Array(e, _) => *e,
                    other => {
                        return Err(format!("{} is not an array, so it cannot be indexed", ty_name(&other)))
                    }
                };
            }
            let tv = infer_x(v, tenv, ctx, Some(&t))?;
            if tv != t {
                return Err(format!(
                    "this element is {} but is assigned {}",
                    ty_name(&t),
                    ty_name(&tv)
                ));
            }
            infer_m(rest, tenv, mset, ctx, exp)?
        }
        Expr::Unit => Ty::Unit,
        Expr::VarDecl(n, ann, v, rest) => {
            unused_name(tenv, n)?;
            let declared = match ann {
                Some(a) => Some(known(ctx, a, tenv)?),
                None => None,
            };
            let tv = infer_x(v, tenv, ctx, declared.as_ref())?;
            if tv == Ty::Unit {
                return Err(format!("'{}' is given no value", n));
            }
            if let (Some(a), Some(ba)) = (ann, declared) {
                if ba != tv {
                    return Err(format!(
                        "'{}' is declared {} but its value is {}",
                        n,
                        ty_name(a),
                        ty_name(&tv)
                    ));
                }
            }
            let mut env2 = tenv.clone();
            env2.insert(n.clone(), tv);
            let mut m2 = mset.clone();
            m2.insert(n.clone());
            infer_m(rest, &env2, &m2, ctx, exp)?
        }
        Expr::Assign(n, v, rest, _) => {
            let tvar = match tenv.get(n) {
                Some(t) => t.clone(),
                None => return Err(format!("unknown name '{}'", n)),
            };
            if !mset.contains(n) {
                return Err(format!(
                    "cannot assign to '{}' here: only a 'var' can be changed, and not from inside an expression used for its value",
                    n
                ));
            }
            let tv = infer_x(v, tenv, ctx, Some(&tvar))?;
            if tv != tvar {
                return Err(format!(
                    "'{}' is {} but is assigned {}",
                    n,
                    ty_name(&tvar),
                    ty_name(&tv)
                ));
            }
            infer_m(rest, tenv, mset, ctx, exp)?
        }
        Expr::Seq(first, rest) => {
            let tf = infer_m(first, tenv, mset, ctx, None)?;
            if tf != Ty::Unit {
                return Err(format!(
                    "the value of '{}' is never used; only the last line of a block may be a value",
                    fmt_expr(first)
                ));
            }
            infer_m(rest, tenv, mset, ctx, exp)?
        }
        Expr::While(w) => {
            want(&infer(&w.cond, tenv, ctx)?, &Ty::Bool, "a 'while' condition")?;
            for inv in &w.invariants {
                want(&infer(&inv.expr, tenv, ctx)?, &Ty::Bool, "a loop invariant")?;
            }
            if let Some(d) = &w.decreases {
                want(&infer(d, tenv, ctx)?, &Ty::Int, "a decreases measure")?;
            }
            let tb = infer_m(&w.body, tenv, mset, ctx, None)?;
            if tb != Ty::Unit {
                return Err("a loop body cannot end with a value".into());
            }
            Ty::Unit
        }
        Expr::Int(_) => Ty::Int,
        Expr::Bool(_) => Ty::Bool,
        Expr::Var(n) => match tenv.get(n) {
            Some(t) => t.clone(),
            None => match ctx.variants.get(n) {
                Some((td, i)) => {
                    if let TypeKind::Sum(vs) = &td.kind {
                        if !vs[*i].fields.is_empty() {
                            return Err(format!(
                                "variant '{}' has fields: write {} {{ ... }}",
                                n, n
                            ));
                        }
                    }
                    Ty::Named(td.name.clone())
                }
                None => match generic_ctor(e, n, &[], tenv, ctx, exp)? {
                    Some(lit) => match ctx.variants.get(&lit) {
                        Some((td, i))
                            if matches!(&td.kind, TypeKind::Sum(vs) if vs[*i].fields.is_empty()) =>
                        {
                            Ty::Named(td.name.clone())
                        }
                        _ => {
                            return Err(format!("'{}' has fields: write {} {{ ... }}", n, n))
                        }
                    },
                    None => return Err(format!("unknown name '{}'", n)),
                },
            },
        },
        Expr::Unary(UnOp::Neg, a) => {
            let t = infer(a, tenv, ctx)?;
            if t != Ty::Int && t != Ty::Float {
                return match ctx.ops.get(&op_key("Neg", &t, None)) {
                    Some(fname) => {
                        ctx.note_op(e, fname);
                        Ok(ctx.base(&ctx.fns[fname].ret))
                    }
                    None => Err(format!(
                        "unary '-' is not defined for {}: define it with impl Neg for ...",
                        ty_name(&t)
                    )),
                };
            }
            if t == Ty::Float {
                Ty::Float
            } else {
                want(&t, &Ty::Int, "the operand of '-'")?;
                Ty::Int
            }
        }
        Expr::Unary(UnOp::Not, a) => {
            want(&infer(a, tenv, ctx)?, &Ty::Bool, "the operand of 'not'")?;
            Ty::Bool
        }
        Expr::Binary(op, a, b) => {
            let (ta, tb) = if matches!(op, BinOp::Eq | BinOp::Ne) {
                // Either side may need the other to settle its type, as in
                // `result == None`.
                match infer(a, tenv, ctx) {
                    Ok(ta) => {
                        let tb = infer_x(b, tenv, ctx, Some(&ta))?;
                        if ta != tb {
                            match infer_x(a, tenv, ctx, Some(&tb)) {
                                Ok(t2) => (t2, tb),
                                Err(_) => (ta, tb),
                            }
                        } else {
                            (ta, tb)
                        }
                    }
                    Err(ea) => match infer(b, tenv, ctx) {
                        Ok(tb) => (infer_x(a, tenv, ctx, Some(&tb))?, tb),
                        Err(_) => return Err(ea),
                    },
                }
            } else {
                (infer(a, tenv, ctx)?, infer(b, tenv, ctx)?)
            };
            let number = |t: &Ty| *t == Ty::Int || *t == Ty::Float;
            if let (Some((tr, sign)), false) = (op_trait(*op), number(&ta) && number(&tb)) {
                return match ctx.ops.get(&op_key(tr, &ta, Some(&tb))) {
                    Some(fname) => {
                        ctx.note_op(e, fname);
                        Ok(ctx.base(&ctx.fns[fname].ret))
                    }
                    None => Err(format!(
                        "'{}' is not defined for {} and {}: define it with impl {} for ...",
                        sign,
                        ty_name(&ta),
                        ty_name(&tb),
                        tr
                    )),
                };
            }
            match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div
                    if ta == Ty::Float && tb == Ty::Float =>
                {
                    Ty::Float
                }
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                    if ta == Ty::Float && tb == Ty::Float =>
                {
                    Ty::Bool
                }
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                    if (ta == Ty::Float) != (tb == Ty::Float) {
                        return Err("Int and F64 cannot be mixed in arithmetic".into());
                    }
                    want(&ta, &Ty::Int, "the left side of an arithmetic operator")?;
                    want(&tb, &Ty::Int, "the right side of an arithmetic operator")?;
                    Ty::Int
                }
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    want(&ta, &Ty::Int, "the left side of a comparison")?;
                    want(&tb, &Ty::Int, "the right side of a comparison")?;
                    Ty::Bool
                }
                BinOp::Eq | BinOp::Ne => {
                    if ta != tb {
                        return Err(format!(
                            "cannot compare {} with {}",
                            ty_name(&ta),
                            ty_name(&tb)
                        ));
                    }
                    if !comparable(ctx, &ta) {
                        return Err(format!(
                            "values of type {} cannot be compared with == yet, because they contain F64 or arrays inside a sum type",
                            ty_name(&ta)
                        ));
                    }
                    Ty::Bool
                }
                BinOp::And | BinOp::Or | BinOp::Implies => {
                    want(&ta, &Ty::Bool, "the left side of a logical operator")?;
                    want(&tb, &Ty::Bool, "the right side of a logical operator")?;
                    Ty::Bool
                }
            }
        }
        Expr::Call(name, args, _) if name == "ieee_eq" => {
            if args.len() != 2 {
                return Err("'ieee_eq' takes two arguments".into());
            }
            want(&infer(&args[0], tenv, ctx)?, &Ty::Float, "the first argument of 'ieee_eq'")?;
            want(&infer(&args[1], tenv, ctx)?, &Ty::Float, "the second argument of 'ieee_eq'")?;
            Ty::Bool
        }
        Expr::Call(name, args, _) if name == "float" => {
            if args.len() != 1 {
                return Err("'float' takes one argument".into());
            }
            want(&infer(&args[0], tenv, ctx)?, &Ty::Int, "the argument of 'float'")?;
            Ty::Float
        }
        Expr::Call(name, args, _) if name == "len" => {
            if args.len() != 1 {
                return Err("'len' takes one argument".into());
            }
            match infer(&args[0], tenv, ctx)? {
                Ty::Array(..) => Ty::Int,
                other => return Err(format!("'len' needs an array, found {}", ty_name(&other))),
            }
        }
        Expr::Call(name, args, _) if name == "fill" => {
            if args.len() != 2 {
                return Err("'fill' takes a count and a value".into());
            }
            want(&infer(&args[0], tenv, ctx)?, &Ty::Int, "the count given to 'fill'")?;
            let elem_exp = match exp {
                Some(Ty::Array(e, _)) => Some(&**e),
                _ => None,
            };
            let tv = infer_x(&args[1], tenv, ctx, elem_exp)?;
            if tv == Ty::Unit {
                return Err("'fill' needs a value".into());
            }
            Ty::Array(Box::new(tv), None)
        }
        Expr::Call(name, args, _) => {
            let expanded = generic_call(e, name, args, tenv, ctx, exp)?;
            let name = expanded.as_ref().unwrap_or(name);
            let f = match ctx.fns.get(name) {
                Some(f) => *f,
                None => return Err(format!("unknown function '{}'", name)),
            };
            if f.params.len() != args.len() {
                return Err(format!(
                    "'{}' takes {} argument(s), {} given",
                    name,
                    f.params.len(),
                    args.len()
                ));
            }
            for (a, (pn, pt)) in args.iter().zip(&f.params) {
                let expected = ctx.base(pt);
                let ta = infer_x(a, tenv, ctx, Some(&expected))?;
                if ta != expected {
                    return Err(format!(
                        "argument '{}' of '{}' must be {}, found {}",
                        pn,
                        bare_name(name),
                        ty_name(&expected),
                        ty_name(&ta)
                    ));
                }
            }
            ctx.base(&f.ret)
        }
        Expr::If(c, t, el) => {
            want(&infer(c, tenv, ctx)?, &Ty::Bool, "an 'if' condition")?;
            // A branch that cannot settle its own type takes the other's.
            let (tt, te) = match infer_m(t, tenv, mset, ctx, exp) {
                Ok(tt) => {
                    let te = infer_m(el, tenv, mset, ctx, exp.or(Some(&tt)))?;
                    (tt, te)
                }
                Err(e1) => {
                    if exp.is_some() {
                        return Err(e1);
                    }
                    match infer_m(el, tenv, mset, ctx, None) {
                        Ok(te) => (infer_m(t, tenv, mset, ctx, Some(&te))?, te),
                        Err(_) => return Err(e1),
                    }
                }
            };
            if tt != te {
                return Err(format!(
                    "the branches of 'if' differ: {} and {}",
                    ty_name(&tt),
                    ty_name(&te)
                ));
            }
            tt
        }
        Expr::Let(n, ann, v, rest) => {
            unused_name(tenv, n)?;
            let declared = match ann {
                Some(a) => Some(known(ctx, a, tenv)?),
                None => None,
            };
            let tv = infer_x(v, tenv, ctx, declared.as_ref())?;
            if tv == Ty::Unit {
                return Err(format!("'{}' is given no value", n));
            }
            if let (Some(a), Some(ba)) = (ann, declared) {
                if ba != tv {
                    return Err(format!(
                        "'{}' is declared {} but its value is {}",
                        n,
                        ty_name(a),
                        ty_name(&tv)
                    ));
                }
            }
            let mut env2 = tenv.clone();
            env2.insert(n.clone(), tv);
            infer_m(rest, &env2, mset, ctx, exp)?
        }
        Expr::Record(name, inits, _) => {
            let expanded = match ctx.literal_fields(name) {
                Some(_) => None,
                None => generic_ctor(e, name, inits, tenv, ctx, exp)?,
            };
            let name = expanded.as_ref().unwrap_or(name);
            let (owner, decl, _) = match ctx.literal_fields(name) {
                Some(x) => x,
                None => return Err(format!("'{}' is not a record type or a variant", name)),
            };
            for (f, e) in inits {
                let fty = match decl.iter().find(|(n, _)| n == f) {
                    Some((_, t)) => ctx.base(t),
                    None => return Err(format!("'{}' has no field '{}'", name, f)),
                };
                if inits.iter().filter(|(n, _)| n == f).count() > 1 {
                    return Err(format!("field '{}' is given twice", f));
                }
                let te = infer_x(e, tenv, ctx, Some(&fty))?;
                if te != fty {
                    return Err(format!(
                        "field '{}' of '{}' must be {}, found {}",
                        f,
                        bare_name(name),
                        ty_name(&fty),
                        ty_name(&te)
                    ));
                }
            }
            for (f, _) in decl.iter() {
                if !inits.iter().any(|(n, _)| n == f) {
                    return Err(format!("'{}' is missing the field '{}'", name, f));
                }
            }
            Ty::Named(owner.name.clone())
        }
        Expr::Field(a, f) => {
            let ta = infer(a, tenv, ctx)?;
            let (_, fs) = match ctx.record_fields(&ta) {
                Some(x) => x,
                None => return Err(format!("{} is not a record, so it has no field '{}'", ty_name(&ta), f)),
            };
            match fs.iter().find(|(n, _)| n == f) {
                Some((_, t)) => ctx.base(t),
                None => return Err(format!("{} has no field '{}'", ty_name(&ta), f)),
            }
        }
        Expr::With(a, ups, _) => {
            let ta = infer(a, tenv, ctx)?;
            let (_, fs) = match ctx.record_fields(&ta) {
                Some(x) => x,
                None => return Err(format!("'with' needs a record, found {}", ty_name(&ta))),
            };
            for (f, e) in ups {
                let fty = match fs.iter().find(|(n, _)| n == f) {
                    Some((_, t)) => ctx.base(t),
                    None => return Err(format!("{} has no field '{}'", ty_name(&ta), f)),
                };
                let te = infer_x(e, tenv, ctx, Some(&fty))?;
                if te != fty {
                    return Err(format!(
                        "field '{}' must be {}, found {}",
                        f,
                        ty_name(&fty),
                        ty_name(&te)
                    ));
                }
            }
            ta
        }
        Expr::Match(subject, arms) => {
            let ts = infer(subject, tenv, ctx)?;
            let (td, vs) = match ctx.sum_variants(&ts) {
                Some(x) => x,
                None => {
                    return Err(format!(
                        "'match' needs a value of a sum type, found {}",
                        ty_name(&ts)
                    ))
                }
            };
            let mut seen = vec![false; vs.len()];
            let mut wildcard = false;
            let mut out: Option<Ty> = None;
            for arm in arms {
                if wildcard {
                    return Err("this match arm can never be reached: it follows '_'".into());
                }
                let mut env2 = tenv.clone();
                match &arm.pat {
                    Pattern::Wildcard => wildcard = true,
                    Pattern::Variant(vn, binds) => {
                        // In source, a variant of a generic type is written
                        // without its type arguments.
                        let i = match vs
                            .iter()
                            .position(|v| &v.name == vn || (v.name.contains('<') && bare_name(&v.name) == vn))
                        {
                            Some(i) => i,
                            None => {
                                return Err(format!(
                                    "'{}' is not a variant of {}",
                                    vn,
                                    show_name(&td.name)
                                ))
                            }
                        };
                        if let (Some(g), true) = (ctx.gen, &vs[i].name != vn) {
                            g.note(arm, &vs[i].name);
                        }
                        if seen[i] {
                            return Err(format!("variant '{}' is matched twice", vn));
                        }
                        seen[i] = true;
                        for (f, b) in binds {
                            match vs[i].fields.iter().find(|(n, _)| n == f) {
                                Some((_, t)) => {
                                    unused_name(tenv, b)?;
                                    env2.insert(b.clone(), ctx.base(t));
                                }
                                None => {
                                    return Err(format!("variant '{}' has no field '{}'", vn, f))
                                }
                            }
                        }
                    }
                }
                let tb = infer_x(&arm.body, &env2, ctx, exp.or(out.as_ref()))?;
                match &out {
                    None => out = Some(tb),
                    Some(o) => {
                        if *o != tb {
                            return Err(format!(
                                "the arms of 'match' differ: {} and {}",
                                ty_name(o),
                                ty_name(&tb)
                            ));
                        }
                    }
                }
            }
            if !wildcard {
                let missing: Vec<String> = vs
                    .iter()
                    .zip(&seen)
                    .filter(|(_, s)| !**s)
                    .map(|(v, _)| v.name.clone())
                    .collect();
                if !missing.is_empty() {
                    return Err(format!(
                        "match is not exhaustive: no arm for {}",
                        missing.join(", ")
                    ));
                }
            }
            match out {
                Some(t) => t,
                None => return Err("'match' has no arms".into()),
            }
        }
    })
}

/// Check a written type is well formed and return its base type. Size
/// expressions may use the names in `tenv` and must be whole numbers.
fn known(ctx: &Ctx, t: &Ty, tenv: &HashMap<String, Ty>) -> Result<Ty, String> {
    match t {
        Ty::Int | Ty::Bool | Ty::Float | Ty::Unit => {}
        Ty::Inst(n, ..) => {
            return Err(format!("'{}' with type arguments cannot be used here", n))
        }
        Ty::Named(n) => match ctx.types.get(n) {
            None => return Err(format!("unknown type '{}'", n)),
            Some(td) if !td.params.is_empty() => {
                return Err(format!(
                    "'{}' takes {} size argument(s): write {}<...>",
                    n,
                    td.params.len(),
                    n
                ))
            }
            Some(_) => {}
        },
        Ty::App(n, args) => {
            let td = match ctx.types.get(n) {
                Some(td) => td,
                None => return Err(format!("unknown type '{}'", n)),
            };
            if td.params.len() != args.len() {
                return Err(format!(
                    "'{}' takes {} size argument(s), {} given",
                    n,
                    td.params.len(),
                    args.len()
                ));
            }
            for a in args {
                want(&infer(a, tenv, ctx)?, &Ty::Int, "a size")?;
            }
        }
        Ty::Array(e, size) => {
            known(ctx, e, tenv)?;
            if let Some(sz) = size {
                want(&infer(sz, tenv, ctx)?, &Ty::Int, "a size")?;
            }
        }
    }
    Ok(ctx.base(t))
}

/// The size parameters that can be read off a value of a type: the length of
/// an array, or a record field that the record's condition equates to one.
fn spine_sizes(ctx: &Ctx, ty: &Ty, out: &mut Vec<String>) {
    let mut t = ty.clone();
    for _ in 0..32 {
        if let Some((td, fs, map)) = ctx.record_app(&t) {
            if let Some(p) = &td.pred {
                let p2 = subst_expr(p, &map);
                for c in conjuncts(&p2) {
                    if let Some((_, name)) = field_equation(c) {
                        out.push(name.to_string());
                    }
                }
            }
            for (_, fty) in fs {
                spine_sizes(ctx, &subst_ty(fty, &map), out);
            }
            return;
        }
        let next = match &t {
            Ty::Named(n) => match ctx.types.get(n).map(|td| &td.kind) {
                Some(TypeKind::Alias(b)) => b.clone(),
                _ => return,
            },
            Ty::App(n, args) => match ctx.expand(n, args) {
                Some(x) => x,
                None => return,
            },
            Ty::Array(e, size) => {
                if let Some(sz) = size {
                    if let Expr::Var(n) = &**sz {
                        out.push(n.clone());
                    }
                }
                (**e).clone()
            }
            _ => return,
        };
        t = next;
    }
}

/// Type-check every expression in a module against a context. Besides
/// finding type errors, this records which operators resolve to functions.
pub fn resolve_operators(m: &Module, ctx: &Ctx) -> Result<(), String> {
    for td in &m.types {
        if let Some(p) = &td.pred {
            let self_ty = match &td.kind {
                TypeKind::Alias(b) => ctx.base(b),
                _ => Ty::Named(td.name.clone()),
            };
            let mut env: HashMap<String, Ty> =
                td.params.iter().map(|n| (n.clone(), Ty::Int)).collect();
            env.insert("self".to_string(), self_ty);
            infer(p, &env, ctx).map_err(|e| format!("type '{}': {}", td.name, e))?;
        }
    }
    for f in &m.fns {
        typecheck_fn(f, ctx).map_err(|e| format!("{}: {}", f.name, e))?;
    }
    Ok(())
}

fn typecheck_fn(f: &FnDef, ctx: &Ctx) -> Result<(), String> {
    if f.is_spec && !f.effects.is_empty() {
        return Err("a spec function must have no effects".into());
    }
    if let (true, Some(b)) = (f.is_spec, &f.body) {
        if has_loop(b) {
            return Err("a spec function cannot contain a loop".into());
        }
        let mut bad: Option<String> = None;
        walk(b, &mut |x| {
            if let Expr::Call(n, _, _) = x {
                let builtin = n == "len" || n == "fill" || n == "float" || n == "ieee_eq";
                let generic_spec = ctx
                    .gen
                    .and_then(|g| g.fns.get(n))
                    .map(|g| g.is_spec)
                    .unwrap_or(false);
                let is_spec =
                    generic_spec || ctx.fns.get(n).map(|g| g.is_spec).unwrap_or(false);
                if !builtin && !is_spec && bad.is_none() {
                    bad = Some(n.clone());
                }
            }
        });
        if let Some(n) = bad {
            return Err(format!(
                "a spec function can only call other spec functions, and '{}' is not one",
                n
            ));
        }
    }
    if f.name == "len" || f.name == "fill" || f.name == "float" || f.name == "ieee_eq" {
        return Err(format!("'{}' is a built-in function and cannot be redefined", f.name));
    }
    let mut tenv = HashMap::new();
    for n in &f.size_params {
        if tenv.insert(n.clone(), Ty::Int).is_some() {
            return Err(format!("size parameter '{}' is declared twice", n));
        }
    }
    let sizes = tenv.clone();
    let mut readable = vec![];
    for (p, t) in &f.params {
        if p == "result" || p == "self" {
            return Err(format!("'{}' cannot be used as a parameter name", p));
        }
        let base = known(ctx, t, &sizes)?;
        if tenv.insert(p.clone(), base).is_some() {
            return Err(format!("the name '{}' is used twice in the parameters", p));
        }
        spine_sizes(ctx, t, &mut readable);
    }
    for n in &f.size_params {
        if !readable.contains(n) {
            return Err(format!(
                "size parameter '{}' cannot be worked out at a call: it must be the length of an array parameter",
                n
            ));
        }
    }
    // A return type may also use the parameters as sizes, as in
    // fn zeros(rows: Int, cols: Int) -> Matrix<rows, cols>.
    let ret = known(ctx, &f.ret, &tenv)?;
    for c in &f.requires {
        want(&infer(&c.expr, &tenv, ctx)?, &Ty::Bool, "a requires clause")?;
    }
    if let Some(d) = &f.decreases {
        want(&infer(d, &tenv, ctx)?, &Ty::Int, "a decreases measure")?;
    }
    if let Some(b) = &f.body {
        let tb = infer_x(b, &tenv, ctx, Some(&ret))?;
        if tb != ret {
            return Err(format!(
                "the body produces {} but the function returns {}",
                ty_name(&tb),
                ty_name(&f.ret)
            ));
        }
    }
    let mut renv = tenv.clone();
    renv.insert("result".into(), ret);
    for c in &f.ensures {
        want(&infer(&c.expr, &renv, ctx)?, &Ty::Bool, "an ensures clause")?;
    }
    let empty = HashMap::new();
    for c in &f.examples {
        want(&infer(&c.expr, &empty, ctx)?, &Ty::Bool, "an example")?;
    }
    Ok(())
}

// ---------------------------------------------------- proof obligations

struct Obligation {
    kind: &'static str,
    text: String,
    line: usize,
    pc: String,
    goal: String,
    downgradable: bool,
    marked_checked: bool,
    /// How many facts had been established when this obligation arose. Only
    /// those may be used to prove it: a later fact, such as what holds once a
    /// loop has ended, must not leak back into an earlier obligation.
    nfacts: usize,
}

struct Work<'a> {
    f: &'a FnDef,
    /// (source name, solver name, declared type)
    params: Vec<(String, String, Ty)>,
    decls: Vec<String>,
    assumptions: Vec<String>,
    facts: Vec<String>,
    obls: Vec<Obligation>,
}

struct Sym<'a, 'b> {
    ctx: &'b Ctx<'a>,
    cur: &'a FnDef,
    penv: Env,
    fresh: usize,
    decls: Vec<String>,
    facts: Vec<String>,
    obls: Vec<Obligation>,
    errors: Vec<Diag>,
    termination_reported: bool,
    /// Declared types of `var`s that carry a refinement to re-check on assignment.
    var_decl: HashMap<String, Ty>,
    /// Counter for naming bound variables in quantified formulas.
    qcount: usize,
    /// Bound variables of the forall/exists being translated, innermost last.
    binders: Vec<String>,
    /// Set while writing a spec function's defining axiom.
    axiom_mode: bool,
    quantifier_reported: bool,
    /// The contract clause of the current function being evaluated, if any.
    wd: Option<String>,
}

const MAX_CONTRACT_DEPTH: usize = 3;

impl<'a, 'b> Sym<'a, 'b> {
    fn fresh(&mut self, ty: &Ty) -> String {
        let s = sort(self.ctx, ty);
        self.fresh_sort(&s)
    }

    /// Give a computed value a name of its own, defined by an equation.
    /// This keeps terms small, and it puts the value among the terms the
    /// prover knows about, which is what lets a forall or exists be
    /// instantiated at it.
    fn name_value(&mut self, term: &str, ty: &Ty) -> String {
        let compound = term.starts_with('(');
        if !compound || self.axiom_mode || !self.binders.is_empty() || *ty == Ty::Unit {
            return term.to_string();
        }
        let c = self.fresh(ty);
        self.add_fact(format!("(= {} {})", c, term));
        c
    }

    /// Record something the prover may use from here on. Inside a forall or
    /// exists it holds for every value of the bound variables.
    fn add_fact(&mut self, f: String) {
        if self.axiom_mode {
            return;
        }
        if self.binders.is_empty() {
            self.facts.push(f);
        } else {
            let bs: Vec<String> = self.binders.iter().map(|b| format!("({} Int)", b)).collect();
            self.facts.push(format!("(forall ({}) {})", bs.join(" "), f));
        }
    }

    fn fresh_sort(&mut self, sort_text: &str) -> String {
        self.fresh += 1;
        let n = format!("v{}", self.fresh);
        self.decls.push(format!("(declare-const {} {})", n, sort_text));
        n
    }

    /// The solver sort of arrays with this element type.
    fn asort(&self, elem: &Ty) -> String {
        sort(self.ctx, &Ty::Array(Box::new(elem.clone()), None))
    }

    /// A solver term saying two values of a type are equal, as `==` means it.
    fn eq_term(&mut self, ty: &Ty, a: &str, b: &str) -> String {
        match self.ctx.base(ty) {
            Ty::Array(e, _) => {
                let s = self.asort(&e);
                self.qcount += 1;
                let q = format!("q{}", self.qcount);
                let ea = format!("(select (data_{} {}) {})", s, a, q);
                let eb = format!("(select (data_{} {}) {})", s, b, q);
                let inner = self.eq_term(&e, &ea, &eb);
                format!(
                    "(and (= (len_{s} {a}) (len_{s} {b})) (forall (({q} Int)) (=> (and (<= 0 {q}) (< {q} (len_{s} {a}))) {inner})))",
                    s = s,
                    a = a,
                    b = b,
                    q = q,
                    inner = inner
                )
            }
            Ty::Named(n) if !plain(self.ctx, &Ty::Named(n.clone())) => {
                // A record holding floats or arrays: equal when every field is.
                let fields: Vec<(String, Ty)> = match self.ctx.types.get(&n).map(|td| &td.kind) {
                    Some(TypeKind::Record(fs)) => fs.clone(),
                    _ => return format!("(= {} {})", a, b),
                };
                let parts: Vec<String> = fields
                    .iter()
                    .map(|(f, fty)| {
                        let fa = format!("(f_{}_{} {})", n, f, a);
                        let fb = format!("(f_{}_{} {})", n, f, b);
                        self.eq_term(fty, &fa, &fb)
                    })
                    .collect();
                and_all(&parts)
            }
            _ => format!("(= {} {})", a, b),
        }
    }

    /// Work out a callee's size parameters from the argument it was given:
    /// each is the length of the array at the matching depth.
    ///
    /// With `top_only`, only the outermost length is read. Callers bind those
    /// first for every argument, because an outer length always exists, while
    /// an inner one is read from the first element and means nothing when the
    /// outer array is empty.
    fn bind_sizes(
        &mut self,
        ty: &Ty,
        term: &str,
        names: &[String],
        cenv: &mut Env,
        top_only: bool,
    ) {
        let ctx = self.ctx;
        let mut t = ty.clone();
        let mut term = term.to_string();
        let mut level = 0;
        for _ in 0..32 {
            if let Some((td, fs, map)) = ctx.record_app(&t) {
                // A field that the record's condition equates to a size.
                if let Some(p) = &td.pred {
                    let p2 = subst_expr(p, &map);
                    for c in conjuncts(&p2) {
                        if let Some((f, name)) = field_equation(c) {
                            if names.iter().any(|n| n == name) && !cenv.contains_key(name) {
                                cenv.insert(
                                    name.to_string(),
                                    (format!("(f_{}_{} {})", td.name, f, term), Ty::Int),
                                );
                            }
                        }
                    }
                }
                for (f, fty) in fs {
                    let ft = format!("(f_{}_{} {})", td.name, f, term);
                    self.bind_sizes(&subst_ty(fty, &map), &ft, names, cenv, top_only);
                }
                return;
            }
            let next = match &t {
                Ty::Named(n) => match ctx.types.get(n).map(|td| &td.kind) {
                    Some(TypeKind::Alias(b)) => b.clone(),
                    _ => return,
                },
                Ty::App(n, args) => match ctx.expand(n, args) {
                    Some(x) => x,
                    None => return,
                },
                Ty::Array(e, size) => {
                    let s = self.asort(&ctx.base(e));
                    if let Some(sz) = size {
                        if let Expr::Var(n) = &**sz {
                            if names.contains(n) && !cenv.contains_key(n) {
                                cenv.insert(n.clone(), (format!("(len_{} {})", s, term), Ty::Int));
                            }
                        }
                    }
                    level += 1;
                    if top_only && level >= 1 {
                        return;
                    }
                    term = format!("(select (data_{} {}) 0)", s, term);
                    (**e).clone()
                }
                _ => return,
            };
            t = next;
        }
    }

    /// The term for `term` with the element at a path of indices replaced.
    #[allow(clippy::too_many_arguments)]
    fn update_path(
        &mut self,
        term: &str,
        ty: &Ty,
        its: &[String],
        idxs: &[Expr],
        v: &str,
        line: usize,
        pc: &str,
        spec: bool,
    ) -> String {
        if its.is_empty() {
            return v.to_string();
        }
        let elem = match self.ctx.base(ty) {
            Ty::Array(e, _) => *e,
            _ => return v.to_string(),
        };
        let s = self.asort(&elem);
        let i = &its[0];
        if !spec {
            self.oblige(
                "index_in_range",
                format!("index {} is within the array", fmt_expr(&idxs[0])),
                line,
                pc,
                format!("(and (<= 0 {i}) (< {i} (len_{s} {t})))", i = i, s = s, t = term),
            );
        }
        let at = format!("(select (data_{} {}) {})", s, term, i);
        let inner = self.update_path(&at, &elem, &its[1..], &idxs[1..], v, line, pc, spec);
        format!(
            "(mk_{s} (len_{s} {t}) (store (data_{s} {t}) {i} {inner}))",
            s = s,
            t = term,
            i = i,
            inner = inner
        )
    }

    fn pred_term(&mut self, pred: &Expr, self_ty: Ty, term: &str, depth: usize) -> String {
        let mut env = Env::new();
        env.insert("self".to_string(), (term.to_string(), self_ty));
        self.sym(pred, &env, "true", true, depth + 1)
    }

    /// Everything a well-formed value of a type satisfies, applied to a term:
    /// its refinements, those of its fields and elements, any record
    /// condition, and array lengths. Size expressions are read in `senv`.
    /// Returns (text, solver term) pairs.
    fn wf(&mut self, ty: &Ty, term: &str, senv: &Env, depth: usize) -> Vec<(String, String)> {
        let ctx = self.ctx;
        let mut out = vec![];
        let mut t = ty.clone();
        let none = Env::new();
        for _ in 0..32 {
            match &t {
                Ty::App(n, args) => {
                    if let Some(x) = ctx.expand(n, args) {
                        t = x;
                        continue;
                    }
                    // Otherwise a sized record, handled with records below.
                }
                Ty::Array(elem, size) => {
                    let s = self.asort(&ctx.base(elem));
                    let len = format!("(len_{} {})", s, term);
                    match size {
                        Some(sz) => {
                            let st = self.sym(sz, senv, "true", true, depth + 1);
                            out.push((
                                format!("its length is {}", fmt_expr(sz)),
                                format!("(= {} {})", len, st),
                            ));
                        }
                        None => out.push((
                            "its length is not negative".to_string(),
                            format!("(>= {} 0)", len),
                        )),
                    }
                    self.qcount += 1;
                    let q = format!("q{}", self.qcount);
                    let et = format!("(select (data_{} {}) {})", s, term, q);
                    let inner = self.wf(elem, &et, senv, depth);
                    if !inner.is_empty() {
                        let texts: Vec<String> = inner.iter().map(|(t, _)| t.clone()).collect();
                        let terms: Vec<String> = inner.into_iter().map(|(_, t)| t).collect();
                        out.push((
                            format!("each element: {}", texts.join(" and ")),
                            format!(
                                "(forall (({q} Int)) (=> (and (<= 0 {q}) (< {q} {len})) {body}))",
                                q = q,
                                len = len,
                                body = and_all(&terms)
                            ),
                        ));
                    }
                    break;
                }
                _ => {}
            }
            let (name, args): (String, Vec<Expr>) = match &t {
                Ty::Named(n) => (n.clone(), vec![]),
                Ty::App(n, a) => (n.clone(), a.clone()),
                _ => break,
            };
            let td: &'a TypeDef = match ctx.types.get(&name) {
                Some(td) => td,
                None => break,
            };
            match &td.kind {
                TypeKind::Alias(b) => {
                    if let Some(p) = &td.pred {
                        let s = self.pred_term(p, ctx.base(b), term, depth);
                        out.push((format!("{} requires {}", name, fmt_expr(p)), s));
                    }
                    t = b.clone();
                }
                TypeKind::Record(fs) => {
                    // The record's own size parameters, as the arguments given.
                    let mut renv = Env::new();
                    for (p, a) in td.params.iter().zip(&args) {
                        let v = self.sym(a, senv, "true", true, depth + 1);
                        renv.insert(p.clone(), (v, Ty::Int));
                    }
                    for (f, fty) in fs {
                        let ft = format!("(f_{}_{} {})", name, f, term);
                        for (txt, s) in self.wf(fty, &ft, &renv, depth) {
                            out.push((format!("field {}: {}", f, txt), s));
                        }
                    }
                    if let Some(p) = &td.pred {
                        let mut env = renv.clone();
                        env.insert("self".to_string(), (term.to_string(), Ty::Named(name.clone())));
                        let s = self.sym(p, &env, "true", true, depth + 1);
                        out.push((format!("{} requires {}", name, fmt_expr(p)), s));
                    }
                    break;
                }
                TypeKind::Sum(vs) => {
                    for v in vs {
                        for (f, fty) in &v.fields {
                            let ft = format!("(a_{}_{} {})", v.name, f, term);
                            for (txt, s) in self.wf(fty, &ft, &none, depth) {
                                out.push((
                                    format!("{}.{}: {}", v.name, f, txt),
                                    format!("(=> ((_ is c_{}) {}) {})", v.name, term, s),
                                ));
                            }
                        }
                    }
                    break;
                }
            }
        }
        out
    }

    /// While one of the function's own contract clauses is being evaluated,
    /// records that a read inside it must have a value: an index in range, a
    /// divisor that is not zero, a spec function called within its
    /// precondition. Inside a quantifier the claim covers every value of the
    /// bound variables, whose ranges are already part of `pc`.
    fn oblige_defined(&mut self, what: String, line: usize, pc: &str, goal: String, depth: usize) {
        let clause = match (&self.wd, depth) {
            (Some(c), 0) => c.clone(),
            _ => return,
        };
        let text = format!("{}, in {}", what, clause);
        if self.binders.is_empty() {
            self.oblige("clause_defined", text, line, pc, goal);
        } else {
            let bs: Vec<String> = self.binders.iter().map(|b| format!("({} Int)", b)).collect();
            let closed = format!("(forall ({}) (=> {} {}))", bs.join(" "), pc, goal);
            self.oblige("clause_defined", text, line, "true", closed);
        }
    }

    /// Evaluate one of the function's own contract clauses, also requiring
    /// that everything it reads has a value.
    fn sym_clause(&mut self, what: &str, c: &Clause, env: &Env, pc: &str, depth: usize) -> String {
        let saved = self.wd.replace(format!("the {} clause '{}'", what, c.text));
        let t = self.sym(&c.expr, env, pc, true, depth);
        self.wd = saved;
        t
    }

    fn oblige(&mut self, kind: &'static str, text: String, line: usize, pc: &str, goal: String) {
        self.obls.push(Obligation {
            kind,
            text,
            line,
            pc: pc.to_string(),
            goal,
            downgradable: kind != "termination",
            marked_checked: false,
            nfacts: self.facts.len(),
        });
    }

    /// Obligations for building a record or variant from the given field terms.
    #[allow(clippy::too_many_arguments)]
    fn oblige_built(
        &mut self,
        owner: &'a TypeDef,
        name: &str,
        decl: &'a [(String, Ty)],
        terms: &HashMap<String, String>,
        only: Option<&[(String, Expr)]>,
        whole: &str,
        line: usize,
        pc: &str,
        depth: usize,
    ) {
        // A sized record cannot be checked where it is built, because its
        // sizes are not known there. It is checked wherever it meets a
        // declared type: as an argument, a result or an annotated variable.
        if !owner.params.is_empty() {
            return;
        }
        for (f, fty) in decl {
            if let Some(only) = only {
                if !only.iter().any(|(n, _)| n == f) {
                    continue;
                }
            }
            let term = terms.get(f).cloned().unwrap_or_else(|| "0".into());
            for (txt, goal) in self.wf(fty, &term, &Env::new(), depth) {
                self.oblige("field_refinement", format!("{}.{}: {}", name, f, txt), line, pc, goal);
            }
        }
        if let (TypeKind::Record(_), Some(p)) = (&owner.kind, &owner.pred) {
            let goal = self.pred_term(p, Ty::Named(owner.name.clone()), whole, depth);
            self.oblige(
                "field_refinement",
                format!("{} requires {}", owner.name, fmt_expr(p)),
                line,
                pc,
                goal,
            );
        }
    }

    /// Replace each named variable with a fresh unknown of the same type.
    /// Returns the new environment and what is known about the unknowns.
    fn havoc(&mut self, env: &Env, names: &[String], depth: usize) -> (Env, Vec<String>) {
        let mut out = env.clone();
        let mut known = vec![];
        for n in names {
            let ty = match env.get(n) {
                Some((_, t)) => t.clone(),
                None => continue,
            };
            let h = self.fresh(&ty);
            // The base type still holds (an array's length is never negative),
            // and so does the declared type if the variable has one.
            for (_, t) in self.wf(&ty, &h, env, depth) {
                known.push(t);
            }
            if let Some(dty) = self.var_decl.get(n).cloned() {
                for (_, t) in self.wf(&dty, &h, env, depth) {
                    known.push(t);
                }
            }
            out.insert(n.clone(), (h, ty));
        }
        (out, known)
    }

    /// Translate an expression to a solver term, collecting obligations.
    /// `pc` is the condition under which this expression is reached.
    /// In `spec` mode (inside contracts) no obligations are raised.
    fn sym(&mut self, e: &Expr, env: &Env, pc: &str, spec: bool, depth: usize) -> String {
        self.exec(e, env, pc, spec, depth).0
    }

    /// Like `sym`, but also returns the environment after the expression has
    /// run, so assignments are seen by whatever follows.
    fn exec(&mut self, e: &Expr, env: &Env, pc: &str, spec: bool, depth: usize) -> (String, Env) {
        let ctx = self.ctx;
        match e {
            Expr::Unit => ("unit".into(), env.clone()),
            Expr::Let(n, ann, v, rest) | Expr::VarDecl(n, ann, v, rest) => {
                let tv = self.sym(v, env, pc, spec, depth);
                let ty = infer(v, &tenv_of(env), ctx).unwrap_or(Ty::Int);
                if let (Some(aty), false) = (ann, spec) {
                    let line = self.cur.line;
                    for (txt, goal) in self.wf(aty, &tv, env, depth) {
                        self.oblige("let_refinement", format!("{}: {}", n, txt), line, pc, goal);
                    }
                }
                if matches!(e, Expr::VarDecl(..)) {
                    match ann {
                        Some(a) => {
                            self.var_decl.insert(n.clone(), a.clone());
                        }
                        None => {
                            self.var_decl.remove(n);
                        }
                    }
                }
                let named = self.name_value(&tv, &ty);
                let mut env2 = env.clone();
                env2.insert(n.clone(), (named, ty));
                self.exec(rest, &env2, pc, spec, depth)
            }
            Expr::Assign(n, v, rest, line) => {
                let tv = self.sym(v, env, pc, spec, depth);
                let ty = env.get(n).map(|x| x.1.clone()).unwrap_or(Ty::Int);
                if !spec {
                    if let Some(dty) = self.var_decl.get(n).cloned() {
                        for (txt, goal) in self.wf(&dty, &tv, env, depth) {
                            self.oblige("let_refinement", format!("{}: {}", n, txt), *line, pc, goal);
                        }
                    }
                }
                let named = self.name_value(&tv, &ty);
                let mut env2 = env.clone();
                env2.insert(n.clone(), (named, ty));
                self.exec(rest, &env2, pc, spec, depth)
            }
            Expr::AssignIndex(n, idxs, v, rest, line) => {
                let tv = self.sym(v, env, pc, spec, depth);
                let (cur_t, ty) = match env.get(n) {
                    Some(x) => x.clone(),
                    None => ("0".to_string(), Ty::Int),
                };
                let its: Vec<String> =
                    idxs.iter().map(|i| self.sym(i, env, pc, spec, depth)).collect();
                let new_t = self.update_path(&cur_t, &ty, &its, idxs, &tv, *line, pc, spec);
                if !spec {
                    if let Some(dty) = self.var_decl.get(n).cloned() {
                        for (txt, goal) in self.wf(&dty, &new_t, env, depth) {
                            self.oblige("let_refinement", format!("{}: {}", n, txt), *line, pc, goal);
                        }
                    }
                }
                let named = self.name_value(&new_t, &ty);
                let mut env2 = env.clone();
                env2.insert(n.clone(), (named, ty));
                self.exec(rest, &env2, pc, spec, depth)
            }
            Expr::Seq(first, rest) => {
                let (_, mut env1) = self.exec(first, env, pc, spec, depth);
                env1.retain(|k, _| env.contains_key(k));
                self.exec(rest, &env1, pc, spec, depth)
            }
            Expr::If(c, t, el) => {
                let tc = self.sym(c, env, pc, spec, depth);
                let (tt, envt) = self.exec(t, env, &and2(pc, &tc), spec, depth);
                let (te, enve) =
                    self.exec(el, env, &and2(pc, &format!("(not {})", tc)), spec, depth);
                // Join the two branches: a variable changed in either gets a
                // fresh name defined by which branch ran.
                let mut merged = env.clone();
                let mut keys: Vec<&String> = env.keys().collect();
                keys.sort();
                for k in keys {
                    let (cur_t, ty) = &env[k];
                    let a = envt.get(k).map(|x| x.0.clone()).unwrap_or_else(|| cur_t.clone());
                    let b = enve.get(k).map(|x| x.0.clone()).unwrap_or_else(|| cur_t.clone());
                    if a != b {
                        let m = self.fresh(ty);
                        self.add_fact(format!("(= {} (ite {} {} {}))", m, tc, a, b));
                        merged.insert(k.clone(), (m, ty.clone()));
                    } else if a != *cur_t {
                        merged.insert(k.clone(), (a, ty.clone()));
                    }
                }
                let term = if tt == "unit" || te == "unit" {
                    "unit".to_string()
                } else {
                    format!("(ite {} {} {})", tc, tt, te)
                };
                (term, merged)
            }
            Expr::While(w) => {
                let mut mods = assigned(&w.body);
                mods.retain(|n| env.contains_key(n));
                if spec {
                    // Loops are not allowed in contracts; stay sound regardless.
                    let (env2, _) = self.havoc(env, &mods, depth);
                    return ("unit".into(), env2);
                }
                // 1. Every invariant holds when the loop is first reached.
                for inv in &w.invariants {
                    let goal = self.sym_clause("invariant", inv, env, pc, depth);
                    self.oblige(
                        "loop_invariant",
                        format!("{} (when the loop starts)", inv.text),
                        inv.line,
                        pc,
                        goal,
                    );
                }
                // 2. From any state that satisfies the invariants and the
                //    condition, one pass of the body re-establishes them.
                let (env_h, mut known) = self.havoc(env, &mods, depth);
                for inv in &w.invariants {
                    known.push(self.sym(&inv.expr, &env_h, "true", true, depth));
                }
                let mut parts = vec![pc.to_string()];
                parts.extend(known);
                let pc_inv = and_all(&parts);
                let tc = self.sym(&w.cond, &env_h, &pc_inv, false, depth);
                let pc_body = and2(&pc_inv, &tc);
                let (_, mut env_b) = self.exec(&w.body, &env_h, &pc_body, false, depth);
                env_b.retain(|k, _| env.contains_key(k));
                for inv in &w.invariants {
                    let goal = self.sym_clause("invariant", inv, &env_b, &pc_body, depth);
                    self.oblige(
                        "loop_invariant",
                        format!("{} (after each pass of the loop)", inv.text),
                        inv.line,
                        &pc_body,
                        goal,
                    );
                }
                match &w.decreases {
                    Some(m) => {
                        let before = self.sym(m, &env_h, "true", true, depth);
                        let after = self.sym(m, &env_b, "true", true, depth);
                        self.oblige(
                            "termination",
                            format!(
                                "decreases {} gets smaller on each pass of the loop and stays non-negative",
                                fmt_expr(m)
                            ),
                            w.line,
                            &pc_body,
                            format!("(and (>= {} 0) (< {} {}))", before, after, before),
                        );
                    }
                    None => {
                        let cur = self.cur;
                        if !cur.effects.iter().any(|e| e == "diverge") {
                            let mut d = Diag::new(
                                "E0404",
                                "error",
                                "termination",
                                &cur.name,
                                w.line,
                                "this loop has no decreases clause".into(),
                            );
                            d.suggestions.push(
                                "add a decreases clause naming a quantity that shrinks on each pass"
                                    .into(),
                            );
                            d.suggestions.push("or declare the diverge effect".into());
                            self.errors.push(d);
                        }
                    }
                }
                // 3. After the loop: some state that satisfies the invariants
                //    and not the condition. Nothing else is known about it.
                let (env_x, mut after) = self.havoc(env, &mods, depth);
                for inv in &w.invariants {
                    after.push(self.sym(&inv.expr, &env_x, "true", true, depth));
                }
                let tcx = self.sym(&w.cond, &env_x, "true", true, depth);
                after.push(format!("(not {})", tcx));
                self.add_fact(format!("(=> {} {})", pc, and_all(&after)));
                ("unit".into(), env_x)
            }
            _ => (self.sym_value(e, env, pc, spec, depth), env.clone()),
        }
    }

    /// The cases of `sym` that cannot change any variable.
    fn sym_value(&mut self, e: &Expr, env: &Env, pc: &str, spec: bool, depth: usize) -> String {
        let ctx = self.ctx;
        match e {
            Expr::Int(n) => {
                if *n < 0 {
                    format!("(- {})", n.unsigned_abs())
                } else {
                    n.to_string()
                }
            }
            Expr::Bool(b) => b.to_string(),
            Expr::Quant(forall, v, lo, hi, body) => {
                if !spec && !self.cur.is_spec && !self.quantifier_reported {
                    self.quantifier_reported = true;
                    let cur = self.cur;
                    self.errors.push(Diag::new(
                        "E0304",
                        "error",
                        "quantifier_outside_contract",
                        &cur.name,
                        cur.line,
                        "forall and exists can only be used in contracts and spec functions".into(),
                    ));
                }
                let tl = self.sym(lo, env, pc, true, depth);
                let th = self.sym(hi, env, pc, true, depth);
                self.qcount += 1;
                let q = format!("q{}", self.qcount);
                let mut env2 = env.clone();
                env2.insert(v.clone(), (q.clone(), Ty::Int));
                self.binders.push(q.clone());
                // The body is only ever read for values inside the range.
                let in_range = format!("(and (<= {} {}) (< {} {}))", tl, q, q, th);
                let tb = self.sym(body, &env2, &and2(pc, &in_range), true, depth);
                self.binders.pop();
                if *forall {
                    format!(
                        "(forall (({q} Int)) (=> (and (<= {lo} {q}) (< {q} {hi})) {b}))",
                        q = q,
                        lo = tl,
                        hi = th,
                        b = tb
                    )
                } else {
                    format!(
                        "(exists (({q} Int)) (and (<= {lo} {q}) (< {q} {hi}) {b}))",
                        q = q,
                        lo = tl,
                        hi = th,
                        b = tb
                    )
                }
            }
            Expr::Float(x) => float_lit(ctx, *x),
            Expr::ArrayLit(items, _) => {
                let terms: Vec<String> =
                    items.iter().map(|i| self.sym(i, env, pc, spec, depth)).collect();
                let ety = match items.first() {
                    Some(x) => infer(x, &tenv_of(env), ctx).unwrap_or(Ty::Int),
                    None => Ty::Int,
                };
                let s = self.asort(&ety);
                let es = sort(ctx, &ety);
                let mut data = self.fresh_sort(&format!("(Array Int {})", es));
                for (i, t) in terms.iter().enumerate() {
                    data = format!("(store {} {} {})", data, i, t);
                }
                format!("(mk_{} {} {})", s, terms.len(), data)
            }
            Expr::Index(a, i, line) => {
                let ta = self.sym(a, env, pc, spec, depth);
                let ti = self.sym(i, env, pc, spec, depth);
                let elem = match infer(a, &tenv_of(env), ctx) {
                    Ok(Ty::Array(e, _)) => *e,
                    _ => return "0".into(),
                };
                let s = self.asort(&elem);
                if !spec {
                    self.oblige(
                        "index_in_range",
                        format!("index {} is within {}", fmt_expr(i), fmt_expr(a)),
                        *line,
                        pc,
                        format!("(and (<= 0 {i}) (< {i} (len_{s} {a})))", i = ti, s = s, a = ta),
                    );
                } else {
                    self.oblige_defined(
                        format!("index {} is within {}", fmt_expr(i), fmt_expr(a)),
                        *line,
                        pc,
                        format!("(and (<= 0 {i}) (< {i} (len_{s} {a})))", i = ti, s = s, a = ta),
                        depth,
                    );
                }
                format!("(select (data_{} {}) {})", s, ta, ti)
            }
            Expr::Var(n) => match env.get(n) {
                Some((t, _)) => t.clone(),
                None => {
                    if let Some((td, _)) = ctx.variants.get(n) {
                        // Make sure the type is declared to the solver even
                        // if no variable of it exists.
                        sort(ctx, &Ty::Named(td.name.clone()));
                        format!("c_{}", n)
                    } else {
                        "0".into()
                    }
                }
            },
            Expr::Unary(UnOp::Neg, a) => {
                let _ = infer(e, &tenv_of(env), ctx);
                if let Some(fname) = ctx.op_fn(e) {
                    let line = self.cur.line;
                    return self.sym_call(&fname, &[&**a], line, env, pc, spec, depth);
                }
                let t = self.sym(a, env, pc, spec, depth);
                if infer(a, &tenv_of(env), ctx) == Ok(Ty::Float) {
                    format!("(f_neg {})", t)
                } else {
                    format!("(- {})", t)
                }
            }
            Expr::Unary(UnOp::Not, a) => format!("(not {})", self.sym(a, env, pc, spec, depth)),
            Expr::Binary(op, a, b) => {
                // An operator defined by an impl is a call to its function.
                if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div) {
                    let _ = infer(e, &tenv_of(env), ctx);
                    if let Some(fname) = ctx.op_fn(e) {
                        let line = self.cur.line;
                        return self.sym_call(&fname, &[&**a, &**b], line, env, pc, spec, depth);
                    }
                }
                let ta = self.sym(a, env, pc, spec, depth);
                let aty = match op {
                    BinOp::And | BinOp::Or | BinOp::Implies => Ty::Bool,
                    _ => infer(a, &tenv_of(env), ctx).unwrap_or(Ty::Int),
                };
                if aty == Ty::Float {
                    // Floats are opaque: every operation is an unknown function.
                    let tb = self.sym(b, env, pc, spec, depth);
                    return match op {
                        BinOp::Add => format!("(f_add {} {})", ta, tb),
                        BinOp::Sub => format!("(f_sub {} {})", ta, tb),
                        BinOp::Mul => format!("(f_mul {} {})", ta, tb),
                        BinOp::Div => format!("(f_div {} {})", ta, tb),
                        BinOp::Lt => format!("(f_lt {} {})", ta, tb),
                        BinOp::Le => format!("(f_le {} {})", ta, tb),
                        BinOp::Gt => format!("(f_lt {} {})", tb, ta),
                        BinOp::Ge => format!("(f_le {} {})", tb, ta),
                        BinOp::Eq => format!("(= {} {})", ta, tb),
                        BinOp::Ne => format!("(not (= {} {}))", ta, tb),
                        _ => "0".into(),
                    };
                }
                match op {
                    BinOp::And => {
                        let tb = self.sym(b, env, &and2(pc, &ta), spec, depth);
                        format!("(and {} {})", ta, tb)
                    }
                    BinOp::Or => {
                        let tb = self.sym(b, env, &and2(pc, &format!("(not {})", ta)), spec, depth);
                        format!("(or {} {})", ta, tb)
                    }
                    BinOp::Implies => {
                        let tb = self.sym(b, env, &and2(pc, &ta), spec, depth);
                        format!("(=> {} {})", ta, tb)
                    }
                    _ => {
                        let tb = self.sym(b, env, pc, spec, depth);
                        match op {
                            BinOp::Add => format!("(+ {} {})", ta, tb),
                            BinOp::Sub => format!("(- {} {})", ta, tb),
                            BinOp::Mul => format!("(* {} {})", ta, tb),
                            BinOp::Div | BinOp::Mod => {
                                if !spec {
                                    let line = self.cur.line;
                                    self.oblige(
                                        "division_by_zero",
                                        format!("{} is not zero", fmt_expr(b)),
                                        line,
                                        pc,
                                        format!("(not (= {} 0))", tb),
                                    );
                                } else {
                                    let line = self.cur.line;
                                    self.oblige_defined(
                                        format!("{} is not zero", fmt_expr(b)),
                                        line,
                                        pc,
                                        format!("(not (= {} 0))", tb),
                                        depth,
                                    );
                                }
                                let f = if *op == BinOp::Div { "div" } else { "mod" };
                                format!("({} {} {})", f, ta, tb)
                            }
                            BinOp::Eq => self.eq_term(&aty, &ta, &tb),
                            BinOp::Ne => format!("(not {})", self.eq_term(&aty, &ta, &tb)),
                            BinOp::Lt => format!("(< {} {})", ta, tb),
                            BinOp::Le => format!("(<= {} {})", ta, tb),
                            BinOp::Gt => format!("(> {} {})", ta, tb),
                            BinOp::Ge => format!("(>= {} {})", ta, tb),
                            _ => unreachable!(),
                        }
                    }
                }
            }
            // Handled by `exec`.
            Expr::If(..)
            | Expr::Let(..)
            | Expr::VarDecl(..)
            | Expr::Assign(..)
            | Expr::AssignIndex(..)
            | Expr::Seq(..)
            | Expr::While(_)
            | Expr::Unit => self.exec(e, env, pc, spec, depth).0,
            Expr::Record(name, inits, line) => {
                let (owner, decl, is_record) = match ctx.literal_fields(name) {
                    Some(x) => x,
                    None => return "0".into(),
                };
                let mut terms = HashMap::new();
                for (f, e) in inits {
                    terms.insert(f.clone(), self.sym(e, env, pc, spec, depth));
                }
                let args: Vec<String> = decl
                    .iter()
                    .map(|(f, _)| terms.get(f).cloned().unwrap_or_else(|| "0".into()))
                    .collect();
                sort(ctx, &Ty::Named(owner.name.clone()));
                let head = if is_record { format!("mk_{}", name) } else { format!("c_{}", name) };
                let whole = if args.is_empty() { head } else { format!("({} {})", head, args.join(" ")) };
                if !spec {
                    self.oblige_built(owner, name, decl, &terms, None, &whole, *line, pc, depth);
                }
                whole
            }
            Expr::Field(a, f) => {
                let ta = self.sym(a, env, pc, spec, depth);
                let ty = infer(a, &tenv_of(env), ctx).unwrap_or(Ty::Int);
                match ctx.record_fields(&ty) {
                    Some((td, _)) => format!("(f_{}_{} {})", td.name, f, ta),
                    None => "0".into(),
                }
            }
            Expr::With(a, ups, line) => {
                let ta = self.sym(a, env, pc, spec, depth);
                let ty = infer(a, &tenv_of(env), ctx).unwrap_or(Ty::Int);
                let (td, decl) = match ctx.record_fields(&ty) {
                    Some(x) => x,
                    None => return "0".into(),
                };
                let mut terms = HashMap::new();
                for (f, _) in decl.iter() {
                    terms.insert(f.clone(), format!("(f_{}_{} {})", td.name, f, ta));
                }
                for (f, e) in ups {
                    let t = self.sym(e, env, pc, spec, depth);
                    terms.insert(f.clone(), t);
                }
                let args: Vec<String> = decl.iter().map(|(f, _)| terms[f].clone()).collect();
                let whole = format!("(mk_{} {})", td.name, args.join(" "));
                if !spec {
                    let name = td.name.clone();
                    self.oblige_built(td, &name, decl, &terms, Some(ups), &whole, *line, pc, depth);
                }
                whole
            }
            Expr::Match(subject, arms) => {
                let ts = self.sym(subject, env, pc, spec, depth);
                let ty = infer(subject, &tenv_of(env), ctx).unwrap_or(Ty::Int);
                let vs = match ctx.sum_variants(&ty) {
                    Some((_, vs)) => vs,
                    None => return "0".into(),
                };
                let mut conds: Vec<String> = vec![];
                let mut bodies: Vec<String> = vec![];
                for arm in arms {
                    let (cond, env2) = match &arm.pat {
                        Pattern::Wildcard => {
                            let nots: Vec<String> =
                                conds.iter().map(|c| format!("(not {})", c)).collect();
                            (and_all(&nots), env.clone())
                        }
                        Pattern::Variant(vn, binds) => {
                            let mut e2 = env.clone();
                            if let Some(v) = vs.iter().find(|v| &v.name == vn) {
                                for (f, b) in binds {
                                    if let Some((_, fty)) = v.fields.iter().find(|(n, _)| n == f) {
                                        e2.insert(
                                            b.clone(),
                                            (format!("(a_{}_{} {})", vn, f, ts), ctx.base(fty)),
                                        );
                                    }
                                }
                            }
                            (format!("((_ is c_{}) {})", vn, ts), e2)
                        }
                    };
                    let tb = self.sym(&arm.body, &env2, &and2(pc, &cond), spec, depth);
                    conds.push(cond);
                    bodies.push(tb);
                }
                let mut out = match bodies.last() {
                    Some(b) => b.clone(),
                    None => return "0".into(),
                };
                for i in (0..bodies.len() - 1).rev() {
                    out = format!("(ite {} {} {})", conds[i], bodies[i], out);
                }
                out
            }
            Expr::Call(name, args, _) if name == "float" && args.len() == 1 => {
                format!("(f_of_int {})", self.sym(&args[0], env, pc, spec, depth))
            }
            Expr::Call(name, args, _) if name == "ieee_eq" && args.len() == 2 => {
                let a = self.sym(&args[0], env, pc, spec, depth);
                let b = self.sym(&args[1], env, pc, spec, depth);
                format!("(f_eq {} {})", a, b)
            }
            Expr::Call(name, args, _) if name == "len" && args.len() == 1 => {
                let t = self.sym(&args[0], env, pc, spec, depth);
                match infer(&args[0], &tenv_of(env), ctx) {
                    Ok(Ty::Array(e, _)) => format!("(len_{} {})", self.asort(&e), t),
                    _ => "0".into(),
                }
            }
            Expr::Call(name, args, line) if name == "fill" && args.len() == 2 => {
                let n = self.sym(&args[0], env, pc, spec, depth);
                let v = self.sym(&args[1], env, pc, spec, depth);
                let vty = infer(&args[1], &tenv_of(env), ctx).unwrap_or(Ty::Int);
                if !spec {
                    self.oblige(
                        "call_requires",
                        format!("call to fill: the count {} is not negative", fmt_expr(&args[0])),
                        *line,
                        pc,
                        format!("(>= {} 0)", n),
                    );
                }
                let s = self.asort(&vty);
                let es = sort(ctx, &vty);
                format!("(mk_{} {} ((as const (Array Int {})) {}))", s, n, es, v)
            }
            Expr::Call(name, args, line) => {
                let refs: Vec<&Expr> = args.iter().collect();
                self.sym_call(name, &refs, *line, env, pc, spec, depth)
            }
        }
    }

    /// A call to a user function: obligations for what it requires, and a
    /// fresh result about which only its contract is known. Operators that
    /// resolve to a function come through here too.
    #[allow(clippy::too_many_arguments)]
    fn sym_call(
        &mut self,
        name: &str,
        args: &[&Expr],
        line: usize,
        env: &Env,
        pc: &str,
        spec: bool,
        depth: usize,
    ) -> String {
        let ctx = self.ctx;
        let argt: Vec<String> =
            args.iter().map(|a| self.sym(a, env, pc, spec, depth)).collect();
        let callee: &'a FnDef = match ctx.fns.get(name) {
            Some(f) => f,
            None => return "0".into(),
        };
        let ret = ctx.base(&callee.ret);
        let r = if callee.is_spec {
            // A spec function is a function to the prover too, so two calls
            // with equal arguments are known to be equal. Inside its own
            // defining axiom a recursive call uses a second name, which stops
            // the definition being unfolded without end.
            let own = self.axiom_mode && name == self.cur.name;
            let fname = format!("sf_{}{}", name, if own { "_0" } else { "" });
            if argt.is_empty() {
                fname
            } else {
                format!("({} {})", fname, argt.join(" "))
            }
        } else {
            if !self.binders.is_empty() && !self.quantifier_reported {
                self.quantifier_reported = true;
                let cur = self.cur;
                let mut d = Diag::new(
                    "E0304",
                    "error",
                    "call_inside_quantifier",
                    &cur.name,
                    line,
                    format!(
                        "'{}' is an ordinary function, so it cannot be called inside forall or exists",
                        name
                    ),
                );
                d.suggestions.push(format!("make '{}' a spec fn", name));
                self.errors.push(d);
            }
            self.fresh(&ret)
        };
        if self.axiom_mode || depth > MAX_CONTRACT_DEPTH {
            // Deep inside nested contracts: treat the call as opaque.
            return r;
        }
        let mut cenv = Env::new();
        for ((p, pty), t) in callee.params.iter().zip(&argt) {
            cenv.insert(p.clone(), (t.clone(), ctx.base(pty)));
        }
        for top_only in [true, false] {
            for ((_, pty), t) in callee.params.iter().zip(&argt) {
                self.bind_sizes(pty, t, &callee.size_params, &mut cenv, top_only);
            }
        }
        // What the callee demands of its caller.
        let mut pre: Vec<(String, String)> = vec![];
        for ((p, ty), t) in callee.params.iter().zip(&argt) {
            for (txt, term) in self.wf(ty, t, &cenv, depth) {
                pre.push((format!("argument {}: {}", p, txt), term));
            }
        }
        for c in &callee.requires {
            let t = self.sym(&c.expr, &cenv, "true", true, depth + 1);
            pre.push((c.text.clone(), t));
        }
        if spec && callee.is_spec {
            for (txt, term) in &pre {
                self.oblige_defined(
                    format!("{} requires {}", bare_name(name), txt),
                    line,
                    pc,
                    term.clone(),
                    depth,
                );
            }
        }
        if !spec && callee.is_spec && !self.cur.is_spec {
            let cur = self.cur;
            let mut d = Diag::new(
                "E0303",
                "error",
                "spec_call_outside_contract",
                &cur.name,
                line,
                format!(
                    "'{}' is a spec function, so it can only be called inside contracts or other spec functions",
                    name
                ),
            );
            d.suggestions.push(format!("remove 'spec' from '{}' to make it an ordinary function", name));
            self.errors.push(d);
        }
        if !spec {
            let cur = self.cur;
            for ef in &callee.effects {
                if !cur.effects.contains(ef) {
                    let mut d = Diag::new(
                        "E0301",
                        "error",
                        "effect_not_declared",
                        &cur.name,
                        line,
                        format!(
                            "'{}' calls '{}', which has the effect {}, but '{}' does not declare it",
                            cur.name, name, ef, cur.name
                        ),
                    );
                    d.suggestions
                        .push(format!("add {} to the effects of '{}'", ef, cur.name));
                    d.suggestions.push(format!("or remove the call to '{}'", name));
                    self.errors.push(d);
                }
            }
            for (txt, term) in &pre {
                self.oblige(
                    "call_requires",
                    format!("call to {}: {}", name, txt),
                    line,
                    pc,
                    term.clone(),
                );
            }
            if name == cur.name {
                match &cur.decreases {
                    Some(m) => {
                        let penv = self.penv.clone();
                        let at_entry = self.sym(m, &penv, "true", true, depth + 1);
                        let at_call = self.sym(m, &cenv, "true", true, depth + 1);
                        self.oblige(
                            "termination",
                            format!(
                                "decreases {} gets smaller at the recursive call and stays non-negative",
                                fmt_expr(m)
                            ),
                            line,
                            pc,
                            format!("(and (>= {} 0) (< {} {}))", at_entry, at_call, at_entry),
                        );
                    }
                    None => {
                        if !cur.effects.iter().any(|e| e == "diverge")
                            && !self.termination_reported
                        {
                            self.termination_reported = true;
                            let mut d = Diag::new(
                                "E0404",
                                "error",
                                "termination",
                                &cur.name,
                                line,
                                format!(
                                    "'{}' calls itself but has no decreases clause",
                                    cur.name
                                ),
                            );
                            d.suggestions.push(
                                "add a decreases clause naming a quantity that shrinks on each call"
                                    .into(),
                            );
                            d.suggestions
                                .push("or declare the diverge effect".into());
                            self.errors.push(d);
                        }
                    }
                }
            }
        }
        // What the caller may assume about the result.
        cenv.insert("result".into(), (r.clone(), ret));
        let mut post: Vec<String> =
            self.wf(&callee.ret, &r, &cenv, depth).into_iter().map(|(_, t)| t).collect();
        for c in &callee.ensures {
            post.push(self.sym(&c.expr, &cenv, "true", true, depth + 1));
        }
        let post = and_all(&post);
        // A spec function's definition and contract reach the prover as axioms
        // (see spec_axioms). The exception is a recursive call while the
        // function itself is being verified: there its contract is assumed for
        // the smaller arguments, which the termination proof justifies.
        let by_axiom = callee.is_spec && name != self.cur.name;
        if post != "true" && !by_axiom {
            let mut guard = vec![pc.to_string()];
            guard.extend(pre.into_iter().map(|(_, t)| t));
            self.add_fact(format!("(=> {} {})", and_all(&guard), post));
        }
        r
    }
}

/// Declarations and axioms that tell the prover what a spec function is.
///
/// Three axioms, each triggered by an application of the function:
/// its definition, with recursive calls going to a second name; that the two
/// names agree; and its contract. One application therefore unfolds the
/// definition exactly once.
fn spec_axioms<'a>(f: &'a FnDef, ctx: &Ctx<'a>) -> (Vec<String>, Vec<String>) {
    let mut s = Sym {
        ctx,
        cur: f,
        penv: Env::new(),
        fresh: 0,
        decls: vec![],
        facts: vec![],
        obls: vec![],
        errors: vec![],
        termination_reported: false,
        var_decl: HashMap::new(),
        qcount: 0,
        binders: vec![],
        axiom_mode: true,
        quantifier_reported: true,
        wd: None,
    };
    let mut env = Env::new();
    let mut bound = vec![];
    let mut sorts = vec![];
    let mut args = vec![];
    for (p, ty) in &f.params {
        let b = format!("b_{}", p);
        let so = sort(ctx, ty);
        bound.push(format!("({} {})", b, so));
        sorts.push(so);
        args.push(b.clone());
        env.insert(p.clone(), (b, ctx.base(ty)));
    }
    for top_only in [true, false] {
        for (p, ty) in &f.params {
            let t = env[p].0.clone();
            s.bind_sizes(ty, &t, &f.size_params, &mut env, top_only);
        }
    }
    let app = |suffix: &str| {
        if args.is_empty() {
            format!("sf_{}{}", f.name, suffix)
        } else {
            format!("(sf_{}{} {})", f.name, suffix, args.join(" "))
        }
    };
    let mut pre = vec![];
    for (p, ty) in &f.params {
        let t = env[p].0.clone();
        for (_, x) in s.wf(ty, &t, &env, 0) {
            pre.push(x);
        }
    }
    for c in &f.requires {
        pre.push(s.sym(&c.expr, &env, "true", true, 0));
    }
    let pre = and_all(&pre);
    let ret_sort = sort(ctx, &f.ret);
    let mut decls = vec![
        format!("(declare-fun sf_{} ({}) {})", f.name, sorts.join(" "), ret_sort),
        format!("(declare-fun sf_{}_0 ({}) {})", f.name, sorts.join(" "), ret_sort),
    ];
    let quant = |inner: String| {
        if bound.is_empty() {
            inner
        } else {
            format!("(forall ({}) (! {} :pattern ({})))", bound.join(" "), inner, app(""))
        }
    };
    let mut axioms = vec![quant(format!("(= {} {})", app(""), app("_0")))];
    if let Some(body) = &f.body {
        let bt = s.sym(body, &env, "true", true, 0);
        axioms.push(quant(format!("(=> {} (= {} {}))", pre, app(""), bt)));
    }
    let mut renv = env.clone();
    renv.insert("result".into(), (app(""), ctx.base(&f.ret)));
    let mut post: Vec<String> =
        s.wf(&f.ret, &app(""), &env, 0).into_iter().map(|(_, t)| t).collect();
    for c in &f.ensures {
        post.push(s.sym(&c.expr, &renv, "true", true, 0));
    }
    let post = and_all(&post);
    if post != "true" {
        axioms.push(quant(format!("(=> {} {})", pre, post)));
    }
    decls.extend(s.decls);
    (decls, axioms)
}

/// Functions that take part in a cycle of calls through other functions.
/// Termination is only proven for a function calling itself, so such a cycle
/// could hide a definition that never ends.
fn mutual_recursion(m: &Module) -> Vec<&FnDef> {
    let mut calls: HashMap<&str, Vec<String>> = HashMap::new();
    for f in &m.fns {
        let mut out = vec![];
        let mut note = |e: &Expr| {
            walk(e, &mut |x| {
                if let Expr::Call(n, _, _) = x {
                    if !out.contains(n) {
                        out.push(n.clone());
                    }
                }
            })
        };
        if let Some(b) = &f.body {
            note(b);
        }
        for c in f.requires.iter().chain(f.ensures.iter()) {
            note(&c.expr);
        }
        calls.insert(f.name.as_str(), out);
    }
    let reaches = |from: &str, to: &str| -> bool {
        let mut seen: Vec<String> = vec![];
        let mut stack: Vec<String> = calls.get(from).cloned().unwrap_or_default();
        while let Some(n) = stack.pop() {
            if n == to {
                return true;
            }
            if seen.contains(&n) {
                continue;
            }
            if let Some(next) = calls.get(n.as_str()) {
                stack.extend(next.iter().cloned());
            }
            seen.push(n);
        }
        false
    };
    m.fns
        .iter()
        .filter(|f| {
            calls
                .get(f.name.as_str())
                .map(|cs| cs.iter().any(|c| c != &f.name && reaches(c, &f.name)))
                .unwrap_or(false)
        })
        .collect()
}

fn generate<'a>(f: &'a FnDef, ctx: &Ctx<'a>, diags: &mut Vec<Diag>) -> Work<'a> {
    let mut s = Sym {
        ctx,
        cur: f,
        penv: Env::new(),
        fresh: 0,
        decls: vec![],
        facts: vec![],
        obls: vec![],
        errors: vec![],
        termination_reported: false,
        var_decl: HashMap::new(),
        qcount: 0,
        binders: vec![],
        axiom_mode: false,
        quantifier_reported: false,
        wd: None,
    };
    let mut params = vec![];
    let mut assumptions = vec![];
    for n in &f.size_params {
        let name = format!("p_{}", n);
        s.decls.push(format!("(declare-const {} Int)", name));
        assumptions.push(format!("(>= {} 0)", name));
        s.penv.insert(n.clone(), (name, Ty::Int));
    }
    for (p, ty) in &f.params {
        let name = format!("p_{}", p);
        s.decls.push(format!("(declare-const {} {})", name, sort(ctx, ty)));
        s.penv.insert(p.clone(), (name.clone(), ctx.base(ty)));
        params.push((p.clone(), name, ty.clone()));
    }
    let penv = s.penv.clone();
    for (p, ty) in &f.params {
        let term = penv[p].0.clone();
        for (_, t) in s.wf(ty, &term, &penv, 0) {
            assumptions.push(t);
        }
    }
    for c in &f.requires {
        let t = s.sym_clause("requires", c, &penv, "true", 0);
        assumptions.push(t);
    }
    let body = f.body.as_ref().expect("generate is only called for functions with a body");
    let body_t = s.sym(body, &penv, "true", false, 0);
    s.decls.push(format!("(declare-const res_ {})", sort(ctx, &f.ret)));
    s.add_fact(format!("(= res_ {})", body_t));
    for (txt, goal) in s.wf(&f.ret, "res_", &penv, 0) {
        s.oblige("return_refinement", format!("the result: {}", txt), f.line, "true", goal);
    }
    let mut renv = penv.clone();
    renv.insert("result".into(), ("res_".into(), ctx.base(&f.ret)));
    for c in &f.ensures {
        let goal = s.sym_clause("ensures", c, &renv, "true", 0);
        let nfacts = s.facts.len();
        s.obls.push(Obligation {
            kind: "ensures",
            text: c.text.clone(),
            line: c.line,
            pc: "true".into(),
            goal,
            downgradable: true,
            marked_checked: c.checked,
            nfacts,
        });
    }
    diags.append(&mut s.errors);
    Work { f, params, decls: s.decls, assumptions, facts: s.facts, obls: s.obls }
}

/// A contract broken by a generated test input.
struct TestFailure {
    kind: &'static str,
    msg: String,
    args: Vec<Val>,
}

/// A small value of a type, varied by `seed`. Sizes come from `sizes`.
fn gen_val(
    ctx: &Ctx,
    it: &mut Interp,
    ty: &Ty,
    sizes: &HashMap<String, Val>,
    seed: usize,
) -> Option<Val> {
    match ty {
        Ty::Int => Some(Val::Int([0, 1, -1, 2, 5, 3][seed % 6])),
        Ty::Bool => Some(Val::Bool(seed % 2 == 0)),
        Ty::Float => Some(Val::Float([0.0, 1.0, -2.5][seed % 3])),
        Ty::Unit | Ty::Inst(..) => None,
        Ty::App(n, args) => {
            if let Some(t) = ctx.expand(n, args) {
                return gen_val(ctx, it, &t, sizes, seed);
            }
            // A sized record: generate its fields under its own sizes, then set
            // any field its condition equates to a size.
            let (td, fs, _) = ctx.record_app(ty)?;
            let mut inner: HashMap<String, Val> = HashMap::new();
            for (p, a) in td.params.iter().zip(args) {
                inner.insert(p.clone(), it.eval(a, sizes, "<test>").ok()?);
            }
            let mut vals = vec![];
            for (i, (f, t)) in fs.iter().enumerate() {
                vals.push((f.clone(), gen_val(ctx, it, t, &inner, seed + i)?));
            }
            if let Some(p) = &td.pred {
                for c in conjuncts(p) {
                    if let Some((f, name)) = field_equation(c) {
                        if let (Some(slot), Some(v)) =
                            (vals.iter_mut().find(|(n, _)| n == f), inner.get(name))
                        {
                            slot.1 = v.clone();
                        }
                    }
                }
            }
            Some(Val::Record(n.clone(), vals))
        }
        Ty::Array(e, size) => {
            let n = match size {
                Some(sz) => match it.eval(sz, sizes, "<test>").ok()? {
                    Val::Int(n) => n,
                    _ => return None,
                },
                None => (seed % 4) as i128,
            };
            if !(0..=8).contains(&n) {
                return None;
            }
            let mut items = vec![];
            for i in 0..n {
                items.push(gen_val(ctx, it, e, sizes, seed + i as usize)?);
            }
            Some(Val::Array(items))
        }
        Ty::Named(n) => {
            let td = *ctx.types.get(n)?;
            match &td.kind {
                TypeKind::Alias(b) => gen_val(ctx, it, b, sizes, seed),
                TypeKind::Record(fs) => {
                    let mut vals = vec![];
                    for (i, (f, t)) in fs.iter().enumerate() {
                        vals.push((f.clone(), gen_val(ctx, it, t, sizes, seed + i)?));
                    }
                    Some(Val::Record(n.clone(), vals))
                }
                TypeKind::Sum(vs) => {
                    let v = &vs[seed % vs.len()];
                    let mut vals = vec![];
                    for (i, (f, t)) in v.fields.iter().enumerate() {
                        vals.push((f.clone(), gen_val(ctx, it, t, sizes, seed + i)?));
                    }
                    Some(Val::Variant(v.name.clone(), vals))
                }
            }
        }
    }
}

/// Run a function on a few hundred small inputs and collect the contracts it
/// breaks. Used when the solver cannot decide an obligation: a failing run is
/// a real counterexample, whatever the solver said.
fn run_tests(ctx: &Ctx, f: &FnDef) -> Vec<TestFailure> {
    run_tests_up_to(ctx, f, 400)
}

fn run_tests_up_to(ctx: &Ctx, f: &FnDef, limit: usize) -> Vec<TestFailure> {
    let mut out: Vec<TestFailure> = vec![];
    let combos = 4usize.pow(f.size_params.len().min(3) as u32);
    let mut runs = 0;
    for c in 0..combos {
        let mut sizes = HashMap::new();
        let mut x = c;
        for n in &f.size_params {
            sizes.insert(n.clone(), Val::Int((x % 4) as i128));
            x /= 4;
        }
        for seed in 0..6 {
            if runs >= limit || out.len() >= 20 {
                return out;
            }
            runs += 1;
            let mut it = Interp::new(ctx, 20_000);
            let mut args = vec![];
            for (i, (_, ty)) in f.params.iter().enumerate() {
                match gen_val(ctx, &mut it, ty, &sizes, seed + i) {
                    Some(v) => args.push(v),
                    None => break,
                }
            }
            if args.len() != f.params.len() {
                continue;
            }
            // A violation blamed on "<test>" means the inputs themselves were
            // not allowed, which is not a failure of the function.
            if let Err(RunErr::Violation { kind, func, msg }) =
                it.call(&f.name, args.clone(), "<test>")
            {
                if func == f.name && !out.iter().any(|t| t.kind == kind && t.msg == msg) {
                    out.push(TestFailure { kind, msg, args });
                }
            }
        }
    }
    out
}

fn script_for(w: &Work, axioms: &[(String, Vec<String>)]) -> String {
    let mut out = String::new();
    out.push_str("(push)\n");
    // Every spec function's axioms except this function's own: a function is
    // verified without assuming its own definition is sound.
    for (name, list) in axioms {
        if name != &w.f.name {
            for a in list {
                out.push_str(&format!("(assert {})\n", a));
            }
        }
    }
    for d in &w.decls {
        out.push_str(d);
        out.push('\n');
    }
    for a in &w.assumptions {
        out.push_str(&format!("(assert {})\n", a));
    }
    // First question: can the preconditions be met at all?
    out.push_str("(check-sat)\n");
    let names: Vec<&str> = w.params.iter().map(|(_, n, _)| n.as_str()).collect();
    // Obligations are in program order, so facts are asserted as they become
    // available and never before.
    let mut asserted = 0;
    for o in &w.obls {
        while asserted < o.nfacts.min(w.facts.len()) {
            out.push_str(&format!("(assert {})\n", w.facts[asserted]));
            asserted += 1;
        }
        out.push_str("(push)\n");
        out.push_str(&format!("(assert (not (=> {} {})))\n", o.pc, o.goal));
        out.push_str("(check-sat)\n");
        if !names.is_empty() {
            out.push_str(&format!("(get-value ({}))\n", names.join(" ")));
        }
        out.push_str("(pop)\n");
    }
    out.push_str("(pop)\n");
    out
}

/// The text between the first pair of single quotes, which is where a
/// "has no value" message names its clause.
fn quoted(msg: &str) -> String {
    let mut parts = msg.splitn(2, '\'');
    parts.next();
    match parts.next() {
        Some(rest) => match rest.find("' has no value") {
            Some(end) => rest[..end].to_string(),
            None => String::new(),
        },
        None => String::new(),
    }
}

fn undefined_suggestions() -> Vec<String> {
    vec![
        "guard the clause so it is only read when it has a value, for example 'n >= 1 implies ...'"
            .to_string(),
        "or add a requires clause that excludes these inputs".to_string(),
    ]
}

fn kind_label(kind: &str) -> &'static str {
    match kind {
        "ensures" => "postcondition",
        "return_refinement" => "return type refinement",
        "call_requires" => "precondition of a call",
        "division_by_zero" => "division",
        "let_refinement" => "refinement of a local",
        "field_refinement" => "condition on a constructed value",
        "loop_invariant" => "loop invariant",
        "index_in_range" => "index bound",
        "clause_defined" => "requirement that a contract clause has a value",
        "termination" => "termination",
        _ => "obligation",
    }
}

fn suggestions_for(kind: &str, f: &FnDef, level: Level) -> Vec<String> {
    let mut v = match kind {
        "ensures" | "return_refinement" => vec![
            format!("fix the body of '{}' so the guarantee holds", f.name),
            "or add a requires clause that excludes the failing inputs".to_string(),
        ],
        "call_requires" => vec![
            "guard the call with an 'if' that establishes the condition".to_string(),
            format!("or add the condition to the requires of '{}'", f.name),
        ],
        "division_by_zero" => vec![
            "guard the division with an 'if'".to_string(),
            "or add a requires clause stating the divisor is not zero".to_string(),
        ],
        "let_refinement" => vec!["guard the binding, or drop the refined type".to_string()],
        "field_refinement" => vec![
            "guard the construction with an 'if' that establishes the condition".to_string(),
            format!("or add the condition to the requires of '{}'", f.name),
        ],
        "index_in_range" => vec![
            "guard the index with an 'if', or bound it in a loop invariant".to_string(),
            format!("or add a requires clause to '{}' that bounds it", f.name),
        ],
        "loop_invariant" => vec![
            "if the invariant is true but not proven, it may be too weak to prove itself: add what else stays true on every pass".to_string(),
            "or correct the invariant or the loop body".to_string(),
        ],
        "termination" => vec![
            "choose a decreases measure that shrinks on every pass or recursive call".to_string(),
        ],
        _ => vec![],
    };
    if level != Level::Checked && kind != "termination" {
        v.push("or move the module to level: checked to enforce this at runtime".to_string());
    }
    v
}

pub fn check_module(m: &Module, z3: &str, timeout_ms: u64) -> Report {
    let t0 = Instant::now();
    let mut diags: Vec<Diag> = vec![];
    let (ctx, dup_errors) = Ctx::build(m);
    for (line, msg) in dup_errors {
        diags.push(Diag::new("E0201", "error", "type_error", "", line, msg));
    }
    let order = match ctx.type_order(m) {
        Ok(o) => o,
        Err((line, msg)) => {
            diags.push(Diag::new("E0201", "error", "type_error", "", line, msg));
            vec![]
        }
    };
    if diags.is_empty() {
        for td in &m.types {
            // Every type a definition mentions must itself be well formed.
            let sizes: HashMap<String, Ty> =
                td.params.iter().map(|n| (n.clone(), Ty::Int)).collect();
            let none = HashMap::new();
            let mentioned: Vec<(&Ty, &HashMap<String, Ty>)> = match &td.kind {
                TypeKind::Alias(b) => vec![(b, &sizes)],
                TypeKind::Record(fs) => fs.iter().map(|(_, t)| (t, &sizes)).collect(),
                TypeKind::Sum(vs) => {
                    vs.iter().flat_map(|v| v.fields.iter().map(|(_, t)| (t, &none))).collect()
                }
            };
            for (t, scope) in mentioned {
                if let Err(msg) = known(&ctx, t, scope) {
                    diags.push(Diag::new(
                        "E0201",
                        "error",
                        "type_error",
                        "",
                        td.line,
                        format!("type '{}': {}", td.name, msg),
                    ));
                }
            }
            let self_ty = match &td.kind {
                TypeKind::Alias(b) => ctx.base(b),
                _ => Ty::Named(td.name.clone()),
            };
            if let Some(p) = &td.pred {
                let mut env = sizes.clone();
                env.insert("self".to_string(), self_ty);
                let res = infer(p, &env, &ctx)
                    .and_then(|t| want(&t, &Ty::Bool, "a type's where condition"));
                if let Err(msg) = res {
                    diags.push(Diag::new(
                        "E0201",
                        "error",
                        "type_error",
                        "",
                        td.line,
                        format!("type '{}': {}", td.name, msg),
                    ));
                }
            }
        }
    }
    for f in mutual_recursion(m) {
        let mut d = Diag::new(
            "E0404",
            "error",
            "termination",
            &f.name,
            f.line,
            format!(
                "'{}' is part of a cycle of functions that call each other, which is not supported",
                f.name
            ),
        );
        d.suggestions.push("merge the functions into one that calls itself".into());
        diags.push(d);
    }
    let types_ok = !diags.iter().any(|d| d.kind == "type_error");

    let mut summaries: Vec<FnSummary> = vec![];
    let mut works: Vec<Work> = vec![];
    let mut typed_ok: HashMap<String, bool> = HashMap::new();
    for f in &m.fns {
        if f.is_pub && f.intent.is_none() {
            let mut d = Diag::new(
                "W0701",
                "warning",
                "missing_intent",
                &f.name,
                f.line,
                format!("public function '{}' has no intent clause", f.name),
            );
            d.suggestions.push("add intent: \"...\" stating the purpose in one sentence".into());
            diags.push(d);
        }
        if f.is_pub && !f.is_extern && f.examples.is_empty() {
            let mut d = Diag::new(
                "W0702",
                "warning",
                "missing_examples",
                &f.name,
                f.line,
                format!("public function '{}' has no examples", f.name),
            );
            d.suggestions.push("add an examples clause with at least one concrete call".into());
            diags.push(d);
        }
        let ok = if !types_ok {
            false
        } else {
            match typecheck_fn(f, &ctx) {
                Ok(()) => true,
                Err(msg) => {
                    diags.push(Diag::new("E0201", "error", "type_error", &f.name, f.line, msg));
                    false
                }
            }
        };
        typed_ok.insert(f.name.clone(), ok);
        if ok && f.body.is_some() {
            works.push(generate(f, &ctx, &mut diags));
        } else if f.body.is_some() {
            summaries.push(FnSummary {
                name: f.name.clone(),
                proven: 0,
                checked: 0,
                failed: 0,
                errors: 0,
                deferred: 0,
                skipped: true,
            });
        }
    }

    let _ = &order;
    let mut axioms: Vec<(String, Vec<String>)> = vec![];
    let mut axiom_decls: Vec<String> = vec![];
    for f in &m.fns {
        if f.is_spec && typed_ok.get(&f.name) == Some(&true) {
            let (d, a) = spec_axioms(f, &ctx);
            axiom_decls.extend(d);
            axioms.push((f.name.clone(), a));
        }
    }
    let mut script = format!("(set-option :timeout {})\n", timeout_ms);
    // Without model-based instantiation the solver answers "unknown" at once
    // when a quantified obligation does not follow, instead of searching until
    // the timeout. Proofs are unaffected on everything tried so far, and
    // counterexamples for those cases come from running tests instead.
    script.push_str("(set-option :smt.mbqi false)\n");
    script.push_str(FLOAT_PRELUDE);
    for i in 0..ctx.float_lits.borrow().len() {
        script.push_str(&format!("(declare-const fl{} F64)\n", i));
    }
    for d in ctx.decls.borrow().iter() {
        script.push_str(d);
        script.push('\n');
    }
    for d in &axiom_decls {
        script.push_str(d);
        script.push('\n');
    }
    for w in &works {
        script.push_str(&script_for(w, &axioms));
    }
    if std::env::var("ATTESA_DUMP_SMT").is_ok() {
        eprintln!("{}", script);
    }
    let gen_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let t1 = Instant::now();
    let solver_out = if works.is_empty() { Ok(String::new()) } else { run_z3(z3, &script) };
    let solver_ms = t1.elapsed().as_secs_f64() * 1000.0;

    let items: Vec<S> = match &solver_out {
        Ok(text) => parse_all(text),
        Err(msg) => {
            diags.push(Diag::new("E0001", "error", "solver_unavailable", "", 0, msg.clone()));
            vec![]
        }
    };
    // A solver error other than "no model after a proof" means the script
    // itself was malformed. Report it once, not once per obligation.
    let mut protocol_error = false;
    for it in &items {
        if let S::L(v) = it {
            if let (Some(S::A(head)), Some(S::A(msg))) = (v.first(), v.get(1)) {
                if head == "error" && !msg.contains("model is not available") {
                    protocol_error = true;
                    diags.push(Diag::new(
                        "E0002",
                        "error",
                        "solver_protocol",
                        "",
                        0,
                        format!("the solver rejected the generated script: {}", msg),
                    ));
                    break;
                }
            }
        }
    }
    let mut records: Vec<ObRecord> = vec![];
    let mut cursor = 0;
    let take = |cursor: &mut usize| -> Option<S> {
        let it = items.get(*cursor).cloned();
        *cursor += 1;
        it
    };
    let status = |s: &Option<S>| -> String {
        match s {
            Some(S::A(a)) => a.clone(),
            Some(S::L(_)) => "an error".into(),
            None => "nothing".into(),
        }
    };

    for w in &works {
        let f = w.f;
        let mut sum = FnSummary {
            name: f.name.clone(),
            proven: 0,
            checked: 0,
            failed: 0,
            errors: 0,
            deferred: 0,
            skipped: false,
        };
        let vac = status(&take(&mut cursor));
        if vac == "unsat" {
            let mut d = Diag::new(
                "E0403",
                "error",
                "unsatisfiable_requires",
                &f.name,
                f.line,
                format!(
                    "no input can satisfy the requires clauses and parameter types of '{}', so any body would pass",
                    f.name
                ),
            );
            d.suggestions.push("relax the requires clauses so that some input is allowed".into());
            diags.push(d);
            sum.failed += 1;
        }
        let mut needs_abort = false;
        let mut refuted = false;
        let mut tests: Option<Vec<TestFailure>> = None;
        for o in &w.obls {
            let st = status(&take(&mut cursor));
            let values = if w.params.is_empty() { None } else { take(&mut cursor) };
            let mut note = |status: &'static str| {
                records.push(ObRecord {
                    function: f.name.clone(),
                    kind: o.kind,
                    clause: o.text.clone(),
                    status,
                })
            };
            if protocol_error {
                sum.failed += 1;
                note("not_proven");
                continue;
            }
            if st != "sat" && st != "unsat" && st != "unknown" && st != "timeout" {
                diags.push(Diag::new(
                    "E0002",
                    "error",
                    "solver_protocol",
                    &f.name,
                    o.line,
                    format!("unexpected answer from the solver: {}", st),
                ));
                sum.failed += 1;
                note("not_proven");
                continue;
            }
            if o.marked_checked && m.level != Level::Checked {
                let mut d = Diag::new(
                    "E0405",
                    "error",
                    "checked_not_allowed",
                    &f.name,
                    o.line,
                    format!(
                        "ensures(checked) is not allowed in a module at level {}",
                        level_name(m.level)
                    ),
                );
                d.clause = o.text.clone();
                d.suggestions.push("remove the (checked) marker and prove the clause".into());
                d.suggestions.push("or move the module to level: checked".into());
                diags.push(d);
                sum.failed += 1;
                note("not_proven");
                continue;
            }
            if st == "unsat" {
                sum.proven += 1;
                note("proven");
                if o.marked_checked {
                    let mut d = Diag::new(
                        "I0602",
                        "info",
                        "checked_marker_not_needed",
                        &f.name,
                        o.line,
                        "this clause is proven, so its (checked) marker can be removed".into(),
                    );
                    d.clause = o.text.clone();
                    diags.push(d);
                }
                continue;
            }

            // Not proven. Read the candidate counterexample and try to confirm
            // it by actually running the function on it.
            let mut cex: Vec<(String, String)> = vec![];
            let mut args: Vec<Val> = vec![];
            if st == "sat" {
                if let Some(S::L(pairs)) = &values {
                    for (src, smt_name, ty) in &w.params {
                        for pair in pairs {
                            if let S::L(kv) = pair {
                                if kv.len() == 2 {
                                    if let S::A(k) = &kv[0] {
                                        if k == smt_name {
                                            if let Some(v) = val_from_s(&ctx, ty, &kv[1]) {
                                                cex.push((src.clone(), val_text(&v)));
                                                args.push(v);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let mut confirmed: Option<bool> = None;
            // Set when running the function showed that one of its own
            // contract clauses has no value for some input.
            let mut undefined = false;
            let mut run_note = String::new();
            let mut ran_out = false;
            if st == "sat" && args.len() == w.params.len() && o.kind == "termination" {
                // Termination cannot be confirmed by running, but a run that
                // exhausts the step limit is strong evidence.
                let mut it = Interp::new(&ctx, 200_000);
                if let Err(RunErr::Other(msg)) = it.call(&f.name, args.clone(), &f.name) {
                    ran_out = msg == "step limit reached" || msg == "recursion too deep";
                }
            }
            if st == "sat" && args.len() == w.params.len() && o.kind != "termination" {
                let mut it = Interp::new(&ctx, 200_000);
                match it.call(&f.name, args, &f.name) {
                    Err(RunErr::Violation { kind, func, msg }) if kind == o.kind && func == f.name => {
                        confirmed = Some(true);
                        run_note = msg;
                    }
                    Err(RunErr::Violation { kind: "contract_undefined", func, msg })
                        if func == f.name =>
                    {
                        confirmed = Some(true);
                        undefined = true;
                        run_note = msg;
                    }
                    Err(RunErr::Other(msg)) => {
                        run_note = format!("could not replay the counterexample: {}", msg);
                    }
                    _ => confirmed = Some(false),
                }
            }

            // No confirmed counterexample from the solver: try generated inputs.
            // Skipped once the function has a confirmed failure: what follows is
            // usually the same mistake again and is deferred below.
            if confirmed != Some(true) && !refuted && o.kind != "termination" {
                let found = tests.get_or_insert_with(|| run_tests(&ctx, f));
                let hit = found
                    .iter()
                    .find(|t| {
                        t.kind == o.kind && (o.kind != "ensures" || t.msg.ends_with(&o.text))
                    })
                    .or_else(|| found.iter().find(|t| t.kind == "contract_undefined"));
                if let Some(t) = hit {
                    undefined = t.kind == "contract_undefined";
                    confirmed = Some(true);
                    run_note = t.msg.clone();
                    cex = w
                        .params
                        .iter()
                        .zip(&t.args)
                        .map(|((src, _, _), v)| (src.clone(), val_text(v)))
                        .collect();
                }
            }

            if confirmed == Some(true) && undefined {
                let mut d = Diag::new(
                    "E0407",
                    "error",
                    "contract_undefined",
                    &f.name,
                    o.line,
                    run_note.clone(),
                );
                d.clause = quoted(&run_note);
                d.counterexample = cex;
                d.confirmed = Some(true);
                d.suggestions = undefined_suggestions();
                // The same clause can fail two obligations: that it has a
                // value, and that it holds. Report it once.
                let seen = diags.iter().any(|x| {
                    x.code == "E0407" && x.function == d.function && x.message == d.message
                });
                if seen {
                    sum.deferred += 1;
                    note("deferred");
                } else {
                    diags.push(d);
                    sum.failed += 1;
                    note("refuted");
                }
                refuted = true;
            } else if confirmed == Some(true) {
                let mut d = Diag::new(
                    "E0401",
                    "error",
                    "contract_refuted",
                    &f.name,
                    o.line,
                    format!("the {} does not hold: {}", kind_label(o.kind), run_note),
                );
                d.clause = o.text.clone();
                d.counterexample = cex;
                d.confirmed = Some(true);
                d.suggestions = suggestions_for(o.kind, f, Level::Checked);
                diags.push(d);
                sum.failed += 1;
                refuted = true;
                note("refuted");
            } else if m.level == Level::Checked && o.downgradable {
                sum.checked += 1;
                needs_abort = true;
                note("runtime_checked");
                let mut d = Diag::new(
                    "I0601",
                    "info",
                    "runtime_checked",
                    &f.name,
                    o.line,
                    format!("the {} is not proven and will be checked at runtime", kind_label(o.kind)),
                );
                d.clause = o.text.clone();
                diags.push(d);
            } else if refuted && o.kind != "termination" {
                // Most likely the same mistake seen from further downstream.
                sum.deferred += 1;
                note("deferred");
            } else {
                note("not_proven");
                let why = if ran_out {
                    "running it on the inputs below did not finish within the step limit"
                } else if st == "sat" && o.kind == "termination" {
                    "the solver found inputs for which the measure may not shrink"
                } else if st == "sat" {
                    "the solver found a possible counterexample, which could not be confirmed by running it"
                } else {
                    "the solver gave up within the time limit"
                };
                let code = if o.kind == "termination" { "E0404" } else { "E0402" };
                let kind = if o.kind == "termination" { "termination" } else { "not_proven" };
                let mut d = Diag::new(
                    code,
                    "error",
                    kind,
                    &f.name,
                    o.line,
                    format!("the {} could not be proven: {}", kind_label(o.kind), why),
                );
                d.clause = o.text.clone();
                d.counterexample = cex;
                d.confirmed = confirmed;
                if !run_note.is_empty() {
                    d.message.push_str(&format!(" ({})", run_note));
                }
                d.suggestions = suggestions_for(o.kind, f, m.level);
                if o.kind != "termination" && f.body.as_ref().map(has_loop).unwrap_or(false) {
                    d.suggestions.insert(
                        0,
                        "a loop invariant may say too little: after a loop, only its invariants and the failed condition are known".to_string(),
                    );
                }
                diags.push(d);
                sum.failed += 1;
            }
        }
        if needs_abort && !f.effects.iter().any(|e| e == "abort") {
            let mut d = Diag::new(
                "E0302",
                "error",
                "abort_not_declared",
                &f.name,
                f.line,
                format!(
                    "'{}' has runtime-checked contracts, so it can stop the program, but it does not declare the abort effect",
                    f.name
                ),
            );
            d.suggestions.push(format!("add abort to the effects of '{}'", f.name));
            diags.push(d);
            sum.failed += 1;
        }
        summaries.push(sum);
    }

    // Examples: run each one in the interpreter.
    let mut examples_run = 0;
    let mut examples_failed = 0;
    for f in &m.fns {
        if typed_ok.get(&f.name) != Some(&true) {
            continue;
        }
        for c in &f.examples {
            examples_run += 1;
            let mut it = Interp::new(&ctx, 200_000);
            let env = HashMap::new();
            let failure = match it.eval(&c.expr, &env, "example") {
                Ok(Val::Bool(true)) => None,
                Ok(_) => Some("the example evaluates to false".to_string()),
                Err(RunErr::Violation { msg, .. }) => Some(format!("a contract was broken: {}", msg)),
                Err(RunErr::Other(msg)) => Some(msg),
            };
            if let Some(msg) = failure {
                examples_failed += 1;
                let mut d = Diag::new("E0501", "error", "example_failed", &f.name, c.line, msg);
                d.clause = c.text.clone();
                d.suggestions.push("correct the example, or fix the function".into());
                diags.push(d);
            }
        }
    }

    // A spec function's definition is handed to the prover as an axiom. If
    // the function did not verify, that axiom cannot be trusted, and nor can
    // any proof in a function that uses it.
    let failed_specs: Vec<String> = m
        .fns
        .iter()
        .filter(|f| f.is_spec)
        .filter(|f| {
            typed_ok.get(&f.name) != Some(&true)
                || diags.iter().any(|d| d.severity == "error" && d.function == f.name)
        })
        .map(|f| f.name.clone())
        .collect();
    if !failed_specs.is_empty() {
        let mut direct: HashMap<String, Vec<String>> = HashMap::new();
        for f in &m.fns {
            let mut out: Vec<String> = vec![];
            let mut note = |e: &Expr| {
                walk(e, &mut |x| {
                    if let Expr::Call(n, _, _) = x {
                        if !out.contains(n) {
                            out.push(n.clone());
                        }
                    }
                })
            };
            if let Some(b) = &f.body {
                note(b);
            }
            for c in f.requires.iter().chain(f.ensures.iter()) {
                note(&c.expr);
            }
            direct.insert(f.name.clone(), out);
        }
        for f in &m.fns {
            if failed_specs.contains(&f.name) {
                continue;
            }
            let mut seen: Vec<String> = vec![];
            let mut stack: Vec<String> = direct.get(&f.name).cloned().unwrap_or_default();
            let mut culprit: Option<String> = None;
            while let Some(n) = stack.pop() {
                if seen.contains(&n) {
                    continue;
                }
                if failed_specs.contains(&n) {
                    culprit = Some(n);
                    break;
                }
                if let Some(next) = direct.get(&n) {
                    stack.extend(next.iter().cloned());
                }
                seen.push(n);
            }
            if let Some(bad) = culprit {
                let mut d = Diag::new(
                    "E0406",
                    "error",
                    "depends_on_failed_spec",
                    &f.name,
                    f.line,
                    format!(
                        "'{}' relies on the spec function '{}', which did not verify, so nothing proven here can be trusted",
                        f.name, bad
                    ),
                );
                d.suggestions.push(format!("fix '{}' first", bad));
                diags.push(d);
            }
        }
    }

    for sum in summaries.iter_mut() {
        sum.errors =
            diags.iter().filter(|d| d.severity == "error" && d.function == sum.name).count();
    }

    Report {
        module: m.name.clone(),
        obligations: records,
        level: m.level,
        diags,
        fns: summaries,
        examples_run,
        examples_failed,
        gen_ms,
        solver_ms,
        total_ms: t0.elapsed().as_secs_f64() * 1000.0,
    }
}
