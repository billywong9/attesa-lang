//! The checker: type checking, effect checking, and proof obligations
//! discharged by the solver. Unproven obligations are handled according to
//! the module's strictness level.

use crate::ast::*;
use crate::interp::{val_text, Interp, RunErr, Val};
use crate::smt::{parse_all, run_z3, value_text, S};
use std::collections::HashMap;
use std::time::Instant;

pub type Fns<'a> = HashMap<String, &'a FnDef>;
pub type Types<'a> = HashMap<String, &'a TypeDef>;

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
    pub skipped: bool,
}

pub struct Report {
    pub module: String,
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

pub fn base_ty(types: &Types, ty: &Ty) -> Ty {
    let mut t = ty.clone();
    for _ in 0..32 {
        let next = match &t {
            Ty::Named(n) => match types.get(n) {
                Some(td) => td.base.clone(),
                None => return t,
            },
            _ => return t,
        };
        t = next;
    }
    t
}

fn smt_ty(t: &Ty) -> &'static str {
    match t {
        Ty::Bool => "Bool",
        _ => "Int",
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

fn infer(e: &Expr, tenv: &HashMap<String, Ty>, fns: &Fns, types: &Types) -> Result<Ty, String> {
    Ok(match e {
        Expr::Int(_) => Ty::Int,
        Expr::Bool(_) => Ty::Bool,
        Expr::Var(n) => match tenv.get(n) {
            Some(t) => t.clone(),
            None => return Err(format!("unknown name '{}'", n)),
        },
        Expr::Unary(UnOp::Neg, a) => {
            want(&infer(a, tenv, fns, types)?, &Ty::Int, "the operand of '-'")?;
            Ty::Int
        }
        Expr::Unary(UnOp::Not, a) => {
            want(&infer(a, tenv, fns, types)?, &Ty::Bool, "the operand of 'not'")?;
            Ty::Bool
        }
        Expr::Binary(op, a, b) => {
            let ta = infer(a, tenv, fns, types)?;
            let tb = infer(b, tenv, fns, types)?;
            match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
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
                    Ty::Bool
                }
                BinOp::And | BinOp::Or | BinOp::Implies => {
                    want(&ta, &Ty::Bool, "the left side of a logical operator")?;
                    want(&tb, &Ty::Bool, "the right side of a logical operator")?;
                    Ty::Bool
                }
            }
        }
        Expr::Call(name, args, _) => {
            let f = match fns.get(name) {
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
                let ta = infer(a, tenv, fns, types)?;
                let expected = base_ty(types, pt);
                if ta != expected {
                    return Err(format!(
                        "argument '{}' of '{}' must be {}, found {}",
                        pn,
                        name,
                        ty_name(&expected),
                        ty_name(&ta)
                    ));
                }
            }
            base_ty(types, &f.ret)
        }
        Expr::If(c, t, el) => {
            want(&infer(c, tenv, fns, types)?, &Ty::Bool, "an 'if' condition")?;
            let tt = infer(t, tenv, fns, types)?;
            let te = infer(el, tenv, fns, types)?;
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
            let tv = infer(v, tenv, fns, types)?;
            if let Some(a) = ann {
                let ba = base_ty(types, a);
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
            infer(rest, &env2, fns, types)?
        }
    })
}

fn known(types: &Types, t: &Ty) -> Result<Ty, String> {
    match base_ty(types, t) {
        Ty::Named(n) => Err(format!("unknown type '{}'", n)),
        b => Ok(b),
    }
}

fn typecheck_fn(f: &FnDef, fns: &Fns, types: &Types) -> Result<(), String> {
    let mut tenv = HashMap::new();
    for (p, t) in &f.params {
        if p == "result" || p == "self" {
            return Err(format!("'{}' cannot be used as a parameter name", p));
        }
        tenv.insert(p.clone(), known(types, t)?);
    }
    let ret = known(types, &f.ret)?;
    for c in &f.requires {
        want(&infer(&c.expr, &tenv, fns, types)?, &Ty::Bool, "a requires clause")?;
    }
    if let Some(d) = &f.decreases {
        want(&infer(d, &tenv, fns, types)?, &Ty::Int, "a decreases measure")?;
    }
    if let Some(b) = &f.body {
        let tb = infer(b, &tenv, fns, types)?;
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
        want(&infer(&c.expr, &renv, fns, types)?, &Ty::Bool, "an ensures clause")?;
    }
    let empty = HashMap::new();
    for c in &f.examples {
        want(&infer(&c.expr, &empty, fns, types)?, &Ty::Bool, "an example")?;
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
}

struct Work<'a> {
    f: &'a FnDef,
    /// (source name, solver name, base type)
    params: Vec<(String, String, Ty)>,
    decls: Vec<String>,
    assumptions: Vec<String>,
    facts: Vec<String>,
    obls: Vec<Obligation>,
}

struct Sym<'a, 'b> {
    fns: &'b Fns<'a>,
    types: &'b Types<'a>,
    cur: &'a FnDef,
    penv: HashMap<String, String>,
    fresh: usize,
    decls: Vec<String>,
    facts: Vec<String>,
    obls: Vec<Obligation>,
    errors: Vec<Diag>,
    termination_reported: bool,
}

const MAX_CONTRACT_DEPTH: usize = 3;

impl<'a, 'b> Sym<'a, 'b> {
    fn fresh(&mut self, ty: &Ty) -> String {
        self.fresh += 1;
        let n = format!("v{}", self.fresh);
        self.decls.push(format!("(declare-const {} {})", n, smt_ty(ty)));
        n
    }

    /// Refinement predicates of a type applied to a term: (text, solver term).
    fn preds(&mut self, ty: &Ty, term: &str, depth: usize) -> Vec<(String, String)> {
        let types = self.types;
        let mut out = vec![];
        let mut t = ty.clone();
        for _ in 0..32 {
            let name = match &t {
                Ty::Named(n) => n.clone(),
                _ => break,
            };
            let td: &'a TypeDef = match types.get(&name) {
                Some(td) => *td,
                None => break,
            };
            if let Some(p) = &td.pred {
                let mut env = HashMap::new();
                env.insert("self".to_string(), term.to_string());
                let s = self.sym(p, &env, "true", true, depth + 1);
                out.push((format!("{} requires {}", name, fmt_expr(p)), s));
            }
            t = td.base.clone();
        }
        out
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
        });
    }

    /// Translate an expression to a solver term, collecting obligations.
    /// `pc` is the condition under which this expression is reached.
    /// In `spec` mode (inside contracts) no obligations are raised.
    fn sym(
        &mut self,
        e: &Expr,
        env: &HashMap<String, String>,
        pc: &str,
        spec: bool,
        depth: usize,
    ) -> String {
        match e {
            Expr::Int(n) => {
                if *n < 0 {
                    format!("(- {})", n.unsigned_abs())
                } else {
                    n.to_string()
                }
            }
            Expr::Bool(b) => b.to_string(),
            Expr::Var(n) => env.get(n).cloned().unwrap_or_else(|| "0".into()),
            Expr::Unary(UnOp::Neg, a) => format!("(- {})", self.sym(a, env, pc, spec, depth)),
            Expr::Unary(UnOp::Not, a) => format!("(not {})", self.sym(a, env, pc, spec, depth)),
            Expr::Binary(op, a, b) => {
                let ta = self.sym(a, env, pc, spec, depth);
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
                                }
                                let f = if *op == BinOp::Div { "div" } else { "mod" };
                                format!("({} {} {})", f, ta, tb)
                            }
                            BinOp::Eq => format!("(= {} {})", ta, tb),
                            BinOp::Ne => format!("(not (= {} {}))", ta, tb),
                            BinOp::Lt => format!("(< {} {})", ta, tb),
                            BinOp::Le => format!("(<= {} {})", ta, tb),
                            BinOp::Gt => format!("(> {} {})", ta, tb),
                            BinOp::Ge => format!("(>= {} {})", ta, tb),
                            _ => unreachable!(),
                        }
                    }
                }
            }
            Expr::If(c, t, el) => {
                let tc = self.sym(c, env, pc, spec, depth);
                let tt = self.sym(t, env, &and2(pc, &tc), spec, depth);
                let te = self.sym(el, env, &and2(pc, &format!("(not {})", tc)), spec, depth);
                format!("(ite {} {} {})", tc, tt, te)
            }
            Expr::Let(n, ann, v, rest) => {
                let tv = self.sym(v, env, pc, spec, depth);
                if let (Some(ty), false) = (ann, spec) {
                    let line = self.cur.line;
                    for (txt, goal) in self.preds(ty, &tv, depth) {
                        self.oblige("let_refinement", format!("{}: {}", n, txt), line, pc, goal);
                    }
                }
                let mut env2 = env.clone();
                env2.insert(n.clone(), tv);
                self.sym(rest, &env2, pc, spec, depth)
            }
            Expr::Call(name, args, line) => {
                let argt: Vec<String> =
                    args.iter().map(|a| self.sym(a, env, pc, spec, depth)).collect();
                let fns = self.fns;
                let callee: &'a FnDef = match fns.get(name) {
                    Some(f) => *f,
                    None => return "0".into(),
                };
                let ret = base_ty(self.types, &callee.ret);
                let r = self.fresh(&ret);
                if depth > MAX_CONTRACT_DEPTH {
                    // Deep inside nested contracts: treat the call as opaque.
                    return r;
                }
                let mut cenv = HashMap::new();
                for ((p, _), t) in callee.params.iter().zip(&argt) {
                    cenv.insert(p.clone(), t.clone());
                }
                // What the callee demands of its caller.
                let mut pre: Vec<(String, String)> = vec![];
                for ((p, ty), t) in callee.params.iter().zip(&argt) {
                    for (txt, term) in self.preds(ty, t, depth) {
                        pre.push((format!("argument {}: {}", p, txt), term));
                    }
                }
                for c in &callee.requires {
                    let t = self.sym(&c.expr, &cenv, "true", true, depth + 1);
                    pre.push((c.text.clone(), t));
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
                                *line,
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
                            *line,
                            pc,
                            term.clone(),
                        );
                    }
                    if name == &cur.name {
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
                                    *line,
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
                                        *line,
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
                cenv.insert("result".into(), r.clone());
                let mut post: Vec<String> =
                    self.preds(&callee.ret, &r, depth).into_iter().map(|(_, t)| t).collect();
                for c in &callee.ensures {
                    post.push(self.sym(&c.expr, &cenv, "true", true, depth + 1));
                }
                let post = and_all(&post);
                if post != "true" {
                    let mut guard = vec![pc.to_string()];
                    guard.extend(pre.into_iter().map(|(_, t)| t));
                    self.facts.push(format!("(=> {} {})", and_all(&guard), post));
                }
                r
            }
        }
    }
}

fn generate<'a>(f: &'a FnDef, fns: &Fns<'a>, types: &Types<'a>, diags: &mut Vec<Diag>) -> Work<'a> {
    let mut s = Sym {
        fns,
        types,
        cur: f,
        penv: HashMap::new(),
        fresh: 0,
        decls: vec![],
        facts: vec![],
        obls: vec![],
        errors: vec![],
        termination_reported: false,
    };
    let mut params = vec![];
    for (p, ty) in &f.params {
        let b = base_ty(types, ty);
        let name = format!("p_{}", p);
        s.decls.push(format!("(declare-const {} {})", name, smt_ty(&b)));
        s.penv.insert(p.clone(), name.clone());
        params.push((p.clone(), name, b));
    }
    let penv = s.penv.clone();
    let mut assumptions = vec![];
    for (p, ty) in &f.params {
        let term = penv[p].clone();
        for (_, t) in s.preds(ty, &term, 0) {
            assumptions.push(t);
        }
    }
    for c in &f.requires {
        let t = s.sym(&c.expr, &penv, "true", true, 0);
        assumptions.push(t);
    }
    let body = f.body.as_ref().expect("generate is only called for functions with a body");
    let body_t = s.sym(body, &penv, "true", false, 0);
    let ret = base_ty(types, &f.ret);
    s.decls.push(format!("(declare-const res_ {})", smt_ty(&ret)));
    s.facts.push(format!("(= res_ {})", body_t));
    for (txt, goal) in s.preds(&f.ret, "res_", 0) {
        s.oblige("return_refinement", format!("the result: {}", txt), f.line, "true", goal);
    }
    let mut renv = penv.clone();
    renv.insert("result".into(), "res_".into());
    for c in &f.ensures {
        let goal = s.sym(&c.expr, &renv, "true", true, 0);
        s.obls.push(Obligation {
            kind: "ensures",
            text: c.text.clone(),
            line: c.line,
            pc: "true".into(),
            goal,
            downgradable: true,
            marked_checked: c.checked,
        });
    }
    diags.append(&mut s.errors);
    Work { f, params, decls: s.decls, assumptions, facts: s.facts, obls: s.obls }
}

fn script_for(w: &Work) -> String {
    let mut out = String::new();
    out.push_str("(push)\n");
    for d in &w.decls {
        out.push_str(d);
        out.push('\n');
    }
    for a in &w.assumptions {
        out.push_str(&format!("(assert {})\n", a));
    }
    // First question: can the preconditions be met at all?
    out.push_str("(check-sat)\n");
    for a in &w.facts {
        out.push_str(&format!("(assert {})\n", a));
    }
    let names: Vec<&str> = w.params.iter().map(|(_, n, _)| n.as_str()).collect();
    for o in &w.obls {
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

fn kind_label(kind: &str) -> &'static str {
    match kind {
        "ensures" => "postcondition",
        "return_refinement" => "return type refinement",
        "call_requires" => "precondition of a call",
        "division_by_zero" => "division",
        "let_refinement" => "refinement of a local",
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
        "termination" => vec!["choose a decreases measure that shrinks on every recursive call".to_string()],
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
    let mut fns: Fns = HashMap::new();
    let mut types: Types = HashMap::new();
    for td in &m.types {
        if types.insert(td.name.clone(), td).is_some() {
            diags.push(Diag::new(
                "E0201",
                "error",
                "type_error",
                "",
                td.line,
                format!("type '{}' is defined twice", td.name),
            ));
        }
    }
    for f in &m.fns {
        if fns.insert(f.name.clone(), f).is_some() {
            diags.push(Diag::new(
                "E0201",
                "error",
                "type_error",
                &f.name,
                f.line,
                format!("function '{}' is defined twice", f.name),
            ));
        }
    }
    for td in &m.types {
        let res = known(&types, &td.base).and_then(|b| match &td.pred {
            Some(p) => {
                let mut env = HashMap::new();
                env.insert("self".to_string(), b);
                infer(p, &env, &fns, &types)
                    .and_then(|t| want(&t, &Ty::Bool, "a type's where condition"))
            }
            None => Ok(()),
        });
        if let Err(msg) = res {
            diags.push(Diag::new("E0201", "error", "type_error", "", td.line, format!("type '{}': {}", td.name, msg)));
        }
    }
    let types_ok = diags.is_empty();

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
        let ok = match typecheck_fn(f, &fns, &types) {
            Ok(()) => types_ok,
            Err(msg) => {
                diags.push(Diag::new("E0201", "error", "type_error", &f.name, f.line, msg));
                false
            }
        };
        typed_ok.insert(f.name.clone(), ok);
        if ok && f.body.is_some() {
            works.push(generate(f, &fns, &types, &mut diags));
        } else if f.body.is_some() {
            summaries.push(FnSummary { name: f.name.clone(), proven: 0, checked: 0, failed: 0, errors: 0, skipped: true });
        }
    }

    let mut script = format!("(set-option :timeout {})\n", timeout_ms);
    for w in &works {
        script.push_str(&script_for(w));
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
    let mut cursor = 0;
    let take = |cursor: &mut usize| -> Option<S> {
        let it = items.get(*cursor).cloned();
        *cursor += 1;
        it
    };
    let status = |s: &Option<S>| -> String {
        match s {
            Some(S::A(a)) => a.clone(),
            _ => "missing".into(),
        }
    };

    for w in &works {
        let f = w.f;
        let mut sum = FnSummary { name: f.name.clone(), proven: 0, checked: 0, failed: 0, errors: 0, skipped: false };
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
        for o in &w.obls {
            let st = status(&take(&mut cursor));
            let values = if w.params.is_empty() { None } else { take(&mut cursor) };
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
                continue;
            }
            if st == "unsat" {
                sum.proven += 1;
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
                                            let text = value_text(&kv[1]);
                                            let val = match ty {
                                                Ty::Bool => Some(Val::Bool(text == "true")),
                                                _ => text.parse::<i128>().ok().map(Val::Int),
                                            };
                                            if let Some(v) = val {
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
            let mut run_note = String::new();
            if st == "sat" && args.len() == w.params.len() && o.kind != "termination" {
                let mut it = Interp::new(&fns, &types, 200_000);
                match it.call(&f.name, args, &f.name) {
                    Err(RunErr::Violation { kind, func, msg }) if kind == o.kind && func == f.name => {
                        confirmed = Some(true);
                        run_note = msg;
                    }
                    Err(RunErr::Other(msg)) => {
                        run_note = format!("could not replay the counterexample: {}", msg);
                    }
                    _ => confirmed = Some(false),
                }
            }

            if confirmed == Some(true) {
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
            } else if m.level == Level::Checked && o.downgradable {
                sum.checked += 1;
                needs_abort = true;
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
            } else {
                let why = if st == "sat" {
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
                if refuted {
                    d.message.push_str("; this may be a consequence of the confirmed error above");
                }
                d.suggestions = suggestions_for(o.kind, f, m.level);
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
            let mut it = Interp::new(&fns, &types, 200_000);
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

    for sum in summaries.iter_mut() {
        sum.errors =
            diags.iter().filter(|d| d.severity == "error" && d.function == sum.name).count();
    }

    Report {
        module: m.name.clone(),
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
