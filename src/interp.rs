//! Interpreter for the explore stage. It runs examples and replays solver
//! counterexamples, checking every contract at runtime as it goes.

use crate::ast::*;
use crate::ctx::Ctx;
use std::collections::HashMap;

#[derive(Debug, Clone)]
pub enum Val {
    Int(i128),
    Bool(bool),
    /// Record type name and its fields in declaration order.
    Record(String, Vec<(String, Val)>),
    /// Variant name and its fields in declaration order.
    Variant(String, Vec<(String, Val)>),
    /// What a statement produces.
    Unit,
    Float(f64),
    Array(Vec<Val>),
}

/// `==` as the language defines it. Two floats are equal when they are the
/// same value: 0.0 and -0.0 differ, and NaN equals NaN. This is the equality
/// the prover reasons with; the IEEE comparison is the built-in `ieee_eq`.
impl PartialEq for Val {
    fn eq(&self, other: &Val) -> bool {
        match (self, other) {
            (Val::Int(a), Val::Int(b)) => a == b,
            (Val::Bool(a), Val::Bool(b)) => a == b,
            (Val::Unit, Val::Unit) => true,
            (Val::Float(a), Val::Float(b)) => {
                a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan())
            }
            (Val::Array(a), Val::Array(b)) => a == b,
            (Val::Record(n, a), Val::Record(m, b)) | (Val::Variant(n, a), Val::Variant(m, b)) => {
                n == m && a == b
            }
            _ => false,
        }
    }
}

pub fn val_text(v: &Val) -> String {
    let fields = |fs: &Vec<(String, Val)>| -> String {
        let parts: Vec<String> = fs.iter().map(|(f, v)| format!("{}: {}", f, val_text(v))).collect();
        parts.join(", ")
    };
    match v {
        Val::Int(n) => n.to_string(),
        Val::Bool(b) => b.to_string(),
        Val::Unit => "()".into(),
        Val::Float(x) => format!("{:?}", x),
        Val::Array(items) => {
            let parts: Vec<String> = items.iter().map(val_text).collect();
            format!("[{}]", parts.join(", "))
        }
        Val::Record(n, fs) => format!("{} {{ {} }}", bare_name(n), fields(fs)),
        Val::Variant(n, fs) => {
            if fs.is_empty() {
                bare_name(n).to_string()
            } else {
                format!("{} {{ {} }}", bare_name(n), fields(fs))
            }
        }
    }
}

#[derive(Debug, Clone)]
pub enum RunErr {
    /// A contract was broken. `kind` matches the checker's obligation kinds and
    /// `func` is the function held responsible.
    Violation { kind: &'static str, func: String, msg: String },
    /// Evaluation could not finish: step limit, overflow, extern call.
    Other(String),
}

pub struct Interp<'a, 'b> {
    pub ctx: &'b Ctx<'a>,
    pub fuel: u64,
    depth: usize,
    /// Declared types of refined `var`s, keyed by (function, name).
    var_decl: HashMap<(String, String), Ty>,
}

type Env = HashMap<String, Val>;

impl<'a, 'b> Interp<'a, 'b> {
    pub fn new(ctx: &'b Ctx<'a>, fuel: u64) -> Self {
        Interp { ctx, fuel, depth: 0, var_decl: HashMap::new() }
    }

    fn holds(&mut self, pred: &Expr, v: &Val, cur: &str) -> Result<bool, RunErr> {
        self.holds_in(pred, v, cur, &Env::new())
    }

    /// `holds`, with extra names in scope: a sized record's own sizes.
    fn holds_in(&mut self, pred: &Expr, v: &Val, cur: &str, extra: &Env) -> Result<bool, RunErr> {
        let mut env = extra.clone();
        env.insert("self".into(), v.clone());
        Ok(self.eval(pred, &env, cur)? == Val::Bool(true))
    }

    /// Returns the text of the first refinement the value breaks, if any.
    /// Looks inside records and variants.
    /// Size expressions in the type are read in `senv`.
    fn broken(
        &mut self,
        ty: &Ty,
        v: &Val,
        cur: &str,
        senv: &Env,
    ) -> Result<Option<String>, RunErr> {
        let ctx = self.ctx;
        let mut t = ty.clone();
        let none = Env::new();
        for _ in 0..32 {
            match &t {
                Ty::App(n, args) => {
                    if let Some(x) = ctx.expand(n, args) {
                        t = x;
                        continue;
                    }
                    // A sized record: check it under its own sizes.
                    if let Some((td, fs, _)) = ctx.record_app(&t) {
                        let mut renv = Env::new();
                        for (p, a) in td.params.iter().zip(args) {
                            let val = self.eval(a, senv, cur)?;
                            renv.insert(p.clone(), val);
                        }
                        if let Val::Record(_, vals) = v {
                            for ((f, fty), (_, fv)) in fs.iter().zip(vals.iter()) {
                                if let Some(txt) = self.broken(fty, fv, cur, &renv)? {
                                    return Ok(Some(format!("field {}: {}", f, txt)));
                                }
                            }
                        }
                        if let Some(p) = &td.pred {
                            if !self.holds_in(p, v, cur, &renv)? {
                                return Ok(Some(format!("{} requires {}", n, fmt_expr(p))));
                            }
                        }
                    }
                    break;
                }
                Ty::Array(elem, size) => {
                    let items = match v {
                        Val::Array(items) => items,
                        _ => break,
                    };
                    if let Some(sz) = size {
                        let want = self.eval(sz, senv, cur)?;
                        if want != Val::Int(items.len() as i128) {
                            return Ok(Some(format!(
                                "its length is {} but must be {} (which is {})",
                                items.len(),
                                fmt_expr(sz),
                                val_text(&want)
                            )));
                        }
                    }
                    for (i, it) in items.iter().enumerate() {
                        if let Some(txt) = self.broken(elem, it, cur, senv)? {
                            return Ok(Some(format!("element {}: {}", i, txt)));
                        }
                    }
                    break;
                }
                _ => {}
            }
            let name = match &t {
                Ty::Named(n) => n.clone(),
                _ => break,
            };
            let td: &'a TypeDef = match ctx.types.get(&name) {
                Some(td) => td,
                None => break,
            };
            match &td.kind {
                TypeKind::Alias(b) => {
                    if let Some(p) = &td.pred {
                        if !self.holds(p, v, cur)? {
                            return Ok(Some(format!("{} requires {}", name, fmt_expr(p))));
                        }
                    }
                    t = b.clone();
                }
                TypeKind::Record(fs) => {
                    if let Val::Record(_, vals) = v {
                        for ((f, fty), (_, fv)) in fs.iter().zip(vals.iter()) {
                            if let Some(txt) = self.broken(fty, fv, cur, &none)? {
                                return Ok(Some(format!("field {}: {}", f, txt)));
                            }
                        }
                    }
                    if let Some(p) = &td.pred {
                        if !self.holds(p, v, cur)? {
                            return Ok(Some(format!("{} requires {}", name, fmt_expr(p))));
                        }
                    }
                    break;
                }
                TypeKind::Sum(vs) => {
                    if let Val::Variant(vn, vals) = v {
                        if let Some(var) = vs.iter().find(|x| &x.name == vn) {
                            for ((f, fty), (_, fv)) in var.fields.iter().zip(vals.iter()) {
                                if let Some(txt) = self.broken(fty, fv, cur, &none)? {
                                    return Ok(Some(format!("{}.{}: {}", vn, f, txt)));
                                }
                            }
                        }
                    }
                    break;
                }
            }
        }
        Ok(None)
    }

    /// Read size parameters off an argument's lengths. Outer lengths are bound
    /// first across all arguments (`top_only`), as in the checker.
    fn bind_sizes(&self, ty: &Ty, v: &Val, names: &[String], env: &mut Env, top_only: bool) {
        let ctx = self.ctx;
        let mut t = ty.clone();
        let mut cur = v.clone();
        for _ in 0..32 {
            if let Some((td, fs, map)) = ctx.record_app(&t) {
                let vals = match &cur {
                    Val::Record(_, vals) => vals.clone(),
                    _ => return,
                };
                if let Some(p) = &td.pred {
                    let p2 = subst_expr(p, &map);
                    for c in conjuncts(&p2) {
                        if let Some((f, name)) = field_equation(c) {
                            if names.iter().any(|n| n == name) && !env.contains_key(name) {
                                if let Some((_, fv)) = vals.iter().find(|(n, _)| n == f) {
                                    env.insert(name.to_string(), fv.clone());
                                }
                            }
                        }
                    }
                }
                for ((_, fty), (_, fv)) in fs.iter().zip(vals.iter()) {
                    self.bind_sizes(&subst_ty(fty, &map), fv, names, env, top_only);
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
                    let items = match &cur {
                        Val::Array(items) => items.clone(),
                        _ => return,
                    };
                    if let Some(sz) = size {
                        if let Expr::Var(n) = &**sz {
                            if names.contains(n) && !env.contains_key(n) {
                                env.insert(n.clone(), Val::Int(items.len() as i128));
                            }
                        }
                    }
                    if top_only {
                        return;
                    }
                    match items.into_iter().next() {
                        Some(first) => cur = first,
                        None => return,
                    }
                    (**e).clone()
                }
                _ => return,
            };
            t = next;
        }
    }

    pub fn call(&mut self, name: &str, args: Vec<Val>, caller: &str) -> Result<Val, RunErr> {
        let ctx = self.ctx;
        let f: &'a FnDef = match ctx.fns.get(name) {
            Some(f) => f,
            None => return Err(RunErr::Other(format!("unknown function '{}'", name))),
        };
        if self.fuel == 0 {
            return Err(RunErr::Other("step limit reached".into()));
        }
        self.fuel -= 1;
        if self.depth > 1000 {
            return Err(RunErr::Other("recursion too deep".into()));
        }
        if args.len() != f.params.len() {
            return Err(RunErr::Other(format!("wrong number of arguments for '{}'", name)));
        }
        let mut env = Env::new();
        for ((p, _), v) in f.params.iter().zip(args.iter()) {
            env.insert(p.clone(), v.clone());
        }
        // Size parameters take their values from the lengths of the arguments.
        for top_only in [true, false] {
            for ((_, ty), v) in f.params.iter().zip(args.iter()) {
                self.bind_sizes(ty, v, &f.size_params, &mut env, top_only);
            }
        }
        for n in &f.size_params {
            env.entry(n.clone()).or_insert(Val::Int(0));
        }
        for ((p, ty), v) in f.params.iter().zip(args.iter()) {
            if let Some(txt) = self.broken(ty, v, name, &env)? {
                return Err(RunErr::Violation {
                    kind: "call_requires",
                    func: caller.to_string(),
                    msg: format!("argument {} = {} of {}: {}", p, val_text(v), name, txt),
                });
            }
        }
        // The preconditions are one set, not a sequence: a clause may rely
        // on another to have a value, whichever is written first. So a
        // clause that is false is the caller's fault even if an earlier one
        // could not be evaluated on these arguments.
        let mut undefined = None;
        for c in &f.requires {
            match self.clause(&c.expr, &env, name, "requires", &c.text) {
                Ok(true) => {}
                Ok(false) => {
                    return Err(RunErr::Violation {
                        kind: "call_requires",
                        func: caller.to_string(),
                        msg: format!("{} requires {}", name, c.text),
                    });
                }
                Err(e) => {
                    if undefined.is_none() {
                        undefined = Some(e);
                    }
                }
            }
        }
        if let Some(e) = undefined {
            return Err(e);
        }
        let body = match &f.body {
            Some(b) => b,
            None => {
                return Err(RunErr::Other(format!("extern function '{}' cannot be run", name)))
            }
        };
        self.depth += 1;
        let r = self.eval(body, &env, name);
        self.depth -= 1;
        let r = r?;
        if let Some(txt) = self.broken(&f.ret, &r, name, &env)? {
            return Err(RunErr::Violation {
                kind: "return_refinement",
                func: name.to_string(),
                msg: format!("{} returned {}: {}", name, val_text(&r), txt),
            });
        }
        env.insert("result".into(), r.clone());
        for c in &f.ensures {
            if !self.clause(&c.expr, &env, name, "ensures", &c.text)? {
                return Err(RunErr::Violation {
                    kind: "ensures",
                    func: name.to_string(),
                    msg: format!("{} returned {} but ensures {}", name, val_text(&r), c.text),
                });
            }
        }
        Ok(r)
    }

    /// Evaluates a contract clause. A clause that cannot be evaluated, because
    /// it reads outside an array, divides by zero or calls a spec function
    /// outside its precondition, is reported as the fault of the function
    /// that owns the clause, not as a failure of whatever was being checked.
    fn clause(
        &mut self,
        e: &Expr,
        env: &Env,
        cur: &str,
        what: &str,
        text: &str,
    ) -> Result<bool, RunErr> {
        match self.eval(e, env, cur) {
            Ok(v) => Ok(v == Val::Bool(true)),
            Err(RunErr::Violation { kind, msg, .. }) if kind != "contract_undefined" => {
                Err(RunErr::Violation {
                    kind: "contract_undefined",
                    func: cur.to_string(),
                    msg: format!("the {} clause '{}' has no value: {}", what, text, msg),
                })
            }
            Err(e) => Err(e),
        }
    }

    fn int(&mut self, e: &Expr, env: &Env, cur: &str) -> Result<i128, RunErr> {
        match self.eval(e, env, cur)? {
            Val::Int(n) => Ok(n),
            _ => Err(RunErr::Other("expected an Int".into())),
        }
    }

    fn boolean(&mut self, e: &Expr, env: &Env, cur: &str) -> Result<bool, RunErr> {
        match self.eval(e, env, cur)? {
            Val::Bool(b) => Ok(b),
            _ => Err(RunErr::Other("expected a Bool".into())),
        }
    }

    /// Check a freshly built record or variant against its field refinements
    /// and, for a record, its `where` condition.
    fn check_built(
        &mut self,
        owner: &'a TypeDef,
        name: &str,
        decl: &'a [(String, Ty)],
        val: &Val,
        only: Option<&[(String, Expr)]>,
        cur: &str,
    ) -> Result<(), RunErr> {
        // A sized record is checked where it meets a declared type instead.
        if !owner.params.is_empty() {
            return Ok(());
        }
        let vals = match val {
            Val::Record(_, v) | Val::Variant(_, v) => v.clone(),
            _ => vec![],
        };
        for ((f, fty), (_, fv)) in decl.iter().zip(vals.iter()) {
            if let Some(only) = only {
                if !only.iter().any(|(n, _)| n == f) {
                    continue;
                }
            }
            if let Some(txt) = self.broken(fty, fv, cur, &Env::new())? {
                return Err(RunErr::Violation {
                    kind: "field_refinement",
                    func: cur.to_string(),
                    msg: format!("{}.{} = {}: {}", name, f, val_text(fv), txt),
                });
            }
        }
        if let (TypeKind::Record(_), Some(p)) = (&owner.kind, &owner.pred) {
            if !self.holds(p, val, cur)? {
                return Err(RunErr::Violation {
                    kind: "field_refinement",
                    func: cur.to_string(),
                    msg: format!("{}: {} requires {}", val_text(val), owner.name, fmt_expr(p)),
                });
            }
        }
        Ok(())
    }

    pub fn eval(&mut self, e: &Expr, env: &Env, cur: &str) -> Result<Val, RunErr> {
        Ok(self.exec(e, env.clone(), cur)?.0)
    }

    fn refined(
        &mut self,
        ty: &Ty,
        n: &str,
        val: &Val,
        cur: &str,
        env: &Env,
    ) -> Result<(), RunErr> {
        if let Some(txt) = self.broken(ty, val, cur, env)? {
            return Err(RunErr::Violation {
                kind: "let_refinement",
                func: cur.to_string(),
                msg: format!("{} = {}: {}", n, val_text(val), txt),
            });
        }
        Ok(())
    }

    /// Run an expression and return its value with the environment afterwards,
    /// so assignments are seen by whatever follows.
    fn exec(&mut self, e: &Expr, mut env: Env, cur: &str) -> Result<(Val, Env), RunErr> {
        match e {
            Expr::Unit => Ok((Val::Unit, env)),
            Expr::Let(n, ann, v, rest) | Expr::VarDecl(n, ann, v, rest) => {
                let val = self.eval(v, &env, cur)?;
                if let Some(ty) = ann {
                    self.refined(ty, n, &val, cur, &env)?;
                }
                if matches!(e, Expr::VarDecl(..)) {
                    let key = (cur.to_string(), n.clone());
                    match ann {
                        Some(a) => {
                            self.var_decl.insert(key, a.clone());
                        }
                        None => {
                            self.var_decl.remove(&key);
                        }
                    }
                }
                env.insert(n.clone(), val);
                self.exec(rest, env, cur)
            }
            Expr::Assign(n, v, rest, _) => {
                let val = self.eval(v, &env, cur)?;
                if let Some(ty) = self.var_decl.get(&(cur.to_string(), n.clone())).cloned() {
                    self.refined(&ty, n, &val, cur, &env)?;
                }
                env.insert(n.clone(), val);
                self.exec(rest, env, cur)
            }
            Expr::AssignIndex(n, idxs, v, rest, _) => {
                let val = self.eval(v, &env, cur)?;
                let mut path = vec![];
                for i in idxs {
                    path.push(self.int(i, &env, cur)?);
                }
                let old = match env.get(n) {
                    Some(x) => x.clone(),
                    None => return Err(RunErr::Other(format!("unknown name '{}'", n))),
                };
                let new = Self::updated(old, &path, val, cur)?;
                if let Some(ty) = self.var_decl.get(&(cur.to_string(), n.clone())).cloned() {
                    self.refined(&ty, n, &new, cur, &env)?;
                }
                env.insert(n.clone(), new);
                self.exec(rest, env, cur)
            }
            Expr::Seq(first, rest) => {
                let keys: Vec<String> = env.keys().cloned().collect();
                let (_, mut env1) = self.exec(first, env, cur)?;
                env1.retain(|k, _| keys.contains(k));
                self.exec(rest, env1, cur)
            }
            Expr::If(c, t, el) => {
                if self.boolean(c, &env, cur)? {
                    self.exec(t, env, cur)
                } else {
                    self.exec(el, env, cur)
                }
            }
            Expr::While(w) => {
                loop {
                    for inv in &w.invariants {
                        if !self.clause(&inv.expr, &env, cur, "invariant", &inv.text)? {
                            return Err(RunErr::Violation {
                                kind: "loop_invariant",
                                func: cur.to_string(),
                                msg: format!("the loop invariant {} became false", inv.text),
                            });
                        }
                    }
                    if !self.boolean(&w.cond, &env, cur)? {
                        break;
                    }
                    if self.fuel == 0 {
                        return Err(RunErr::Other("step limit reached".into()));
                    }
                    self.fuel -= 1;
                    let keys: Vec<String> = env.keys().cloned().collect();
                    let (_, mut env2) = self.exec(&w.body, env, cur)?;
                    env2.retain(|k, _| keys.contains(k));
                    env = env2;
                }
                Ok((Val::Unit, env))
            }
            _ => Ok((self.value(e, &env, cur)?, env)),
        }
    }

    fn out_of_range(i: i128, len: usize, cur: &str) -> RunErr {
        RunErr::Violation {
            kind: "index_in_range",
            func: cur.to_string(),
            msg: format!("index {} is outside an array of length {}", i, len),
        }
    }

    /// A copy of `v` with the element at a path of indices replaced.
    fn updated(v: Val, path: &[i128], new: Val, cur: &str) -> Result<Val, RunErr> {
        if path.is_empty() {
            return Ok(new);
        }
        let mut items = match v {
            Val::Array(items) => items,
            _ => return Err(RunErr::Other("only an array can be indexed".into())),
        };
        let i = path[0];
        if i < 0 || i as usize >= items.len() {
            return Err(Self::out_of_range(i, items.len(), cur));
        }
        let slot = std::mem::replace(&mut items[i as usize], Val::Unit);
        items[i as usize] = Self::updated(slot, &path[1..], new, cur)?;
        Ok(Val::Array(items))
    }

    /// The cases that cannot change any variable.
    fn value(&mut self, e: &Expr, env: &Env, cur: &str) -> Result<Val, RunErr> {
        let overflow = || RunErr::Other("integer too large for the interpreter".to_string());
        let ctx = self.ctx;
        Ok(match e {
            Expr::Int(n) => Val::Int(*n),
            Expr::Quant(forall, v, lo, hi, body) => {
                let lo = self.int(lo, env, cur)?;
                let hi = self.int(hi, env, cur)?;
                if hi - lo > 100_000 {
                    return Err(RunErr::Other("range too large for the interpreter".into()));
                }
                let mut env2 = env.clone();
                let mut answer = *forall;
                let mut i = lo;
                while i < hi {
                    env2.insert(v.clone(), Val::Int(i));
                    let holds = self.boolean(body, &env2, cur)?;
                    if holds != *forall {
                        answer = !*forall;
                        break;
                    }
                    i += 1;
                }
                Val::Bool(answer)
            }
            Expr::Float(x) => Val::Float(*x),
            Expr::Bool(b) => Val::Bool(*b),
            Expr::ArrayLit(items, _) => {
                let mut vals = Vec::with_capacity(items.len());
                for it in items {
                    vals.push(self.eval(it, env, cur)?);
                }
                Val::Array(vals)
            }
            Expr::Index(a, i, _) => {
                let items = match self.eval(a, env, cur)? {
                    Val::Array(items) => items,
                    _ => return Err(RunErr::Other("only an array can be indexed".into())),
                };
                let i = self.int(i, env, cur)?;
                if i < 0 || i as usize >= items.len() {
                    return Err(Self::out_of_range(i, items.len(), cur));
                }
                items[i as usize].clone()
            }
            Expr::Call(name, args, _) if name == "float" && args.len() == 1 => {
                Val::Float(self.int(&args[0], env, cur)? as f64)
            }
            Expr::Call(name, args, _) if name == "ieee_eq" && args.len() == 2 => {
                match (self.eval(&args[0], env, cur)?, self.eval(&args[1], env, cur)?) {
                    (Val::Float(x), Val::Float(y)) => Val::Bool(x == y),
                    _ => return Err(RunErr::Other("'ieee_eq' needs two F64 values".into())),
                }
            }
            Expr::Call(name, args, _) if name == "len" && args.len() == 1 => {
                match self.eval(&args[0], env, cur)? {
                    Val::Array(items) => Val::Int(items.len() as i128),
                    _ => return Err(RunErr::Other("'len' needs an array".into())),
                }
            }
            Expr::Call(name, args, _) if name == "fill" && args.len() == 2 => {
                let n = self.int(&args[0], env, cur)?;
                let v = self.eval(&args[1], env, cur)?;
                if n < 0 {
                    return Err(RunErr::Violation {
                        kind: "call_requires",
                        func: cur.to_string(),
                        msg: format!("fill was given the negative count {}", n),
                    });
                }
                if n > 10_000_000 {
                    return Err(RunErr::Other("array too large for the interpreter".into()));
                }
                Val::Array(vec![v; n as usize])
            }
            Expr::Var(n) => match env.get(n) {
                Some(v) => v.clone(),
                None => {
                    if ctx.variants.contains_key(n) {
                        Val::Variant(n.clone(), vec![])
                    } else {
                        return Err(RunErr::Other(format!("unknown name '{}'", n)));
                    }
                }
            },
            Expr::Unary(UnOp::Neg, a) if ctx.op_fn(e).is_some() => {
                let fname = ctx.op_fn(e).unwrap_or_default();
                let v = self.eval(a, env, cur)?;
                self.call(&fname, vec![v], cur)?
            }
            Expr::Binary(_, a, b) if ctx.op_fn(e).is_some() => {
                // An operator defined by an impl is a call to its function.
                let fname = ctx.op_fn(e).unwrap_or_default();
                let x = self.eval(a, env, cur)?;
                let y = self.eval(b, env, cur)?;
                self.call(&fname, vec![x, y], cur)?
            }
            Expr::Unary(UnOp::Neg, a) => match self.eval(a, env, cur)? {
                Val::Float(x) => Val::Float(-x),
                Val::Int(n) => Val::Int(n.checked_neg().ok_or_else(overflow)?),
                _ => return Err(RunErr::Other("expected a number".into())),
            },
            Expr::Unary(UnOp::Not, a) => Val::Bool(!self.boolean(a, env, cur)?),
            Expr::Binary(op, a, b) => match op {
                BinOp::And => Val::Bool(self.boolean(a, env, cur)? && self.boolean(b, env, cur)?),
                BinOp::Or => Val::Bool(self.boolean(a, env, cur)? || self.boolean(b, env, cur)?),
                BinOp::Implies => {
                    Val::Bool(!self.boolean(a, env, cur)? || self.boolean(b, env, cur)?)
                }
                BinOp::Eq => Val::Bool(self.eval(a, env, cur)? == self.eval(b, env, cur)?),
                BinOp::Ne => Val::Bool(self.eval(a, env, cur)? != self.eval(b, env, cur)?),
                _ => {
                    let left = self.eval(a, env, cur)?;
                    if let Val::Float(x) = left {
                        let y = match self.eval(b, env, cur)? {
                            Val::Float(y) => y,
                            _ => return Err(RunErr::Other("expected an F64".into())),
                        };
                        return Ok(match op {
                            BinOp::Add => Val::Float(x + y),
                            BinOp::Sub => Val::Float(x - y),
                            BinOp::Mul => Val::Float(x * y),
                            BinOp::Div => Val::Float(x / y),
                            BinOp::Lt => Val::Bool(x < y),
                            BinOp::Le => Val::Bool(x <= y),
                            BinOp::Gt => Val::Bool(x > y),
                            BinOp::Ge => Val::Bool(x >= y),
                            _ => return Err(RunErr::Other("'%' needs whole numbers".into())),
                        });
                    }
                    let x = match left {
                        Val::Int(n) => n,
                        _ => return Err(RunErr::Other("expected an Int".into())),
                    };
                    let y = self.int(b, env, cur)?;
                    match op {
                        BinOp::Add => Val::Int(x.checked_add(y).ok_or_else(overflow)?),
                        BinOp::Sub => Val::Int(x.checked_sub(y).ok_or_else(overflow)?),
                        BinOp::Mul => Val::Int(x.checked_mul(y).ok_or_else(overflow)?),
                        BinOp::Div | BinOp::Mod => {
                            if y == 0 {
                                return Err(RunErr::Violation {
                                    kind: "division_by_zero",
                                    func: cur.to_string(),
                                    msg: format!("division by zero in {}", fmt_expr(e)),
                                });
                            }
                            // Euclidean division, to match the solver's `div` and `mod`.
                            if *op == BinOp::Div {
                                Val::Int(x.checked_div_euclid(y).ok_or_else(overflow)?)
                            } else {
                                Val::Int(x.checked_rem_euclid(y).ok_or_else(overflow)?)
                            }
                        }
                        BinOp::Lt => Val::Bool(x < y),
                        BinOp::Le => Val::Bool(x <= y),
                        BinOp::Gt => Val::Bool(x > y),
                        BinOp::Ge => Val::Bool(x >= y),
                        _ => unreachable!(),
                    }
                }
            },
            Expr::Call(name, args, _) => {
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(self.eval(a, env, cur)?);
                }
                self.call(name, vals, cur)?
            }
            // Handled by `exec`.
            Expr::If(..)
            | Expr::Let(..)
            | Expr::VarDecl(..)
            | Expr::Assign(..)
            | Expr::AssignIndex(..)
            | Expr::Seq(..)
            | Expr::While(_)
            | Expr::Unit => self.exec(e, env.clone(), cur)?.0,
            Expr::Record(name, inits, _) => {
                let (owner, decl, is_record) = match ctx.literal_fields(name) {
                    Some(x) => x,
                    None => return Err(RunErr::Other(format!("unknown type or variant '{}'", name))),
                };
                let mut vals = vec![];
                for (f, _) in decl.iter() {
                    let init = match inits.iter().find(|(n, _)| n == f) {
                        Some((_, e)) => e,
                        None => return Err(RunErr::Other(format!("missing field '{}'", f))),
                    };
                    vals.push((f.clone(), self.eval(init, env, cur)?));
                }
                let val = if is_record {
                    Val::Record(name.clone(), vals)
                } else {
                    Val::Variant(name.clone(), vals)
                };
                self.check_built(owner, name, decl, &val, None, cur)?;
                val
            }
            Expr::Field(a, f) => match self.eval(a, env, cur)? {
                Val::Record(_, vals) => match vals.into_iter().find(|(n, _)| n == f) {
                    Some((_, v)) => v,
                    None => return Err(RunErr::Other(format!("no field '{}'", f))),
                },
                _ => return Err(RunErr::Other(format!("'.{}' needs a record", f))),
            },
            Expr::With(a, ups, _) => {
                let (name, mut vals) = match self.eval(a, env, cur)? {
                    Val::Record(n, v) => (n, v),
                    _ => return Err(RunErr::Other("'with' needs a record".into())),
                };
                for (f, e) in ups {
                    let nv = self.eval(e, env, cur)?;
                    match vals.iter_mut().find(|(n, _)| n == f) {
                        Some(slot) => slot.1 = nv,
                        None => return Err(RunErr::Other(format!("no field '{}'", f))),
                    }
                }
                let val = Val::Record(name.clone(), vals);
                if let Some((owner, decl, _)) = ctx.literal_fields(&name) {
                    self.check_built(owner, &name, decl, &val, Some(ups), cur)?;
                }
                val
            }
            Expr::Match(subject, arms) => {
                let (vn, vals) = match self.eval(subject, env, cur)? {
                    Val::Variant(n, v) => (n, v),
                    _ => return Err(RunErr::Other("'match' needs a value of a sum type".into())),
                };
                for arm in arms {
                    match &arm.pat {
                        Pattern::Wildcard => return self.eval(&arm.body, env, cur),
                        Pattern::Variant(pn, binds) if pn == &vn => {
                            let mut env2 = env.clone();
                            for (f, b) in binds {
                                if let Some((_, v)) = vals.iter().find(|(n, _)| n == f) {
                                    env2.insert(b.clone(), v.clone());
                                }
                            }
                            return self.eval(&arm.body, &env2, cur);
                        }
                        _ => {}
                    }
                }
                return Err(RunErr::Other(format!("no match arm for {}", vn)));
            }
        })
    }
}
