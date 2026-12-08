//! Interpreter for the explore stage. It runs examples and replays solver
//! counterexamples, checking every contract at runtime as it goes.

use crate::ast::*;
use crate::ctx::Ctx;
use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq)]
pub enum Val {
    Int(i128),
    Bool(bool),
    /// Record type name and its fields in declaration order.
    Record(String, Vec<(String, Val)>),
    /// Variant name and its fields in declaration order.
    Variant(String, Vec<(String, Val)>),
    /// What a statement produces.
    Unit,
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
        Val::Record(n, fs) => format!("{} {{ {} }}", n, fields(fs)),
        Val::Variant(n, fs) => {
            if fs.is_empty() {
                n.clone()
            } else {
                format!("{} {{ {} }}", n, fields(fs))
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
        let mut env = Env::new();
        env.insert("self".into(), v.clone());
        Ok(self.eval(pred, &env, cur)? == Val::Bool(true))
    }

    /// Returns the text of the first refinement the value breaks, if any.
    /// Looks inside records and variants.
    fn broken(&mut self, ty: &Ty, v: &Val, cur: &str) -> Result<Option<String>, RunErr> {
        let ctx = self.ctx;
        let mut t = ty.clone();
        for _ in 0..32 {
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
                            if let Some(txt) = self.broken(fty, fv, cur)? {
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
                                if let Some(txt) = self.broken(fty, fv, cur)? {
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
        if self.depth > 2000 {
            return Err(RunErr::Other("recursion too deep".into()));
        }
        if args.len() != f.params.len() {
            return Err(RunErr::Other(format!("wrong number of arguments for '{}'", name)));
        }
        let mut env = Env::new();
        for ((p, ty), v) in f.params.iter().zip(args.iter()) {
            if let Some(txt) = self.broken(ty, v, name)? {
                return Err(RunErr::Violation {
                    kind: "call_requires",
                    func: caller.to_string(),
                    msg: format!("argument {} = {} of {}: {}", p, val_text(v), name, txt),
                });
            }
            env.insert(p.clone(), v.clone());
        }
        for c in &f.requires {
            if self.eval(&c.expr, &env, name)? != Val::Bool(true) {
                return Err(RunErr::Violation {
                    kind: "call_requires",
                    func: caller.to_string(),
                    msg: format!("{} requires {}", name, c.text),
                });
            }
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
        if let Some(txt) = self.broken(&f.ret, &r, name)? {
            return Err(RunErr::Violation {
                kind: "return_refinement",
                func: name.to_string(),
                msg: format!("{} returned {}: {}", name, val_text(&r), txt),
            });
        }
        env.insert("result".into(), r.clone());
        for c in &f.ensures {
            if self.eval(&c.expr, &env, name)? != Val::Bool(true) {
                return Err(RunErr::Violation {
                    kind: "ensures",
                    func: name.to_string(),
                    msg: format!("{} returned {} but ensures {}", name, val_text(&r), c.text),
                });
            }
        }
        Ok(r)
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
            if let Some(txt) = self.broken(fty, fv, cur)? {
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

    fn refined(&mut self, ty: &Ty, n: &str, val: &Val, cur: &str) -> Result<(), RunErr> {
        if let Some(txt) = self.broken(ty, val, cur)? {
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
                    self.refined(ty, n, &val, cur)?;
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
                    self.refined(&ty, n, &val, cur)?;
                }
                env.insert(n.clone(), val);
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
                        if self.eval(&inv.expr, &env, cur)? != Val::Bool(true) {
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

    /// The cases that cannot change any variable.
    fn value(&mut self, e: &Expr, env: &Env, cur: &str) -> Result<Val, RunErr> {
        let overflow = || RunErr::Other("integer too large for the interpreter".to_string());
        let ctx = self.ctx;
        Ok(match e {
            Expr::Int(n) => Val::Int(*n),
            Expr::Bool(b) => Val::Bool(*b),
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
            Expr::Unary(UnOp::Neg, a) => {
                Val::Int(self.int(a, env, cur)?.checked_neg().ok_or_else(overflow)?)
            }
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
                    let x = self.int(a, env, cur)?;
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
