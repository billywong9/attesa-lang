//! Interpreter for the explore stage. It runs examples and replays solver
//! counterexamples, checking every contract at runtime as it goes.

use crate::ast::*;
use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq)]
pub enum Val {
    Int(i128),
    Bool(bool),
}

pub fn val_text(v: &Val) -> String {
    match v {
        Val::Int(n) => n.to_string(),
        Val::Bool(b) => b.to_string(),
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

pub struct Interp<'a> {
    pub fns: &'a HashMap<String, &'a FnDef>,
    pub types: &'a HashMap<String, &'a TypeDef>,
    pub fuel: u64,
    depth: usize,
}

type Env = HashMap<String, Val>;

impl<'a> Interp<'a> {
    pub fn new(
        fns: &'a HashMap<String, &'a FnDef>,
        types: &'a HashMap<String, &'a TypeDef>,
        fuel: u64,
    ) -> Self {
        Interp { fns, types, fuel, depth: 0 }
    }

    /// Returns the text of the first refinement the value breaks, if any.
    fn broken_refinement(&mut self, ty: &Ty, v: &Val, cur: &str) -> Result<Option<String>, RunErr> {
        let types = self.types;
        let mut t = ty.clone();
        for _ in 0..32 {
            let name = match &t {
                Ty::Named(n) => n.clone(),
                _ => break,
            };
            let td = match types.get(&name) {
                Some(td) => *td,
                None => break,
            };
            if let Some(p) = &td.pred {
                let mut env = Env::new();
                env.insert("self".into(), v.clone());
                if self.eval(p, &env, cur)? != Val::Bool(true) {
                    return Ok(Some(format!("{} requires {}", name, fmt_expr(p))));
                }
            }
            t = td.base.clone();
        }
        Ok(None)
    }

    pub fn call(&mut self, name: &str, args: Vec<Val>, caller: &str) -> Result<Val, RunErr> {
        let fns = self.fns;
        let f = match fns.get(name) {
            Some(f) => *f,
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
            if let Some(txt) = self.broken_refinement(ty, v, name)? {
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
        if let Some(txt) = self.broken_refinement(&f.ret, &r, name)? {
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
            Val::Bool(_) => Err(RunErr::Other("expected an Int".into())),
        }
    }

    fn boolean(&mut self, e: &Expr, env: &Env, cur: &str) -> Result<bool, RunErr> {
        match self.eval(e, env, cur)? {
            Val::Bool(b) => Ok(b),
            Val::Int(_) => Err(RunErr::Other("expected a Bool".into())),
        }
    }

    pub fn eval(&mut self, e: &Expr, env: &Env, cur: &str) -> Result<Val, RunErr> {
        let overflow = || RunErr::Other("integer too large for the interpreter".to_string());
        Ok(match e {
            Expr::Int(n) => Val::Int(*n),
            Expr::Bool(b) => Val::Bool(*b),
            Expr::Var(n) => match env.get(n) {
                Some(v) => v.clone(),
                None => return Err(RunErr::Other(format!("unknown name '{}'", n))),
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
            Expr::If(c, t, el) => {
                if self.boolean(c, env, cur)? {
                    self.eval(t, env, cur)?
                } else {
                    self.eval(el, env, cur)?
                }
            }
            Expr::Let(n, ann, v, rest) => {
                let val = self.eval(v, env, cur)?;
                if let Some(ty) = ann {
                    if let Some(txt) = self.broken_refinement(ty, &val, cur)? {
                        return Err(RunErr::Violation {
                            kind: "let_refinement",
                            func: cur.to_string(),
                            msg: format!("{} = {}: {}", n, val_text(&val), txt),
                        });
                    }
                }
                let mut env2 = env.clone();
                env2.insert(n.clone(), val);
                self.eval(rest, &env2, cur)?
            }
        })
    }
}
