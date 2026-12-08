//! Generic types and functions.
//!
//! The checker proper understands only concrete types. This pass runs first
//! and expands every generic definition into one copy per set of type
//! arguments it is used at: `Option<Int>` becomes an ordinary sum type named
//! `Option<Int>`, and `unwrap_or` used at `Int` becomes an ordinary function
//! named `unwrap_or<Int>`. Each copy is then verified like any other code, so
//! nothing is assumed about a type parameter that is not true of the type it
//! stands for.
//!
//! Working out which copies are needed takes type inference, so the pass
//! repeats: type-check what exists, collect the copies that were asked for
//! and did not exist, create them, and check again until nothing is missing.

use crate::ast::*;
use crate::ctx::Ctx;
use crate::verify;
use std::cell::RefCell;
use std::collections::HashMap;

/// The message of a type error that only means "a copy is missing; create it
/// and check again". It never reaches the user.
pub const PENDING: &str = "\u{1}a generic instance is not ready yet";

pub struct Generics {
    /// Generic type definitions by name.
    pub types: HashMap<String, TypeDef>,
    /// The name written to build a value (a variant, or a record type) mapped
    /// to the generic type it belongs to.
    pub ctors: HashMap<String, String>,
    /// Generic function definitions by name.
    pub fns: HashMap<String, FnDef>,
    /// Each expanded type: its internal name, its generic type and arguments.
    pub instances: HashMap<String, (String, Vec<Ty>)>,
    /// Copies asked for during type checking: (is a function, name, arguments).
    pub requests: RefCell<Vec<(bool, String, Vec<Ty>)>>,
    /// Expressions and match arms, by address, that type checking resolved to
    /// an expanded name.
    pub resolved: RefCell<HashMap<usize, String>>,
}

impl Generics {
    pub fn request(&self, is_fn: bool, name: &str, args: &[Ty]) {
        self.requests.borrow_mut().push((is_fn, name.to_string(), args.to_vec()));
    }

    pub fn note<T>(&self, node: &T, name: &str) {
        self.resolved.borrow_mut().insert(node as *const T as usize, name.to_string());
    }

    /// The fields declared for a constructor name of a generic type.
    pub fn ctor_fields(&self, name: &str) -> Option<(&TypeDef, &Vec<(String, Ty)>)> {
        let td = self.types.get(self.ctors.get(name)?)?;
        match &td.kind {
            TypeKind::Record(fs) => Some((td, fs)),
            TypeKind::Sum(vs) => vs.iter().find(|v| v.name == name).map(|v| (td, &v.fields)),
            TypeKind::Alias(_) => None,
        }
    }

    /// Match a declared type that mentions type parameters against a concrete
    /// type, recording what each parameter must be. A parameter already
    /// bound keeps its first binding; a clash is reported later, when the
    /// argument is checked against the expanded copy.
    pub fn unify(&self, pat: &Ty, actual: &Ty, tparams: &[String], bind: &mut HashMap<String, Ty>) {
        match pat {
            Ty::Named(n) if tparams.contains(n) => {
                bind.entry(n.clone()).or_insert_with(|| actual.clone());
            }
            Ty::Array(pe, _) => {
                if let Ty::Array(ae, _) = actual {
                    self.unify(pe, ae, tparams, bind);
                }
            }
            Ty::Inst(g, targs, _) => {
                if let Ty::Named(inst) | Ty::App(inst, _) = actual {
                    if let Some((g0, cargs)) = self.instances.get(inst) {
                        if g0 == g {
                            for (t, c) in targs.iter().zip(cargs) {
                                self.unify(t, c, tparams, bind);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// A declared type with its type parameters filled in, as the concrete
    /// type the checker uses. `None` if a parameter is still unknown or an
    /// expanded type it needs does not exist yet (which is then requested).
    pub fn close(
        &self,
        pat: &Ty,
        tparams: &[String],
        bind: &HashMap<String, Ty>,
        ctx: &Ctx,
    ) -> Option<Ty> {
        Some(match pat {
            Ty::Named(n) if tparams.contains(n) => bind.get(n)?.clone(),
            Ty::Array(e, _) => Ty::Array(Box::new(self.close(e, tparams, bind, ctx)?), None),
            Ty::Inst(g, targs, _) => {
                let mut args = vec![];
                for t in targs {
                    args.push(self.close(t, tparams, bind, ctx)?);
                }
                let name = inst_name(g, &args);
                if !ctx.types.contains_key(&name) {
                    self.request(false, g, &args);
                    return None;
                }
                Ty::Named(name)
            }
            other => ctx.base(other),
        })
    }
}

/// Replace type parameters by the types they stand for.
fn subst_tparams(t: &Ty, map: &HashMap<String, Ty>) -> Ty {
    match t {
        Ty::Named(n) => map.get(n).cloned().unwrap_or_else(|| t.clone()),
        Ty::Array(e, s) => Ty::Array(Box::new(subst_tparams(e, map)), s.clone()),
        Ty::Inst(n, targs, sizes) => {
            Ty::Inst(n.clone(), targs.iter().map(|a| subst_tparams(a, map)).collect(), sizes.clone())
        }
        _ => t.clone(),
    }
}

fn instantiate_type(g: &TypeDef, args: &[Ty], name: &str) -> TypeDef {
    let map: HashMap<String, Ty> = g.tparams.iter().cloned().zip(args.iter().cloned()).collect();
    let suffix = &name[g.name.len()..];
    let fields = |fs: &Vec<(String, Ty)>| -> Vec<(String, Ty)> {
        fs.iter().map(|(f, t)| (f.clone(), subst_tparams(t, &map))).collect()
    };
    let kind = match &g.kind {
        TypeKind::Record(fs) => TypeKind::Record(fields(fs)),
        TypeKind::Sum(vs) => TypeKind::Sum(
            vs.iter()
                .map(|v| Variant { name: format!("{}{}", v.name, suffix), fields: fields(&v.fields) })
                .collect(),
        ),
        TypeKind::Alias(b) => TypeKind::Alias(subst_tparams(b, &map)),
    };
    TypeDef {
        name: name.to_string(),
        params: g.params.clone(),
        tparams: vec![],
        kind,
        pred: g.pred.clone(),
        line: g.line,
    }
}

/// A copy of a generic function at given type arguments. Only the first copy
/// of each function keeps the examples and counts as public, so examples run
/// once and a missing intent is reported once.
fn instantiate_fn(g: &FnDef, args: &[Ty], first: bool) -> FnDef {
    let map: HashMap<String, Ty> =
        g.type_params.iter().cloned().zip(args.iter().cloned()).collect();
    let mut f = g.clone();
    f.name = inst_name(&g.name, args);
    f.type_params = vec![];
    if !first {
        f.examples.clear();
        f.is_pub = false;
    }
    for (_, t) in f.params.iter_mut() {
        *t = subst_tparams(t, &map);
    }
    f.ret = subst_tparams(&f.ret, &map);
    if let Some(b) = &mut f.body {
        walk_mut(b, &mut |x| {
            if let Expr::Let(_, Some(t), _, _) | Expr::VarDecl(_, Some(t), _, _) = x {
                *t = subst_tparams(t, &map);
            }
        });
    }
    f
}

/// Turns every written `Name<Type, ...>` into the name of an expanded type,
/// creating the expanded type if it does not exist yet.
struct Resolver<'a> {
    gen: &'a mut Generics,
    /// Non-generic type definitions, for looking through aliases.
    plain: HashMap<String, TypeDef>,
    created: Vec<TypeDef>,
}

impl Resolver<'_> {
    /// The form a type takes as a type argument: lengths are dropped and
    /// plain aliases are looked through, so that `Option<Array<Int, 3>>` and
    /// a value built from an array of three numbers agree on the type.
    fn norm(&self, t: &Ty) -> Ty {
        match t {
            Ty::Array(e, _) => Ty::Array(Box::new(self.norm(e)), None),
            Ty::Named(n) => match self.plain.get(n) {
                Some(TypeDef { kind: TypeKind::Alias(b), pred: None, params, .. })
                    if params.is_empty() =>
                {
                    self.norm(b)
                }
                _ => t.clone(),
            },
            Ty::App(n, args) => match self.plain.get(n) {
                Some(TypeDef { kind: TypeKind::Alias(b), params, .. })
                    if params.len() == args.len() =>
                {
                    let map: HashMap<String, Expr> =
                        params.iter().cloned().zip(args.iter().cloned()).collect();
                    self.norm(&subst_ty(b, &map))
                }
                _ => Ty::Named(n.clone()),
            },
            _ => t.clone(),
        }
    }

    fn ty(&mut self, t: &mut Ty, tparams: &[String]) -> Result<(), String> {
        match t {
            Ty::Array(e, _) => self.ty(e, tparams),
            Ty::Named(n) => {
                if !tparams.contains(n) && self.gen.types.contains_key(n) {
                    let g = &self.gen.types[n];
                    return Err(format!(
                        "'{}' takes {} type argument(s): write {}<...>",
                        n,
                        g.tparams.len(),
                        n
                    ));
                }
                Ok(())
            }
            Ty::Inst(n, targs, sizes) => {
                for a in targs.iter_mut() {
                    self.ty(a, tparams)?;
                }
                let g = match self.gen.types.get(n) {
                    Some(g) => g.clone(),
                    None => {
                        return Err(format!(
                            "'{}' is not a generic type, so it takes no type arguments",
                            n
                        ))
                    }
                };
                if g.tparams.len() != targs.len() {
                    return Err(format!(
                        "'{}' takes {} type argument(s), {} given",
                        n,
                        g.tparams.len(),
                        targs.len()
                    ));
                }
                if g.params.len() != sizes.len() {
                    return Err(format!(
                        "'{}' takes {} size argument(s), {} given",
                        n,
                        g.params.len(),
                        sizes.len()
                    ));
                }
                // Inside a generic definition the arguments may still
                // mention its own type parameters: leave those for later.
                let open = targs.iter().any(|a| mentions(a, tparams));
                if open {
                    return Ok(());
                }
                let args: Vec<Ty> = targs.iter().map(|a| self.norm(a)).collect();
                let name = inst_name(n, &args);
                if !self.gen.instances.contains_key(&name) {
                    self.gen.instances.insert(name.clone(), (n.clone(), args.clone()));
                    self.created.push(instantiate_type(&g, &args, &name));
                }
                *t = if sizes.is_empty() {
                    Ty::Named(name)
                } else {
                    Ty::App(name, sizes.clone())
                };
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn type_def(&mut self, td: &mut TypeDef) -> Result<(), String> {
        let tp = td.tparams.clone();
        let res = match &mut td.kind {
            TypeKind::Alias(b) => self.ty(b, &tp),
            TypeKind::Record(fs) => fs.iter_mut().try_for_each(|(_, t)| self.ty(t, &tp)),
            TypeKind::Sum(vs) => vs
                .iter_mut()
                .try_for_each(|v| v.fields.iter_mut().try_for_each(|(_, t)| self.ty(t, &tp))),
        };
        res.map_err(|e| format!("type '{}': {}", show_name(&td.name), e))
    }

    fn fn_def(&mut self, f: &mut FnDef) -> Result<(), String> {
        let tp = f.type_params.clone();
        let mut res = f.params.iter_mut().try_for_each(|(_, t)| self.ty(t, &tp));
        if res.is_ok() {
            res = self.ty(&mut f.ret, &tp);
        }
        if let (Ok(()), Some(b)) = (&res, &mut f.body) {
            let mut err = None;
            walk_mut(b, &mut |x| {
                if let Expr::Let(_, Some(t), _, _) | Expr::VarDecl(_, Some(t), _, _) = x {
                    if let (Err(e), None) = (self.ty(t, &tp), &err) {
                        err = Some(e);
                    }
                }
            });
            if let Some(e) = err {
                res = Err(e);
            }
        }
        res.map_err(|e| format!("{}: {}", show_name(&f.name), e))
    }
}

fn mentions(t: &Ty, tparams: &[String]) -> bool {
    match t {
        Ty::Named(n) => tparams.contains(n),
        Ty::Array(e, _) => mentions(e, tparams),
        Ty::Inst(_, targs, _) => targs.iter().any(|a| mentions(a, tparams)),
        _ => false,
    }
}

/// Resolve the written types of everything concrete, repeating until the
/// expanded types this creates have had their own fields resolved too.
fn resolve_written(mono: &mut Module, gen: &mut Generics) -> Result<(), String> {
    for _ in 0..64 {
        let plain: HashMap<String, TypeDef> =
            mono.types.iter().map(|t| (t.name.clone(), t.clone())).collect();
        let mut r = Resolver { gen, plain, created: vec![] };
        for td in mono.types.iter_mut() {
            r.type_def(td)?;
        }
        for f in mono.fns.iter_mut() {
            r.fn_def(f)?;
        }
        if r.created.is_empty() {
            return Ok(());
        }
        let created = std::mem::take(&mut r.created);
        mono.types.extend(created);
    }
    Err("generic types expand without end".into())
}

/// Expand the generic definitions of a module. `extras` are loose expressions
/// (such as one given to `attesa eval`) to resolve against the module too.
/// The error is a type error message.
pub fn expand(m: &Module, extras: &[Expr]) -> Result<(Module, Vec<Expr>), String> {
    let generic_types = m.types.iter().any(|t| !t.tparams.is_empty());
    let generic_fns = m.fns.iter().any(|f| !f.type_params.is_empty());
    if !generic_types && !generic_fns {
        return Ok((m.clone(), extras.to_vec()));
    }
    let mut gen = Generics {
        types: HashMap::new(),
        ctors: HashMap::new(),
        fns: HashMap::new(),
        instances: HashMap::new(),
        requests: RefCell::new(vec![]),
        resolved: RefCell::new(HashMap::new()),
    };
    let mut mono = Module { name: m.name.clone(), level: m.level, types: vec![], fns: vec![] };
    for td in &m.types {
        if td.tparams.is_empty() {
            mono.types.push(td.clone());
            continue;
        }
        match &td.kind {
            TypeKind::Record(_) => {
                gen.ctors.insert(td.name.clone(), td.name.clone());
            }
            TypeKind::Sum(vs) => {
                for v in vs {
                    if gen.ctors.insert(v.name.clone(), td.name.clone()).is_some() {
                        return Err(format!("variant '{}' is defined twice", v.name));
                    }
                }
            }
            TypeKind::Alias(_) => {}
        }
        if gen.types.insert(td.name.clone(), td.clone()).is_some() {
            return Err(format!("type '{}' is defined twice", td.name));
        }
    }
    for f in &m.fns {
        if f.type_params.is_empty() {
            mono.fns.push(f.clone());
        } else if gen.fns.insert(f.name.clone(), f.clone()).is_some() {
            return Err(format!("function '{}' is defined twice", f.name));
        }
    }
    for n in gen.types.keys().chain(gen.ctors.keys()) {
        if mono.types.iter().any(|t| &t.name == n) {
            return Err(format!("'{}' is defined twice", n));
        }
    }
    for n in gen.fns.keys() {
        if mono.fns.iter().any(|f| &f.name == n) {
            return Err(format!("function '{}' is defined twice", n));
        }
    }
    // The types written inside generic definitions are checked for arity now,
    // so a mistake is reported even if the definition is never used.
    {
        let mut defs: Vec<TypeDef> = gen.types.values().cloned().collect();
        let mut fns: Vec<FnDef> = gen.fns.values().cloned().collect();
        let plain = mono.types.iter().map(|t| (t.name.clone(), t.clone())).collect();
        let mut r = Resolver { gen: &mut gen, plain, created: vec![] };
        for td in defs.iter_mut() {
            r.type_def(td)?;
        }
        for f in fns.iter_mut() {
            r.fn_def(f)?;
        }
        let created = std::mem::take(&mut r.created);
        mono.types.extend(created);
    }

    // Each generic function must make sense for any type, not only for the
    // types it happens to be used at. Check its body once with every type
    // parameter standing for a type about which nothing is known.
    {
        let mut names: Vec<String> = gen.fns.keys().cloned().collect();
        names.sort();
        for name in names {
            let g = gen.fns[&name].clone();
            let taken = |n: &String| {
                mono.types.iter().any(|t| &t.name == n)
                    || gen.types.contains_key(n)
                    || gen.ctors.contains_key(n)
            };
            if g.type_params.iter().any(taken) {
                continue;
            }
            let mut scratch = mono.clone();
            let saved = gen.instances.clone();
            for p in &g.type_params {
                scratch.types.push(TypeDef {
                    name: p.clone(),
                    params: vec![],
                    tparams: vec![],
                    kind: TypeKind::Sum(vec![
                        Variant { name: format!("{}#1", p), fields: vec![] },
                        Variant { name: format!("{}#2", p), fields: vec![] },
                    ]),
                    pred: None,
                    line: g.line,
                });
            }
            let args: Vec<Ty> = g.type_params.iter().map(|p| Ty::Named(p.clone())).collect();
            scratch.fns.push(instantiate_fn(&g, &args, false));
            let res = settle(&mut scratch, &mut gen, &[], false);
            gen.instances = saved;
            res?;
        }
    }

    let mut extras: Vec<Expr> = extras.to_vec();
    let resolved = settle(&mut mono, &mut gen, &extras, true)?;
    {
        // Everything exists and type-checks: write the resolved names in.
        let rename = |e: &mut Expr| {
            walk_mut(e, &mut |x| {
                let addr = x as *const Expr as usize;
                match x {
                    Expr::Record(n, _, _) | Expr::Var(n) | Expr::Call(n, _, _) => {
                        if let Some(r) = resolved.get(&addr) {
                            *n = r.clone();
                        }
                    }
                    Expr::Match(_, arms) => {
                        for arm in arms.iter_mut() {
                            let a = arm as *const Arm as usize;
                            if let (Pattern::Variant(n, _), Some(r)) = (&mut arm.pat, resolved.get(&a)) {
                                *n = r.clone();
                            }
                        }
                    }
                    _ => {}
                }
            });
        };
        for td in mono.types.iter_mut() {
            if let Some(p) = &mut td.pred {
                rename(p);
            }
        }
        for f in mono.fns.iter_mut() {
            for c in f.requires.iter_mut().chain(f.ensures.iter_mut()).chain(f.examples.iter_mut()) {
                rename(&mut c.expr);
            }
            if let Some(d) = &mut f.decreases {
                rename(d);
            }
            if let Some(b) = &mut f.body {
                rename(b);
            }
        }
        for e in extras.iter_mut() {
            rename(e);
        }
    }
    Ok((mono, extras))
}

/// Create copies until every use has one and the module type-checks. Returns
/// the names type checking resolved, keyed by the address of the node.
fn settle(
    mono: &mut Module,
    gen: &mut Generics,
    extras: &[Expr],
    defaults: bool,
) -> Result<HashMap<usize, String>, String> {
    let mut made_default = !defaults;
    for _round in 0..200 {
        resolve_written(mono, gen)?;
        gen.requests.borrow_mut().clear();
        gen.resolved.borrow_mut().clear();
        let checked: Result<(), String> = {
            let (ctx, dups) = Ctx::build_with(mono, Some(gen));
            match dups.first() {
                Some((_, msg)) => Err(msg.clone()),
                None => verify::resolve_operators(mono, &ctx).and_then(|_| {
                    let none = HashMap::new();
                    // The examples of a generic function say which copies of
                    // it are wanted, before any copy exists to hold them.
                    for g in gen.fns.values() {
                        for c in &g.examples {
                            let _ = verify::infer(&c.expr, &none, &ctx);
                        }
                    }
                    extras.iter().try_for_each(|e| verify::infer(e, &none, &ctx).map(|_| ()))
                }),
            }
        };
        let mut added = false;
        let requests = std::mem::take(&mut *gen.requests.borrow_mut());
        for (is_fn, name, args) in requests {
            let iname = inst_name(&name, &args);
            if is_fn {
                if !mono.fns.iter().any(|f| f.name == iname) {
                    let prefix = format!("{}<", name);
                    let first = !mono.fns.iter().any(|f| f.name.starts_with(&prefix));
                    mono.fns.push(instantiate_fn(&gen.fns[&name], &args, first));
                    added = true;
                }
            } else if !gen.instances.contains_key(&iname) {
                gen.instances.insert(iname.clone(), (name.clone(), args.clone()));
                mono.types.push(instantiate_type(&gen.types[&name], &args, &iname));
                added = true;
            }
        }
        if added {
            continue;
        }
        if let Err(msg) = checked {
            if msg.contains(PENDING) {
                return Err("a generic type or function could not be expanded".into());
            }
            return Err(show_name(&msg));
        }
        if !made_default {
            // A generic function nobody calls would otherwise go unverified.
            // Verify it with Int standing for each type parameter.
            made_default = true;
            let mut names: Vec<&String> = gen.fns.keys().collect();
            names.sort();
            for name in names {
                let prefix = format!("{}<", name);
                if !mono.fns.iter().any(|f| f.name.starts_with(&prefix)) {
                    let g = &gen.fns[name];
                    let args: Vec<Ty> = g.type_params.iter().map(|_| Ty::Int).collect();
                    mono.fns.push(instantiate_fn(g, &args, true));
                    added = true;
                }
            }
            if added {
                continue;
            }
        }
        return Ok(std::mem::take(&mut *gen.resolved.borrow_mut()));
    }
    Err("generic definitions expand without end".into())
}
