//! Lookup tables for a module: its functions, types and variants.

use crate::ast::*;
use crate::generic::Generics;
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

pub struct Ctx<'a> {
    pub fns: HashMap<String, &'a FnDef>,
    pub types: HashMap<String, &'a TypeDef>,
    /// Variant name to its sum type and position within it.
    pub variants: HashMap<String, (&'a TypeDef, usize)>,
    /// Solver declarations for the types used so far, in dependency order.
    pub decls: RefCell<Vec<String>>,
    pub declared: RefCell<HashSet<String>>,
    /// Text of each distinct floating-point literal; its position names it.
    pub float_lits: RefCell<Vec<String>>,
    /// Operators defined by impls: key from `op_key` to the function's name.
    pub ops: HashMap<String, String>,
    /// Operator expressions resolved to a function, keyed by the address of
    /// the expression in the syntax tree. Filled in during type checking.
    pub op_calls: RefCell<HashMap<usize, String>>,
    /// The generic definitions, while they are being expanded. `None` once
    /// the module holds only concrete code, which is all the checker sees.
    pub gen: Option<&'a Generics>,
}

/// The lookup key for an operator: its trait and the base types it joins.
pub fn op_key(tr: &str, left: &Ty, right: Option<&Ty>) -> String {
    format!("{}|{}|{}", tr, ty_name(left), right.map(ty_name).unwrap_or_default())
}

impl<'a> Ctx<'a> {
    /// Build the tables. The second value lists (line, message) for duplicates.
    pub fn build(m: &'a Module) -> (Ctx<'a>, Vec<(usize, String)>) {
        Ctx::build_with(m, None)
    }

    pub fn build_with(m: &'a Module, gen: Option<&'a Generics>) -> (Ctx<'a>, Vec<(usize, String)>) {
        let mut c = Ctx {
            gen,
            fns: HashMap::new(),
            types: HashMap::new(),
            variants: HashMap::new(),
            decls: RefCell::new(vec![]),
            declared: RefCell::new(HashSet::new()),
            float_lits: RefCell::new(vec![]),
            ops: HashMap::new(),
            op_calls: RefCell::new(HashMap::new()),
        };
        let mut errs = vec![];
        for td in &m.types {
            if c.types.insert(td.name.clone(), td).is_some() {
                errs.push((td.line, format!("type '{}' is defined twice", td.name)));
            }
        }
        for td in &m.types {
            if let TypeKind::Sum(vs) = &td.kind {
                for (i, v) in vs.iter().enumerate() {
                    if c.types.contains_key(&v.name) {
                        errs.push((td.line, format!("variant '{}' has the same name as a type", v.name)));
                    }
                    if c.variants.insert(v.name.clone(), (td, i)).is_some() {
                        errs.push((td.line, format!("variant '{}' is defined twice", v.name)));
                    }
                }
            }
        }
        for f in &m.fns {
            if c.fns.insert(f.name.clone(), f).is_some() {
                let what = if f.op.is_some() { "operator" } else { "function" };
                errs.push((f.line, format!("{} '{}' is defined twice", what, f.name)));
            }
        }
        for f in &m.fns {
            let (tr, for_ty) = match &f.op {
                Some(x) => x,
                None => continue,
            };
            let wanted = if tr == "Neg" { 1 } else { 2 };
            if f.params.len() != wanted {
                errs.push((f.line, format!("impl {} needs a function of {} parameter(s)", tr, wanted)));
                continue;
            }
            // `for Vector` names a sized alias without its sizes.
            let for_full = match for_ty {
                Ty::Named(n) => match c.types.get(n) {
                    Some(td) if !td.params.is_empty() => {
                        Ty::App(n.clone(), td.params.iter().map(|_| Expr::Int(0)).collect())
                    }
                    _ => for_ty.clone(),
                },
                _ => for_ty.clone(),
            };
            let left = c.base(&f.params[0].1);
            if c.base(&for_full) != left {
                errs.push((
                    f.line,
                    format!(
                        "impl {} for {}: the first parameter must be a {}",
                        tr,
                        ty_name(for_ty),
                        ty_name(for_ty)
                    ),
                ));
                continue;
            }
            let right = f.params.get(1).map(|p| c.base(&p.1));
            let number = |t: &Ty| *t == Ty::Int || *t == Ty::Float;
            if number(&left) && right.as_ref().map(number).unwrap_or(true) {
                errs.push((f.line, format!("impl {}: operators on numbers are built in and cannot be redefined", tr)));
                continue;
            }
            let key = op_key(tr, &left, right.as_ref());
            if c.ops.insert(key, f.name.clone()).is_some() {
                errs.push((
                    f.line,
                    format!("impl {}: this operator is already defined for these types", tr),
                ));
            }
        }
        (c, errs)
    }

    /// If the type is a record, possibly with size arguments: its definition,
    /// its fields, and its size parameters mapped to the arguments given.
    pub fn record_app(
        &self,
        ty: &Ty,
    ) -> Option<(&'a TypeDef, &'a Vec<(String, Ty)>, HashMap<String, Expr>)> {
        let (name, args): (&String, &[Expr]) = match ty {
            Ty::Named(n) => (n, &[]),
            Ty::App(n, a) => (n, a.as_slice()),
            _ => return None,
        };
        let td: &'a TypeDef = self.types.get(name)?;
        if let TypeKind::Record(fs) = &td.kind {
            let map = td.params.iter().cloned().zip(args.iter().cloned()).collect();
            return Some((td, fs, map));
        }
        None
    }

    /// Record that an operator expression resolves to a function.
    pub fn note_op(&self, e: &Expr, fname: &str) {
        self.op_calls.borrow_mut().insert(e as *const Expr as usize, fname.to_string());
    }

    /// The function an operator expression resolved to, if any.
    pub fn op_fn(&self, e: &Expr) -> Option<String> {
        self.op_calls.borrow().get(&(e as *const Expr as usize)).cloned()
    }

    /// The type behind a parameterised alias, with its arguments filled in.
    pub fn expand(&self, name: &str, args: &[Expr]) -> Option<Ty> {
        let td = self.types.get(name)?;
        if let TypeKind::Alias(b) = &td.kind {
            if td.params.len() != args.len() {
                return None;
            }
            let map: HashMap<String, Expr> =
                td.params.iter().cloned().zip(args.iter().cloned()).collect();
            return Some(subst_ty(b, &map));
        }
        None
    }

    /// Follow aliases until reaching a built-in type, a record or a sum type.
    /// Array lengths are dropped: the base type says what a value is made of,
    /// and lengths are proven separately.
    pub fn base(&self, ty: &Ty) -> Ty {
        let mut t = ty.clone();
        for _ in 0..32 {
            let next = match &t {
                Ty::Named(n) => match self.types.get(n) {
                    Some(td) => match &td.kind {
                        TypeKind::Alias(b) if td.params.is_empty() => b.clone(),
                        _ => return t,
                    },
                    None => return t,
                },
                Ty::App(n, args) => match self.expand(n, args) {
                    Some(x) => x,
                    // A sized record: its sizes are proven separately too.
                    None => match self.types.get(n).map(|td| &td.kind) {
                        Some(TypeKind::Record(_)) => return Ty::Named(n.clone()),
                        _ => return t,
                    },
                },
                Ty::Array(e, _) => return Ty::Array(Box::new(self.base(e)), None),
                _ => return t,
            };
            t = next;
        }
        t
    }

    pub fn record_fields(&self, ty: &Ty) -> Option<(&'a TypeDef, &'a Vec<(String, Ty)>)> {
        if let Ty::Named(n) = self.base(ty) {
            if let Some(td) = self.types.get(&n) {
                let td: &'a TypeDef = td;
                if let TypeKind::Record(fs) = &td.kind {
                    return Some((td, fs));
                }
            }
        }
        None
    }

    pub fn sum_variants(&self, ty: &Ty) -> Option<(&'a TypeDef, &'a Vec<Variant>)> {
        if let Ty::Named(n) = self.base(ty) {
            if let Some(td) = self.types.get(&n) {
                let td: &'a TypeDef = td;
                if let TypeKind::Sum(vs) = &td.kind {
                    return Some((td, vs));
                }
            }
        }
        None
    }

    /// The declared fields behind `Name { ... }`: a record type or a variant.
    /// Returns the owning type and the fields.
    pub fn literal_fields(&self, name: &str) -> Option<(&'a TypeDef, &'a Vec<(String, Ty)>, bool)> {
        if let Some(td) = self.types.get(name) {
            let td: &'a TypeDef = td;
            if let TypeKind::Record(fs) = &td.kind {
                return Some((td, fs, true));
            }
            return None;
        }
        if let Some((td, i)) = self.variants.get(name) {
            let td: &'a TypeDef = td;
            if let TypeKind::Sum(vs) = &td.kind {
                return Some((td, &vs[*i].fields, false));
            }
        }
        None
    }

    fn deps(td: &TypeDef) -> Vec<String> {
        let mut out = vec![];
        fn names(t: &Ty, out: &mut Vec<String>) {
            match t {
                Ty::Named(n) | Ty::App(n, _) => out.push(n.clone()),
                Ty::Array(e, _) => names(e, out),
                _ => {}
            }
        }
        let mut add = |t: &Ty| names(t, &mut out);
        match &td.kind {
            TypeKind::Alias(b) => add(b),
            TypeKind::Record(fs) => fs.iter().for_each(|(_, t)| add(t)),
            TypeKind::Sum(vs) => vs.iter().for_each(|v| v.fields.iter().for_each(|(_, t)| add(t))),
        }
        out
    }

    /// Types in dependency order, or an error for an unknown or recursive type.
    pub fn type_order(&self, m: &'a Module) -> Result<Vec<&'a TypeDef>, (usize, String)> {
        // 0 = unvisited, 1 = in progress, 2 = done
        let mut state: HashMap<String, u8> = HashMap::new();
        let mut order = vec![];
        fn visit<'a>(
            c: &Ctx<'a>,
            td: &'a TypeDef,
            state: &mut HashMap<String, u8>,
            order: &mut Vec<&'a TypeDef>,
        ) -> Result<(), (usize, String)> {
            match state.get(&td.name).copied().unwrap_or(0) {
                2 => return Ok(()),
                1 => {
                    return Err((
                        td.line,
                        format!("type '{}' refers to itself; recursive types are not supported yet", td.name),
                    ))
                }
                _ => {}
            }
            state.insert(td.name.clone(), 1);
            for d in Ctx::deps(td) {
                match c.types.get(&d) {
                    Some(dep) => visit(c, dep, state, order)?,
                    None => {
                        return Err((td.line, format!("type '{}' uses the unknown type '{}'", td.name, d)))
                    }
                }
            }
            state.insert(td.name.clone(), 2);
            order.push(td);
            Ok(())
        }
        for td in &m.types {
            visit(self, td, &mut state, &mut order)?;
        }
        Ok(order)
    }
}
