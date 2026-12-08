//! Lookup tables for a module: its functions, types and variants.

use crate::ast::*;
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
}

impl<'a> Ctx<'a> {
    /// Build the tables. The second value lists (line, message) for duplicates.
    pub fn build(m: &'a Module) -> (Ctx<'a>, Vec<(usize, String)>) {
        let mut c = Ctx {
            fns: HashMap::new(),
            types: HashMap::new(),
            variants: HashMap::new(),
            decls: RefCell::new(vec![]),
            declared: RefCell::new(HashSet::new()),
            float_lits: RefCell::new(vec![]),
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
                errs.push((f.line, format!("function '{}' is defined twice", f.name)));
            }
        }
        (c, errs)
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
                    None => return t,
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
