//! Syntax tree for the Attesa subset the prototype understands.

use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq)]
pub enum Ty {
    Int,
    Bool,
    /// A 64-bit floating-point number. The prover treats its values as opaque.
    Float,
    Named(String),
    /// A type alias applied to size arguments, such as `Vector<n>`.
    App(String, Vec<Expr>),
    /// A generic type applied to type arguments, such as `Option<Int>`, with
    /// any size arguments after them. It exists only until generics are
    /// expanded: the checker itself never sees one.
    Inst(String, Vec<Ty>, Vec<Expr>),
    /// `Array<T>` or `Array<T, n>`: elements and an optional length.
    Array(Box<Ty>, Option<Box<Expr>>),
    /// The type of a statement: a loop, an assignment, an `if` with no value.
    Unit,
}

pub fn ty_name(t: &Ty) -> String {
    match t {
        Ty::Int => "Int".into(),
        Ty::Bool => "Bool".into(),
        Ty::Float => "F64".into(),
        Ty::Named(n) => show_name(n),
        Ty::App(n, args) => {
            let a: Vec<String> = args.iter().map(fmt_expr).collect();
            match show_name(n).strip_suffix('>') {
                // An instance of a generic type that also takes sizes.
                Some(open) => format!("{}, {}>", open, a.join(", ")),
                None => format!("{}<{}>", n, a.join(", ")),
            }
        }
        Ty::Inst(n, targs, sizes) => {
            let mut a: Vec<String> = targs.iter().map(ty_name).collect();
            a.extend(sizes.iter().map(fmt_expr));
            format!("{}<{}>", n, a.join(", "))
        }
        Ty::Array(e, Some(n)) => format!("Array<{}, {}>", ty_name(e), fmt_expr(n)),
        Ty::Array(e, None) => format!("Array<{}>", ty_name(e)),
        Ty::Unit => "no value".into(),
    }
}

/// The name of an instance of a generic type or function as a reader should
/// see it. Inside the checker the type arguments are joined by '&', which is
/// safe in a solver symbol: `Pair<Int&Bool>` is shown as `Pair<Int, Bool>`.
pub fn show_name(n: &str) -> String {
    n.replace('&', ", ")
}

/// A constructor or function name without the type arguments that expanding
/// generics attached to it: `Some<Int>` is written `Some` in source.
pub fn bare_name(n: &str) -> &str {
    match n.find('<') {
        Some(i) => &n[..i],
        None => n,
    }
}

/// The internal name of a generic type or function at given type arguments.
pub fn inst_name(generic: &str, args: &[Ty]) -> String {
    fn arg(t: &Ty) -> String {
        match t {
            Ty::Int => "Int".into(),
            Ty::Bool => "Bool".into(),
            Ty::Float => "F64".into(),
            Ty::Named(n) => n.clone(),
            Ty::Array(e, _) => format!("Array<{}>", arg(e)),
            _ => "?".into(),
        }
    }
    let a: Vec<String> = args.iter().map(arg).collect();
    format!("{}<{}>", generic, a.join("&"))
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum UnOp {
    Neg,
    Not,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Implies,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    Int(i128),
    Float(f64),
    Bool(bool),
    Var(String),
    Unary(UnOp, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    /// Function call: name, arguments, source line.
    Call(String, Vec<Expr>, usize),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    /// `let name (: Ty)? = value` followed by the rest of the block.
    Let(String, Option<Ty>, Box<Expr>, Box<Expr>),
    /// `Name { field: value, ... }`: builds a record or a variant with fields.
    Record(String, Vec<(String, Expr)>, usize),
    /// `value.field`
    Field(Box<Expr>, String),
    /// `value with { field: new, ... }`: a copy with some fields replaced.
    With(Box<Expr>, Vec<(String, Expr)>, usize),
    /// `match value { Pattern => result, ... }`
    Match(Box<Expr>, Vec<Arm>),
    /// `var name (: Ty)? = value` followed by the rest of the block.
    VarDecl(String, Option<Ty>, Box<Expr>, Box<Expr>),
    /// `name = value` followed by the rest of the block; the last field is the line.
    Assign(String, Box<Expr>, Box<Expr>, usize),
    /// A statement followed by the rest of the block.
    Seq(Box<Expr>, Box<Expr>),
    While(Box<WhileLoop>),
    /// The end of a block that produces no value.
    Unit,
    /// `[a, b, c]`
    ArrayLit(Vec<Expr>, usize),
    /// `array[index]`
    Index(Box<Expr>, Box<Expr>, usize),
    /// `name[i][j] = value` followed by the rest of the block.
    AssignIndex(String, Vec<Expr>, Box<Expr>, Box<Expr>, usize),
    /// `forall i in low..high: condition` (true) or `exists ...` (false).
    /// The range includes `low` and stops before `high`.
    Quant(bool, String, Box<Expr>, Box<Expr>, Box<Expr>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct WhileLoop {
    pub cond: Expr,
    pub invariants: Vec<Clause>,
    pub decreases: Option<Expr>,
    pub body: Expr,
    pub line: usize,
}

/// Call `f` on an expression and everything nested inside it.
pub fn walk(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(e);
    match e {
        Expr::Int(_) | Expr::Float(_) | Expr::Bool(_) | Expr::Var(_) | Expr::Unit => {}
        Expr::Unary(_, a) | Expr::Field(a, _) => walk(a, f),
        Expr::ArrayLit(items, _) => items.iter().for_each(|a| walk(a, f)),
        Expr::Quant(_, _, lo, hi, body) => {
            walk(lo, f);
            walk(hi, f);
            walk(body, f);
        }
        Expr::AssignIndex(_, idxs, v, rest, _) => {
            idxs.iter().for_each(|a| walk(a, f));
            walk(v, f);
            walk(rest, f);
        }
        Expr::Binary(_, a, b) | Expr::Seq(a, b) | Expr::Index(a, b, _) => {
            walk(a, f);
            walk(b, f);
        }
        Expr::Call(_, args, _) => args.iter().for_each(|a| walk(a, f)),
        Expr::If(c, t, el) => {
            walk(c, f);
            walk(t, f);
            walk(el, f);
        }
        Expr::Let(_, _, v, rest) | Expr::VarDecl(_, _, v, rest) | Expr::Assign(_, v, rest, _) => {
            walk(v, f);
            walk(rest, f);
        }
        Expr::Record(_, inits, _) => inits.iter().for_each(|(_, e)| walk(e, f)),
        Expr::With(a, ups, _) => {
            walk(a, f);
            ups.iter().for_each(|(_, e)| walk(e, f));
        }
        Expr::Match(s, arms) => {
            walk(s, f);
            arms.iter().for_each(|arm| walk(&arm.body, f));
        }
        Expr::While(w) => {
            walk(&w.cond, f);
            w.invariants.iter().for_each(|c| walk(&c.expr, f));
            if let Some(d) = &w.decreases {
                walk(d, f);
            }
            walk(&w.body, f);
        }
    }
}

/// Like `walk`, but each expression may be changed in place. A node is
/// visited before the nodes inside it.
pub fn walk_mut(e: &mut Expr, f: &mut dyn FnMut(&mut Expr)) {
    f(e);
    match e {
        Expr::Int(_) | Expr::Float(_) | Expr::Bool(_) | Expr::Var(_) | Expr::Unit => {}
        Expr::Unary(_, a) | Expr::Field(a, _) => walk_mut(a, f),
        Expr::ArrayLit(items, _) => items.iter_mut().for_each(|a| walk_mut(a, f)),
        Expr::Quant(_, _, lo, hi, body) => {
            walk_mut(lo, f);
            walk_mut(hi, f);
            walk_mut(body, f);
        }
        Expr::AssignIndex(_, idxs, v, rest, _) => {
            idxs.iter_mut().for_each(|a| walk_mut(a, f));
            walk_mut(v, f);
            walk_mut(rest, f);
        }
        Expr::Binary(_, a, b) | Expr::Seq(a, b) | Expr::Index(a, b, _) => {
            walk_mut(a, f);
            walk_mut(b, f);
        }
        Expr::Call(_, args, _) => args.iter_mut().for_each(|a| walk_mut(a, f)),
        Expr::If(c, t, el) => {
            walk_mut(c, f);
            walk_mut(t, f);
            walk_mut(el, f);
        }
        Expr::Let(_, _, v, rest) | Expr::VarDecl(_, _, v, rest) | Expr::Assign(_, v, rest, _) => {
            walk_mut(v, f);
            walk_mut(rest, f);
        }
        Expr::Record(_, inits, _) => inits.iter_mut().for_each(|(_, e)| walk_mut(e, f)),
        Expr::With(a, ups, _) => {
            walk_mut(a, f);
            ups.iter_mut().for_each(|(_, e)| walk_mut(e, f));
        }
        Expr::Match(s, arms) => {
            walk_mut(s, f);
            arms.iter_mut().for_each(|arm| walk_mut(&mut arm.body, f));
        }
        Expr::While(w) => {
            walk_mut(&mut w.cond, f);
            w.invariants.iter_mut().for_each(|c| walk_mut(&mut c.expr, f));
            if let Some(d) = &mut w.decreases {
                walk_mut(d, f);
            }
            walk_mut(&mut w.body, f);
        }
    }
}

/// Names assigned anywhere inside an expression.
pub fn assigned(e: &Expr) -> Vec<String> {
    let mut out = vec![];
    walk(e, &mut |x| {
        if let Expr::Assign(n, _, _, _) | Expr::AssignIndex(n, _, _, _, _) = x {
            if !out.contains(n) {
                out.push(n.clone());
            }
        }
    });
    out.sort();
    out
}

pub fn has_loop(e: &Expr) -> bool {
    let mut found = false;
    walk(e, &mut |x| {
        if matches!(x, Expr::While(_)) {
            found = true;
        }
    });
    found
}

#[derive(Debug, Clone, PartialEq)]
pub enum Pattern {
    Wildcard,
    /// Variant name, then (field, name it is bound to) pairs.
    Variant(String, Vec<(String, String)>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Arm {
    pub pat: Pattern,
    pub body: Expr,
}

#[derive(Debug, Clone)]
pub struct Variant {
    pub name: String,
    pub fields: Vec<(String, Ty)>,
}

#[derive(Debug, Clone)]
pub enum TypeKind {
    /// Another name for a type, optionally narrowed by a `where` condition.
    Alias(Ty),
    Record(Vec<(String, Ty)>),
    Sum(Vec<Variant>),
}

#[derive(Debug, Clone)]
pub struct TypeDef {
    pub name: String,
    /// Size parameters, as in `type Vector<n: Size> = ...`.
    pub params: Vec<String>,
    /// Type parameters, as in `type Option<T> = ...`. They come before any
    /// size parameters.
    pub tparams: Vec<String>,
    pub kind: TypeKind,
    pub pred: Option<Expr>,
    pub line: usize,
}

/// One contract clause, with its source text kept for diagnostics.
#[derive(Debug, Clone, PartialEq)]
pub struct Clause {
    pub expr: Expr,
    pub checked: bool,
    pub text: String,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct FnDef {
    pub name: String,
    /// Size parameters, as in `fn dot<n: Size>(...)`. Their values are worked
    /// out from the lengths of the arguments at each call.
    pub size_params: Vec<String>,
    /// Type parameters, as in `fn first<T, n: Size>(...)`.
    pub type_params: Vec<String>,
    pub params: Vec<(String, Ty)>,
    pub ret: Ty,
    pub intent: Option<String>,
    pub effects: Vec<String>,
    pub requires: Vec<Clause>,
    pub ensures: Vec<Clause>,
    pub decreases: Option<Expr>,
    pub examples: Vec<Clause>,
    pub body: Option<Expr>,
    pub is_extern: bool,
    pub is_pub: bool,
    /// A `spec fn`: usable only in contracts, and transparent to the prover.
    pub is_spec: bool,
    /// For a function inside `impl Add for T { ... }`: the trait and `T`.
    pub op: Option<(String, Ty)>,
    pub line: usize,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Level {
    Strict,
    Proven,
    Checked,
}

pub fn level_name(l: Level) -> &'static str {
    match l {
        Level::Strict => "strict",
        Level::Proven => "proven",
        Level::Checked => "checked",
    }
}

#[derive(Debug, Clone)]
pub struct Module {
    pub name: String,
    pub level: Level,
    pub types: Vec<TypeDef>,
    pub fns: Vec<FnDef>,
}

fn op_text(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Mod => "%",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::And => "and",
        BinOp::Or => "or",
        BinOp::Implies => "implies",
    }
}

/// Render an expression back to source-like text.
pub fn fmt_expr(e: &Expr) -> String {
    match e {
        Expr::Int(n) => n.to_string(),
        Expr::Float(x) => format!("{:?}", x),
        Expr::Bool(b) => b.to_string(),
        Expr::Var(n) => bare_name(n).to_string(),
        Expr::ArrayLit(items, _) => {
            let a: Vec<String> = items.iter().map(fmt_expr).collect();
            format!("[{}]", a.join(", "))
        }
        Expr::Index(a, i, _) => format!("{}[{}]", fmt_atom(a), fmt_expr(i)),
        Expr::Quant(fa, v, lo, hi, body) => format!(
            "{} {} in {}..{}: {}",
            if *fa { "forall" } else { "exists" },
            v,
            fmt_expr(lo),
            fmt_expr(hi),
            fmt_expr(body)
        ),
        Expr::AssignIndex(n, idxs, v, rest, _) => {
            let path: String = idxs.iter().map(|i| format!("[{}]", fmt_expr(i))).collect();
            format!("{}{} = {} {}", n, path, fmt_expr(v), fmt_expr(rest))
        }
        Expr::Unary(UnOp::Neg, a) => format!("-{}", fmt_atom(a)),
        Expr::Unary(UnOp::Not, a) => format!("not {}", fmt_atom(a)),
        Expr::Binary(op, a, b) => format!("{} {} {}", fmt_atom(a), op_text(*op), fmt_atom(b)),
        Expr::Call(n, args, _) => {
            let a: Vec<String> = args.iter().map(fmt_expr).collect();
            format!("{}({})", bare_name(n), a.join(", "))
        }
        Expr::If(c, t, el) => {
            format!("if {} {{ {} }} else {{ {} }}", fmt_expr(c), fmt_expr(t), fmt_expr(el))
        }
        Expr::Let(n, _, v, rest) => format!("let {} = {} {}", n, fmt_expr(v), fmt_expr(rest)),
        Expr::Record(n, fields, _) => {
            if fields.is_empty() {
                bare_name(n).to_string()
            } else {
                format!("{} {{ {} }}", bare_name(n), fmt_inits(fields))
            }
        }
        Expr::Field(a, f) => format!("{}.{}", fmt_atom(a), f),
        Expr::With(a, ups, _) => format!("{} with {{ {} }}", fmt_atom(a), fmt_inits(ups)),
        Expr::Match(s, arms) => {
            let a: Vec<String> = arms
                .iter()
                .map(|arm| format!("{} => {}", fmt_pattern(&arm.pat), fmt_expr(&arm.body)))
                .collect();
            format!("match {} {{ {} }}", fmt_expr(s), a.join(", "))
        }
        Expr::VarDecl(n, _, v, rest) => format!("var {} = {} {}", n, fmt_expr(v), fmt_expr(rest)),
        Expr::Assign(n, v, rest, _) => format!("{} = {} {}", n, fmt_expr(v), fmt_expr(rest)),
        Expr::Seq(a, b) => format!("{} {}", fmt_expr(a), fmt_expr(b)),
        Expr::While(w) => format!("while {} {{ ... }}", fmt_expr(&w.cond)),
        Expr::Unit => String::new(),
    }
}

fn fmt_inits(fields: &[(String, Expr)]) -> String {
    let v: Vec<String> = fields.iter().map(|(f, e)| format!("{}: {}", f, fmt_expr(e))).collect();
    v.join(", ")
}

pub fn fmt_pattern(p: &Pattern) -> String {
    match p {
        Pattern::Wildcard => "_".into(),
        Pattern::Variant(n, binds) => {
            let n = bare_name(n);
            if binds.is_empty() {
                n.to_string()
            } else {
                let b: Vec<String> = binds
                    .iter()
                    .map(|(f, b)| if f == b { f.clone() } else { format!("{}: {}", f, b) })
                    .collect();
                format!("{} {{ {} }}", n, b.join(", "))
            }
        }
    }
}

fn fmt_atom(e: &Expr) -> String {
    match e {
        Expr::Int(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Var(_)
        | Expr::Call(..)
        | Expr::Field(..)
        | Expr::Index(..)
        | Expr::ArrayLit(..) => fmt_expr(e),
        _ => format!("({})", fmt_expr(e)),
    }
}

/// The parts of a condition joined by `and`.
pub fn conjuncts(e: &Expr) -> Vec<&Expr> {
    match e {
        Expr::Binary(BinOp::And, a, b) => {
            let mut v = conjuncts(a);
            v.extend(conjuncts(b));
            v
        }
        _ => vec![e],
    }
}

/// If `e` reads `self.field == name` (either way round), the field and name.
pub fn field_equation(e: &Expr) -> Option<(&str, &str)> {
    if let Expr::Binary(BinOp::Eq, l, r) = e {
        for (fe, ve) in [(l, r), (r, l)] {
            if let (Expr::Field(obj, f), Expr::Var(name)) = (&**fe, &**ve) {
                if matches!(&**obj, Expr::Var(s) if s == "self") {
                    return Some((f.as_str(), name.as_str()));
                }
            }
        }
    }
    None
}

/// Replace names in a size expression or a type's condition.
pub fn subst_expr(e: &Expr, map: &HashMap<String, Expr>) -> Expr {
    match e {
        Expr::Var(n) => map.get(n).cloned().unwrap_or_else(|| e.clone()),
        Expr::Field(a, f) => Expr::Field(Box::new(subst_expr(a, map)), f.clone()),
        Expr::Index(a, i, l) => {
            Expr::Index(Box::new(subst_expr(a, map)), Box::new(subst_expr(i, map)), *l)
        }
        Expr::Call(n, args, l) => {
            Expr::Call(n.clone(), args.iter().map(|a| subst_expr(a, map)).collect(), *l)
        }
        Expr::Quant(fa, v, lo, hi, body) => Expr::Quant(
            *fa,
            v.clone(),
            Box::new(subst_expr(lo, map)),
            Box::new(subst_expr(hi, map)),
            Box::new(subst_expr(body, map)),
        ),
        Expr::Unary(op, a) => Expr::Unary(*op, Box::new(subst_expr(a, map))),
        Expr::Binary(op, a, b) => {
            Expr::Binary(*op, Box::new(subst_expr(a, map)), Box::new(subst_expr(b, map)))
        }
        _ => e.clone(),
    }
}

/// Replace names in the size expressions of a type.
pub fn subst_ty(t: &Ty, map: &HashMap<String, Expr>) -> Ty {
    match t {
        Ty::Array(e, s) => Ty::Array(
            Box::new(subst_ty(e, map)),
            s.as_ref().map(|x| Box::new(subst_expr(x, map))),
        ),
        Ty::App(n, args) => Ty::App(n.clone(), args.iter().map(|a| subst_expr(a, map)).collect()),
        Ty::Inst(n, targs, sizes) => Ty::Inst(
            n.clone(),
            targs.iter().map(|a| subst_ty(a, map)).collect(),
            sizes.iter().map(|a| subst_expr(a, map)).collect(),
        ),
        _ => t.clone(),
    }
}
