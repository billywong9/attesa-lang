//! Syntax tree for the Attesa subset the prototype understands.

#[derive(Debug, Clone, PartialEq)]
pub enum Ty {
    Int,
    Bool,
    Named(String),
    /// The type of a statement: a loop, an assignment, an `if` with no value.
    Unit,
}

pub fn ty_name(t: &Ty) -> String {
    match t {
        Ty::Int => "Int".into(),
        Ty::Bool => "Bool".into(),
        Ty::Named(n) => n.clone(),
        Ty::Unit => "no value".into(),
    }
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

#[derive(Debug, Clone)]
pub enum Expr {
    Int(i128),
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
}

#[derive(Debug, Clone)]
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
        Expr::Int(_) | Expr::Bool(_) | Expr::Var(_) | Expr::Unit => {}
        Expr::Unary(_, a) | Expr::Field(a, _) => walk(a, f),
        Expr::Binary(_, a, b) | Expr::Seq(a, b) => {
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

/// Names assigned anywhere inside an expression.
pub fn assigned(e: &Expr) -> Vec<String> {
    let mut out = vec![];
    walk(e, &mut |x| {
        if let Expr::Assign(n, _, _, _) = x {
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

#[derive(Debug, Clone)]
pub enum Pattern {
    Wildcard,
    /// Variant name, then (field, name it is bound to) pairs.
    Variant(String, Vec<(String, String)>),
}

#[derive(Debug, Clone)]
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
    pub kind: TypeKind,
    pub pred: Option<Expr>,
    pub line: usize,
}

/// One contract clause, with its source text kept for diagnostics.
#[derive(Debug, Clone)]
pub struct Clause {
    pub expr: Expr,
    pub checked: bool,
    pub text: String,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct FnDef {
    pub name: String,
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
        Expr::Bool(b) => b.to_string(),
        Expr::Var(n) => n.clone(),
        Expr::Unary(UnOp::Neg, a) => format!("-{}", fmt_atom(a)),
        Expr::Unary(UnOp::Not, a) => format!("not {}", fmt_atom(a)),
        Expr::Binary(op, a, b) => format!("{} {} {}", fmt_atom(a), op_text(*op), fmt_atom(b)),
        Expr::Call(n, args, _) => {
            let a: Vec<String> = args.iter().map(fmt_expr).collect();
            format!("{}({})", n, a.join(", "))
        }
        Expr::If(c, t, el) => {
            format!("if {} {{ {} }} else {{ {} }}", fmt_expr(c), fmt_expr(t), fmt_expr(el))
        }
        Expr::Let(n, _, v, rest) => format!("let {} = {} {}", n, fmt_expr(v), fmt_expr(rest)),
        Expr::Record(n, fields, _) => {
            if fields.is_empty() {
                n.clone()
            } else {
                format!("{} {{ {} }}", n, fmt_inits(fields))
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
            if binds.is_empty() {
                n.clone()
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
        Expr::Int(_) | Expr::Bool(_) | Expr::Var(_) | Expr::Call(..) | Expr::Field(..) => {
            fmt_expr(e)
        }
        _ => format!("({})", fmt_expr(e)),
    }
}
