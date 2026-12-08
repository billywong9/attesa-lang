//! Recursive-descent parser for the prototype subset of Attesa.

use crate::ast::*;
use crate::lexer::{Tok, Token};

pub type PResult<T> = Result<T, (usize, String)>;

const CLAUSES: [&str; 6] = ["intent", "effects", "requires", "ensures", "decreases", "examples"];
const ITEM_WORDS: [&str; 6] = ["fn", "type", "pub", "extern", "spec", "impl"];

pub struct Parser<'a> {
    src: &'a str,
    toks: Vec<Token>,
    pos: usize,
    /// Set while parsing an `if` condition or a `match` subject, where a
    /// `{` after a capitalised name starts a block, not a record literal.
    no_lit: bool,
}

fn capitalised(s: &str) -> bool {
    s.chars().next().map(|c| c.is_ascii_uppercase()).unwrap_or(false)
}

impl<'a> Parser<'a> {
    pub fn new(src: &'a str, toks: Vec<Token>) -> Self {
        Parser { src, toks, pos: 0, no_lit: false }
    }

    fn peek(&self) -> &Tok {
        &self.toks[self.pos].tok
    }

    fn peek_at(&self, n: usize) -> &Tok {
        let i = (self.pos + n).min(self.toks.len() - 1);
        &self.toks[i].tok
    }

    fn line(&self) -> usize {
        self.toks[self.pos].line
    }

    fn next(&mut self) -> Token {
        let t = self.toks[self.pos].clone();
        if self.pos < self.toks.len() - 1 {
            self.pos += 1;
        }
        t
    }

    fn is_sym(&self, s: &str) -> bool {
        matches!(self.peek(), Tok::Sym(x) if *x == s)
    }

    fn is_kw(&self, s: &str) -> bool {
        matches!(self.peek(), Tok::Ident(x) if x == s)
    }

    fn eat_sym(&mut self, s: &str) -> bool {
        if self.is_sym(s) {
            self.next();
            true
        } else {
            false
        }
    }

    fn eat_kw(&mut self, s: &str) -> bool {
        if self.is_kw(s) {
            self.next();
            true
        } else {
            false
        }
    }

    fn describe(&self) -> String {
        match self.peek() {
            Tok::Ident(s) => format!("'{}'", s),
            Tok::Int(n) => format!("'{}'", n),
            Tok::Float(x) => format!("'{:?}'", x),
            Tok::Str(_) => "a string".into(),
            Tok::Sym(s) => format!("'{}'", s),
            Tok::Eof => "end of file".into(),
        }
    }

    fn err<T>(&self, msg: String) -> PResult<T> {
        Err((self.line(), msg))
    }

    fn expect_sym(&mut self, s: &str) -> PResult<()> {
        if self.eat_sym(s) {
            Ok(())
        } else {
            self.err(format!("expected '{}', found {}", s, self.describe()))
        }
    }

    fn ident(&mut self) -> PResult<String> {
        match self.peek().clone() {
            Tok::Ident(s) => {
                self.next();
                Ok(s)
            }
            _ => self.err(format!("expected a name, found {}", self.describe())),
        }
    }

    /// True when the next tokens begin a contract clause such as `requires:`.
    fn at_clause(&self) -> bool {
        let is_clause_word = matches!(self.peek(), Tok::Ident(k) if CLAUSES.contains(&k.as_str()));
        if !is_clause_word {
            return false;
        }
        match self.peek_at(1) {
            Tok::Sym(":") => true,
            Tok::Sym("(") => matches!(self.peek_at(2), Tok::Ident(w) if w == "checked"),
            _ => false,
        }
    }

    fn starts_expr(&self) -> bool {
        match self.peek() {
            Tok::Int(_) | Tok::Float(_) => true,
            Tok::Ident(k) => !ITEM_WORDS.contains(&k.as_str()),
            Tok::Sym("(") | Tok::Sym("-") | Tok::Sym("[") => true,
            _ => false,
        }
    }

    pub fn module(&mut self) -> PResult<Module> {
        let mut m = Module { name: "main".into(), level: Level::Proven, types: vec![], fns: vec![] };
        if self.eat_kw("module") {
            let mut name = self.ident()?;
            while self.eat_sym(".") {
                name.push('.');
                name.push_str(&self.ident()?);
            }
            m.name = name;
        }
        if self.is_kw("level") && matches!(self.peek_at(1), Tok::Sym(":")) {
            self.next();
            self.next();
            let l = self.ident()?;
            m.level = match l.as_str() {
                "strict" => Level::Strict,
                "proven" => Level::Proven,
                "checked" => Level::Checked,
                _ => {
                    return self
                        .err(format!("unknown level '{}': use strict, proven or checked", l))
                }
            };
        }
        loop {
            if matches!(self.peek(), Tok::Eof) {
                break;
            }
            if self.is_kw("type") {
                m.types.push(self.type_def()?);
            } else if self.is_kw("impl") {
                m.fns.push(self.impl_def()?);
            } else if self.is_kw("pub")
                || self.is_kw("extern")
                || self.is_kw("spec")
                || self.is_kw("fn")
            {
                m.fns.push(self.fn_def()?);
            } else {
                return self.err(format!("expected 'type' or 'fn', found {}", self.describe()));
            }
        }
        Ok(m)
    }

    fn ty(&mut self) -> PResult<Ty> {
        let n = self.ident()?;
        Ok(match n.as_str() {
            "Int" => Ty::Int,
            "Bool" => Ty::Bool,
            "F64" => Ty::Float,
            "Array" => {
                self.expect_sym("<")?;
                let elem = self.ty()?;
                // A size is arithmetic only, so '>' always closes the list.
                let size = if self.eat_sym(",") { Some(Box::new(self.add()?)) } else { None };
                self.expect_sym(">")?;
                Ty::Array(Box::new(elem), size)
            }
            _ => {
                if self.eat_sym("<") {
                    // Type arguments start with a capital letter and come
                    // first; size arguments are arithmetic and follow them.
                    let mut targs = vec![];
                    let mut args = vec![];
                    while !self.is_sym(">") {
                        if matches!(self.peek(), Tok::Ident(a) if capitalised(a)) {
                            if !args.is_empty() {
                                return self
                                    .err("type arguments come before size arguments".into());
                            }
                            targs.push(self.ty()?);
                        } else {
                            args.push(self.add()?);
                        }
                        if !self.eat_sym(",") {
                            break;
                        }
                    }
                    self.expect_sym(">")?;
                    if targs.is_empty() {
                        Ty::App(n, args)
                    } else {
                        Ty::Inst(n, targs, args)
                    }
                } else {
                    Ty::Named(n)
                }
            }
        })
    }

    /// `<T, n: Size>` after a type or function name, if present: the type
    /// parameters, then the size parameters.
    fn generic_params(&mut self) -> PResult<(Vec<String>, Vec<String>)> {
        let mut types = vec![];
        let mut sizes = vec![];
        if self.eat_sym("<") {
            while !self.is_sym(">") {
                let n = self.ident()?;
                if self.eat_sym(":") {
                    let kind = self.ident()?;
                    if kind != "Size" {
                        return self.err(format!(
                            "a parameter is a type, written 'T', or a size, written 'n: Size'; found '{}'",
                            kind
                        ));
                    }
                    if capitalised(&n) {
                        return self.err(format!(
                            "size parameters start with a small letter: '{}'",
                            n
                        ));
                    }
                    sizes.push(n);
                } else {
                    if !capitalised(&n) {
                        return self.err(format!(
                            "type parameters start with a capital letter: '{}' (a size is written '{}: Size')",
                            n, n
                        ));
                    }
                    if !sizes.is_empty() {
                        return self.err("type parameters come before size parameters".into());
                    }
                    if types.contains(&n) {
                        return self.err(format!("type parameter '{}' is declared twice", n));
                    }
                    types.push(n);
                }
                if !self.eat_sym(",") {
                    break;
                }
            }
            self.expect_sym(">")?;
        }
        Ok((types, sizes))
    }

    /// True when the tokens ahead read `name[...][...] =`.
    fn index_assign_ahead(&self) -> bool {
        let mut i = 1;
        let mut seen = false;
        while matches!(self.peek_at(i), Tok::Sym("[")) {
            let mut depth = 0;
            loop {
                match self.peek_at(i) {
                    Tok::Sym("[") => depth += 1,
                    Tok::Sym("]") => depth -= 1,
                    Tok::Eof => return false,
                    _ => {}
                }
                i += 1;
                if depth == 0 {
                    break;
                }
            }
            seen = true;
        }
        seen && matches!(self.peek_at(i), Tok::Sym("="))
    }

    /// Field declarations, after the opening '{' has been consumed.
    fn field_decls(&mut self) -> PResult<Vec<(String, Ty)>> {
        let mut out = vec![];
        while !self.is_sym("}") {
            let f = self.ident()?;
            self.expect_sym(":")?;
            let t = self.ty()?;
            out.push((f, t));
            if !self.eat_sym(",") {
                break;
            }
        }
        self.expect_sym("}")?;
        if out.is_empty() {
            return self.err("a record or variant needs at least one field".into());
        }
        Ok(out)
    }

    fn type_def(&mut self) -> PResult<TypeDef> {
        let line = self.line();
        self.next(); // 'type'
        let name = self.ident()?;
        if !capitalised(&name) {
            return self.err(format!("type names start with a capital letter: '{}'", name));
        }
        let (tparams, params) = self.generic_params()?;
        self.expect_sym("=")?;
        let starts_sum = self.is_sym("|")
            || (matches!(self.peek(), Tok::Ident(_)) && matches!(self.peek_at(1), Tok::Sym("|")));
        let kind = if self.eat_sym("{") {
            TypeKind::Record(self.field_decls()?)
        } else if starts_sum {
            self.eat_sym("|");
            let mut variants = vec![];
            loop {
                let vline = self.line();
                let vname = self.ident()?;
                if !capitalised(&vname) {
                    return self
                        .err(format!("variant names start with a capital letter: '{}'", vname));
                }
                let fields = if self.is_sym("{") && self.line() == vline {
                    self.next();
                    self.field_decls()?
                } else {
                    vec![]
                };
                variants.push(Variant { name: vname, fields });
                if !self.eat_sym("|") {
                    break;
                }
            }
            TypeKind::Sum(variants)
        } else {
            TypeKind::Alias(self.ty()?)
        };
        let pred = if self.eat_kw("where") {
            if matches!(kind, TypeKind::Sum(_)) {
                return self.err("a 'where' condition is not supported on a sum type".into());
            }
            Some(self.expr()?)
        } else {
            None
        };
        let allowed = match &kind {
            TypeKind::Alias(_) => pred.is_none(),
            TypeKind::Record(_) => true,
            TypeKind::Sum(_) => false,
        };
        if !params.is_empty() && !allowed {
            return self.err(
                "size parameters are supported on a record, or on an alias with no 'where' condition"
                    .into(),
            );
        }
        if !tparams.is_empty() && matches!(kind, TypeKind::Alias(_)) {
            return self.err("type parameters are supported on a record or a sum type".into());
        }
        Ok(TypeDef { name, params, tparams, kind, pred, line })
    }

    /// `field: value` pairs, after the opening '{' has been consumed.
    fn inits(&mut self) -> PResult<Vec<(String, Expr)>> {
        let saved = self.no_lit;
        self.no_lit = false;
        let mut out = vec![];
        while !self.is_sym("}") {
            let f = self.ident()?;
            self.expect_sym(":")?;
            let v = self.expr()?;
            out.push((f, v));
            if !self.eat_sym(",") {
                break;
            }
        }
        self.expect_sym("}")?;
        self.no_lit = saved;
        Ok(out)
    }

    fn pattern(&mut self) -> PResult<Pattern> {
        let name = self.ident()?;
        if name == "_" {
            return Ok(Pattern::Wildcard);
        }
        let mut binds = vec![];
        if self.eat_sym("{") {
            while !self.is_sym("}") {
                let f = self.ident()?;
                let b = if self.eat_sym(":") { self.ident()? } else { f.clone() };
                binds.push((f, b));
                if !self.eat_sym(",") {
                    break;
                }
            }
            self.expect_sym("}")?;
        }
        Ok(Pattern::Variant(name, binds))
    }

    fn postfix(&mut self) -> PResult<Expr> {
        let mut e = self.primary()?;
        loop {
            if self.is_sym(".") {
                self.next();
                let f = self.ident()?;
                e = Expr::Field(Box::new(e), f);
            } else if self.is_sym("[") && self.line() == self.toks[self.pos - 1].line {
                // An index's '[' sits on the same line as what it indexes, so
                // an array literal on the next line is not swallowed.
                let line = self.line();
                self.next();
                let saved = self.no_lit;
                self.no_lit = false;
                let i = self.expr()?;
                self.no_lit = saved;
                self.expect_sym("]")?;
                e = Expr::Index(Box::new(e), Box::new(i), line);
            } else if self.is_kw("with") && matches!(self.peek_at(1), Tok::Sym("{")) {
                let line = self.line();
                self.next();
                self.next();
                let ups = self.inits()?;
                e = Expr::With(Box::new(e), ups, line);
            } else {
                return Ok(e);
            }
        }
    }

    fn clause(&mut self, checked: bool) -> PResult<Clause> {
        let line = self.line();
        let start = self.toks[self.pos].start;
        let expr = self.expr()?;
        let end = self.toks[self.pos - 1].end;
        let text = self.src[start..end].split_whitespace().collect::<Vec<_>>().join(" ");
        Ok(Clause { expr, checked, text, line })
    }

    fn effects(&mut self) -> PResult<Vec<String>> {
        if self.eat_kw("none") {
            return Ok(vec![]);
        }
        self.expect_sym("[")?;
        let mut out = vec![];
        while !self.is_sym("]") {
            let start = self.toks[self.pos].start;
            self.ident()?;
            while self.eat_sym(".") {
                self.ident()?;
            }
            if self.eat_sym("(") {
                let mut depth = 1;
                while depth > 0 {
                    match self.peek() {
                        Tok::Sym("(") => depth += 1,
                        Tok::Sym(")") => depth -= 1,
                        Tok::Eof => return self.err("unclosed '(' in effect".into()),
                        _ => {}
                    }
                    self.next();
                }
            }
            let end = self.toks[self.pos - 1].end;
            let text: String = self.src[start..end].split_whitespace().collect();
            out.push(text);
            if !self.eat_sym(",") {
                break;
            }
        }
        self.expect_sym("]")?;
        Ok(out)
    }

    /// `impl Add for Vector { fn add(...) ... }`: defines an operator.
    fn impl_def(&mut self) -> PResult<FnDef> {
        self.next(); // 'impl'
        let tr = self.ident()?;
        let method = match tr.as_str() {
            "Add" => "add",
            "Sub" => "sub",
            "Mul" => "mul",
            "Div" => "div",
            "Neg" => "neg",
            _ => {
                return self.err(format!(
                    "unknown trait '{}': the operator traits are Add, Sub, Mul, Div and Neg",
                    tr
                ))
            }
        };
        if !self.eat_kw("for") {
            return self.err(format!("expected 'for' after impl {}", tr));
        }
        let for_ty = self.ty()?;
        self.expect_sym("{")?;
        let mut f = self.fn_def()?;
        self.expect_sym("}")?;
        if f.name != method {
            return Err((
                f.line,
                format!("impl {} must define a function named '{}', found '{}'", tr, method, f.name),
            ));
        }
        let heads: Vec<String> = f
            .params
            .iter()
            .map(|(_, t)| match t {
                Ty::Named(n) | Ty::App(n, _) => n.clone(),
                other => ty_name(other),
            })
            .collect();
        f.name = format!("{}<{}>", method, heads.join(","));
        f.op = Some((tr, for_ty));
        Ok(f)
    }

    fn fn_def(&mut self) -> PResult<FnDef> {
        let line = self.line();
        let is_pub = self.eat_kw("pub");
        let is_extern = self.eat_kw("extern");
        let is_spec = self.eat_kw("spec");
        if is_extern && is_spec {
            return self.err("a function cannot be both extern and spec".into());
        }
        if !self.eat_kw("fn") {
            return self.err(format!("expected 'fn', found {}", self.describe()));
        }
        let name = self.ident()?;
        let (type_params, size_params) = self.generic_params()?;
        self.expect_sym("(")?;
        let mut params = vec![];
        while !self.is_sym(")") {
            let p = self.ident()?;
            self.expect_sym(":")?;
            let t = self.ty()?;
            params.push((p, t));
            if !self.eat_sym(",") {
                break;
            }
        }
        self.expect_sym(")")?;
        self.expect_sym("->")?;
        let ret = self.ty()?;

        let mut f = FnDef {
            name,
            size_params,
            type_params,
            params,
            ret,
            intent: None,
            effects: vec![],
            requires: vec![],
            ensures: vec![],
            decreases: None,
            examples: vec![],
            body: None,
            is_extern,
            is_pub,
            is_spec,
            op: None,
            line,
        };

        while self.at_clause() {
            let kw = self.ident()?;
            let mut checked = false;
            if self.eat_sym("(") {
                self.ident()?; // 'checked', guaranteed by at_clause
                self.expect_sym(")")?;
                checked = true;
            }
            self.expect_sym(":")?;
            if checked && kw != "ensures" {
                return self.err(format!("'(checked)' is only allowed on ensures, not {}", kw));
            }
            match kw.as_str() {
                "intent" => match self.next().tok {
                    Tok::Str(s) => f.intent = Some(s),
                    _ => return self.err("intent must be a string in double quotes".into()),
                },
                "effects" => f.effects = self.effects()?,
                "requires" => f.requires.push(self.clause(false)?),
                "ensures" => f.ensures.push(self.clause(checked)?),
                "decreases" => f.decreases = Some(self.expr()?),
                "examples" => {
                    while self.starts_expr() && !self.at_clause() {
                        f.examples.push(self.clause(false)?);
                    }
                }
                _ => unreachable!(),
            }
        }

        if self.is_sym("{") {
            if is_extern {
                return self.err("an extern function cannot have a body".into());
            }
            f.body = Some(self.block()?);
        } else if !is_extern {
            return self.err(format!("expected '{{' to start the body of '{}', found {}", f.name, self.describe()));
        }
        Ok(f)
    }

    fn block(&mut self) -> PResult<Expr> {
        self.expect_sym("{")?;
        let saved = self.no_lit;
        self.no_lit = false;
        let e = self.block_body()?;
        self.no_lit = saved;
        self.expect_sym("}")?;
        Ok(e)
    }

    /// An expression in a position where '{' must start a block.
    fn subject(&mut self) -> PResult<Expr> {
        let saved = self.no_lit;
        self.no_lit = true;
        let e = self.expr();
        self.no_lit = saved;
        e
    }

    /// The inside of a block: statements, then an optional final value.
    fn block_body(&mut self) -> PResult<Expr> {
        if self.is_sym("}") {
            return Ok(Expr::Unit);
        }
        if self.is_kw("let") || self.is_kw("var") {
            let mutable = self.is_kw("var");
            self.next();
            let name = self.ident()?;
            let ty = if self.eat_sym(":") { Some(self.ty()?) } else { None };
            self.expect_sym("=")?;
            let v = self.expr()?;
            let rest = self.block_body()?;
            return Ok(if mutable {
                Expr::VarDecl(name, ty, Box::new(v), Box::new(rest))
            } else {
                Expr::Let(name, ty, Box::new(v), Box::new(rest))
            });
        }
        if let Tok::Ident(name) = self.peek().clone() {
            if matches!(self.peek_at(1), Tok::Sym("=")) {
                let line = self.line();
                self.next();
                self.next();
                let v = self.expr()?;
                let rest = self.block_body()?;
                return Ok(Expr::Assign(name, Box::new(v), Box::new(rest), line));
            }
            if self.index_assign_ahead() {
                let line = self.line();
                self.next();
                let mut idxs = vec![];
                while self.eat_sym("[") {
                    idxs.push(self.expr()?);
                    self.expect_sym("]")?;
                }
                self.expect_sym("=")?;
                let v = self.expr()?;
                let rest = self.block_body()?;
                return Ok(Expr::AssignIndex(name, idxs, Box::new(v), Box::new(rest), line));
            }
        }
        let e = self.expr()?;
        if self.is_sym("}") {
            Ok(e)
        } else {
            let rest = self.block_body()?;
            Ok(Expr::Seq(Box::new(e), Box::new(rest)))
        }
    }

    pub fn expr(&mut self) -> PResult<Expr> {
        let l = self.or()?;
        if self.eat_kw("implies") {
            let r = self.expr()?;
            return Ok(Expr::Binary(BinOp::Implies, Box::new(l), Box::new(r)));
        }
        Ok(l)
    }

    fn or(&mut self) -> PResult<Expr> {
        let mut l = self.and()?;
        while self.eat_kw("or") {
            let r = self.and()?;
            l = Expr::Binary(BinOp::Or, Box::new(l), Box::new(r));
        }
        Ok(l)
    }

    fn and(&mut self) -> PResult<Expr> {
        let mut l = self.not()?;
        while self.eat_kw("and") {
            let r = self.not()?;
            l = Expr::Binary(BinOp::And, Box::new(l), Box::new(r));
        }
        Ok(l)
    }

    fn not(&mut self) -> PResult<Expr> {
        if self.eat_kw("not") {
            let e = self.not()?;
            return Ok(Expr::Unary(UnOp::Not, Box::new(e)));
        }
        self.cmp()
    }

    fn cmp(&mut self) -> PResult<Expr> {
        let l = self.add()?;
        let op = match self.peek() {
            Tok::Sym("==") => BinOp::Eq,
            Tok::Sym("!=") => BinOp::Ne,
            Tok::Sym("<=") => BinOp::Le,
            Tok::Sym(">=") => BinOp::Ge,
            Tok::Sym("<") => BinOp::Lt,
            Tok::Sym(">") => BinOp::Gt,
            _ => return Ok(l),
        };
        self.next();
        let r = self.add()?;
        Ok(Expr::Binary(op, Box::new(l), Box::new(r)))
    }

    fn add(&mut self) -> PResult<Expr> {
        let mut l = self.mul()?;
        loop {
            let op = match self.peek() {
                Tok::Sym("+") => BinOp::Add,
                Tok::Sym("-") => BinOp::Sub,
                _ => return Ok(l),
            };
            self.next();
            let r = self.mul()?;
            l = Expr::Binary(op, Box::new(l), Box::new(r));
        }
    }

    fn mul(&mut self) -> PResult<Expr> {
        let mut l = self.unary()?;
        loop {
            let op = match self.peek() {
                Tok::Sym("*") => BinOp::Mul,
                Tok::Sym("/") => BinOp::Div,
                Tok::Sym("%") => BinOp::Mod,
                _ => return Ok(l),
            };
            self.next();
            let r = self.unary()?;
            l = Expr::Binary(op, Box::new(l), Box::new(r));
        }
    }

    fn unary(&mut self) -> PResult<Expr> {
        if self.eat_sym("-") {
            let e = self.unary()?;
            return Ok(Expr::Unary(UnOp::Neg, Box::new(e)));
        }
        self.postfix()
    }

    fn primary(&mut self) -> PResult<Expr> {
        match self.peek().clone() {
            Tok::Int(n) => {
                self.next();
                Ok(Expr::Int(n))
            }
            Tok::Float(x) => {
                self.next();
                Ok(Expr::Float(x))
            }
            Tok::Sym("[") => {
                let line = self.line();
                self.next();
                let saved = self.no_lit;
                self.no_lit = false;
                let mut items = vec![];
                while !self.is_sym("]") {
                    items.push(self.expr()?);
                    if !self.eat_sym(",") {
                        break;
                    }
                }
                self.no_lit = saved;
                self.expect_sym("]")?;
                Ok(Expr::ArrayLit(items, line))
            }
            Tok::Sym("(") => {
                self.next();
                let saved = self.no_lit;
                self.no_lit = false;
                let e = self.expr()?;
                self.no_lit = saved;
                self.expect_sym(")")?;
                Ok(e)
            }
            Tok::Sym("{") => self.block(),
            Tok::Ident(id) => match id.as_str() {
                "true" => {
                    self.next();
                    Ok(Expr::Bool(true))
                }
                "false" => {
                    self.next();
                    Ok(Expr::Bool(false))
                }
                "if" => {
                    self.next();
                    let c = self.subject()?;
                    let t = self.block()?;
                    let e = if self.eat_kw("else") {
                        if self.is_kw("if") {
                            self.primary()?
                        } else {
                            self.block()?
                        }
                    } else {
                        Expr::Unit
                    };
                    Ok(Expr::If(Box::new(c), Box::new(t), Box::new(e)))
                }
                "while" => {
                    let line = self.line();
                    self.next();
                    let cond = self.subject()?;
                    let mut invariants = vec![];
                    let mut decreases = None;
                    loop {
                        let colon = matches!(self.peek_at(1), Tok::Sym(":"));
                        if self.is_kw("invariant") && colon {
                            self.next();
                            self.next();
                            invariants.push(self.clause(false)?);
                        } else if self.is_kw("decreases") && colon {
                            self.next();
                            self.next();
                            decreases = Some(self.expr()?);
                        } else {
                            break;
                        }
                    }
                    let body = self.block()?;
                    Ok(Expr::While(Box::new(WhileLoop { cond, invariants, decreases, body, line })))
                }
                "forall" | "exists"
                    if matches!(self.peek_at(1), Tok::Ident(_))
                        && matches!(self.peek_at(2), Tok::Ident(k) if k == "in") =>
                {
                    self.next();
                    let var = self.ident()?;
                    self.next(); // 'in'
                    let lo = self.add()?;
                    self.expect_sym("..")?;
                    let hi = self.add()?;
                    self.expect_sym(":")?;
                    let body = self.expr()?;
                    Ok(Expr::Quant(id == "forall", var, Box::new(lo), Box::new(hi), Box::new(body)))
                }
                "match" => {
                    self.next();
                    let subject = self.subject()?;
                    self.expect_sym("{")?;
                    let saved = self.no_lit;
                    self.no_lit = false;
                    let mut arms = vec![];
                    while !self.is_sym("}") {
                        let pat = self.pattern()?;
                        self.expect_sym("=>")?;
                        let body = self.expr()?;
                        arms.push(Arm { pat, body });
                        if !self.eat_sym(",") {
                            break;
                        }
                    }
                    self.no_lit = saved;
                    self.expect_sym("}")?;
                    Ok(Expr::Match(Box::new(subject), arms))
                }
                _ => {
                    let t = self.next();
                    // A record literal's '{' and a call's '(' must sit on the same
                    // line as the name, so a block or a parenthesised expression on
                    // the next line is not swallowed.
                    if capitalised(&id) && self.is_sym("{") && !self.no_lit && self.line() == t.line
                    {
                        self.next();
                        let fields = self.inits()?;
                        Ok(Expr::Record(id, fields, t.line))
                    } else if self.is_sym("(") && self.line() == t.line {
                        self.next();
                        let mut args = vec![];
                        while !self.is_sym(")") {
                            args.push(self.expr()?);
                            if !self.eat_sym(",") {
                                break;
                            }
                        }
                        self.expect_sym(")")?;
                        Ok(Expr::Call(id, args, t.line))
                    } else {
                        Ok(Expr::Var(id))
                    }
                }
            },
            _ => self.err(format!("expected an expression, found {}", self.describe())),
        }
    }
}
