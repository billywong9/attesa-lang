//! Lexer: turns source text into tokens.

#[derive(Debug, Clone, PartialEq)]
pub enum Tok {
    Ident(String),
    Int(i128),
    Float(f64),
    Str(String),
    Sym(&'static str),
    Eof,
}

#[derive(Debug, Clone)]
pub struct Token {
    pub tok: Tok,
    pub line: usize,
    pub start: usize,
    pub end: usize,
}

// Longer symbols first, so "==" is not read as "=" "=".
const SYMS: [&str; 25] = [
    "->", "=>", "==", "!=", "<=", ">=", "..", "(", ")", "{", "}", "[", "]", ",", ":", ".", "=", "<",
    ">", "+", "-", "*", "/", "%", "|",
];

pub fn lex(src: &str) -> Result<Vec<Token>, (usize, String)> {
    let b = src.as_bytes();
    let mut i = 0;
    let mut line = 1;
    let mut out = Vec::new();
    while i < b.len() {
        let c = b[i] as char;
        if c == '\n' {
            line += 1;
            i += 1;
            continue;
        }
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c == '/' && i + 1 < b.len() && b[i + 1] == b'/' {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        let start = i;
        if c.is_ascii_alphabetic() || c == '_' {
            while i < b.len() && ((b[i] as char).is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            out.push(Token { tok: Tok::Ident(src[start..i].to_string()), line, start, end: i });
            continue;
        }
        if c.is_ascii_digit() {
            while i < b.len() && ((b[i] as char).is_ascii_digit() || b[i] == b'_') {
                i += 1;
            }
            // A '.' followed by a digit continues the number as a float.
            if i + 1 < b.len() && b[i] == b'.' && (b[i + 1] as char).is_ascii_digit() {
                i += 1;
                while i < b.len() && ((b[i] as char).is_ascii_digit() || b[i] == b'_') {
                    i += 1;
                }
                let text: String = src[start..i].chars().filter(|c| *c != '_').collect();
                let x = text
                    .parse::<f64>()
                    .map_err(|_| (line, format!("invalid number: {}", text)))?;
                out.push(Token { tok: Tok::Float(x), line, start, end: i });
                continue;
            }
            let text: String = src[start..i].chars().filter(|c| *c != '_').collect();
            let n = text
                .parse::<i128>()
                .map_err(|_| (line, format!("integer literal too large: {}", text)))?;
            out.push(Token { tok: Tok::Int(n), line, start, end: i });
            continue;
        }
        if c == '"' {
            let line0 = line;
            i += 1;
            let s0 = i;
            while i < b.len() && b[i] != b'"' {
                if b[i] == b'\n' {
                    line += 1;
                }
                i += 1;
            }
            if i >= b.len() {
                return Err((line0, "unterminated string".into()));
            }
            out.push(Token { tok: Tok::Str(src[s0..i].to_string()), line: line0, start, end: i + 1 });
            i += 1;
            continue;
        }
        let mut matched = false;
        if src.is_char_boundary(i) {
            for s in SYMS.iter() {
                if src[i..].starts_with(s) {
                    out.push(Token { tok: Tok::Sym(s), line, start, end: i + s.len() });
                    i += s.len();
                    matched = true;
                    break;
                }
            }
        }
        if !matched {
            return Err((line, format!("unexpected character at byte {}", i)));
        }
    }
    out.push(Token { tok: Tok::Eof, line, start: b.len(), end: b.len() });
    Ok(out)
}
