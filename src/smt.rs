//! Talking to the Z3 solver: run a script, read back s-expressions.

use std::io::Write;
use std::process::{Command, Stdio};

#[derive(Debug, Clone)]
pub enum S {
    A(String),
    L(Vec<S>),
}

pub fn parse_all(s: &str) -> Vec<S> {
    let b: Vec<char> = s.chars().collect();
    let mut i = 0;
    let mut out = vec![];
    loop {
        while i < b.len() && b[i].is_whitespace() {
            i += 1;
        }
        if i >= b.len() {
            break;
        }
        out.push(parse_one(&b, &mut i));
    }
    out
}

fn parse_one(b: &[char], i: &mut usize) -> S {
    if b[*i] == '(' {
        *i += 1;
        let mut v = vec![];
        loop {
            while *i < b.len() && b[*i].is_whitespace() {
                *i += 1;
            }
            if *i >= b.len() {
                break;
            }
            if b[*i] == ')' {
                *i += 1;
                break;
            }
            v.push(parse_one(b, i));
        }
        S::L(v)
    } else if b[*i] == '"' {
        let start = *i;
        *i += 1;
        while *i < b.len() && b[*i] != '"' {
            *i += 1;
        }
        *i = (*i + 1).min(b.len());
        S::A(b[start..*i].iter().collect())
    } else if b[*i] == ')' {
        *i += 1;
        S::A(")".into())
    } else {
        let start = *i;
        while *i < b.len() && !b[*i].is_whitespace() && b[*i] != '(' && b[*i] != ')' {
            *i += 1;
        }
        S::A(b[start..*i].iter().collect())
    }
}

/// Render a solver value such as `5`, `(- 5)` or `true`.
pub fn value_text(s: &S) -> String {
    match s {
        S::A(a) => a.clone(),
        S::L(v) if v.len() == 2 => match (&v[0], &v[1]) {
            (S::A(m), x) if m == "-" => format!("-{}", value_text(x)),
            _ => "?".into(),
        },
        _ => "?".into(),
    }
}

pub fn run_z3(z3: &str, script: &str) -> Result<String, String> {
    let mut child = Command::new(z3)
        .args(["-in", "-smt2"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("could not start the solver '{}': {}", z3, e))?;
    let mut stdin = child.stdin.take().ok_or("could not open the solver's input")?;
    let text = script.to_string();
    // Write on a separate thread so a large script cannot deadlock against
    // the solver's output pipe.
    let writer = std::thread::spawn(move || {
        let _ = stdin.write_all(text.as_bytes());
    });
    let out = child.wait_with_output().map_err(|e| format!("solver failed: {}", e))?;
    let _ = writer.join();
    Ok(String::from_utf8_lossy(&out.stdout).to_string())
}
