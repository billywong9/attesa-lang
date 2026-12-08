//! Command line for the Attesa prototype checker.
//!
//!   attesa check <file> [--json] [--verbose] [--z3 <path>] [--timeout <ms>]
//!   attesa eval  <file> "<expression>"

mod ast;
mod ctx;
mod generic;
mod interp;
mod lexer;
mod parser;
mod smt;
mod verify;

use ast::*;
use std::collections::HashMap;
use std::process::ExitCode;
use verify::{Diag, Report};

fn json_str(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn diag_json(d: &Diag) -> String {
    let mut parts = vec![
        format!("\"code\": {}", json_str(d.code)),
        format!("\"severity\": {}", json_str(d.severity)),
        format!("\"kind\": {}", json_str(d.kind)),
        format!("\"function\": {}", json_str(&show_name(&d.function))),
        format!("\"line\": {}", d.line),
        format!("\"message\": {}", json_str(&show_name(&d.message))),
    ];
    if !d.clause.is_empty() {
        parts.push(format!("\"clause\": {}", json_str(&d.clause)));
    }
    if !d.counterexample.is_empty() {
        let kv: Vec<String> = d
            .counterexample
            .iter()
            .map(|(k, v)| {
                let scalar = v == "true" || v == "false" || v.parse::<i128>().is_ok();
                format!("{}: {}", json_str(k), if scalar { v.clone() } else { json_str(v) })
            })
            .collect();
        parts.push(format!("\"counterexample\": {{ {} }}", kv.join(", ")));
    }
    if let Some(c) = d.confirmed {
        parts.push(format!("\"counterexample_confirmed\": {}", c));
    }
    if !d.suggestions.is_empty() {
        let s: Vec<String> = d.suggestions.iter().map(|s| json_str(&show_name(s))).collect();
        parts.push(format!("\"suggestions\": [{}]", s.join(", ")));
    }
    format!("    {{ {} }}", parts.join(", "))
}

fn totals(r: &Report) -> (usize, usize, usize) {
    let proven = r.fns.iter().map(|f| f.proven).sum();
    let checked = r.fns.iter().map(|f| f.checked).sum();
    let failed = r.fns.iter().map(|f| f.failed).sum();
    (proven, checked, failed)
}

fn print_json(r: &Report) {
    let (proven, checked, failed) = totals(r);
    println!("{{");
    println!("  \"module\": {},", json_str(&r.module));
    println!("  \"level\": {},", json_str(level_name(r.level)));
    println!("  \"ok\": {},", r.errors() == 0);
    println!("  \"summary\": {{");
    println!("    \"functions\": {},", r.fns.len());
    println!("    \"obligations\": {},", proven + checked + failed);
    println!("    \"proven\": {},", proven);
    println!("    \"runtime_checked\": {},", checked);
    println!("    \"failed\": {},", failed);
    println!("    \"examples_run\": {},", r.examples_run);
    println!("    \"examples_failed\": {},", r.examples_failed);
    println!("    \"generate_ms\": {:.2},", r.gen_ms);
    println!("    \"solver_ms\": {:.2},", r.solver_ms);
    println!("    \"total_ms\": {:.2}", r.total_ms);
    println!("  }},");
    println!("  \"functions\": [");
    let rows: Vec<String> = r
        .fns
        .iter()
        .map(|f| {
            format!(
                "    {{ \"name\": {}, \"proven\": {}, \"runtime_checked\": {}, \"failed\": {}, \"errors\": {}, \"deferred\": {}, \"skipped\": {} }}",
                json_str(&show_name(&f.name)),
                f.proven,
                f.checked,
                f.failed,
                f.errors,
                f.deferred,
                f.skipped
            )
        })
        .collect();
    println!("{}", rows.join(",\n"));
    println!("  ],");
    println!("  \"obligations\": [");
    let obs: Vec<String> = r
        .obligations
        .iter()
        .map(|o| {
            format!(
                "    {{ \"function\": {}, \"kind\": {}, \"clause\": {}, \"status\": {} }}",
                json_str(&show_name(&o.function)),
                json_str(o.kind),
                json_str(&o.clause),
                json_str(o.status)
            )
        })
        .collect();
    println!("{}", obs.join(",\n"));
    println!("  ],");
    println!("  \"diagnostics\": [");
    let ds: Vec<String> = r.diags.iter().map(diag_json).collect();
    println!("{}", ds.join(",\n"));
    println!("  ]");
    println!("}}");
}

fn print_text(r: &Report, verbose: bool) {
    println!("module {} (level: {})", r.module, level_name(r.level));
    println!();
    for f in &r.fns {
        let state = if f.skipped {
            "SKIPPED"
        } else if f.failed > 0 || f.errors > 0 {
            "FAILED"
        } else if f.checked > 0 {
            "checked"
        } else {
            "proven"
        };
        let mut detail = format!("{} proven", f.proven);
        if f.checked > 0 {
            detail.push_str(&format!(", {} runtime-checked", f.checked));
        }
        if f.failed > 0 {
            detail.push_str(&format!(", {} failed", f.failed));
        }
        if f.deferred > 0 {
            detail.push_str(&format!(", {} deferred", f.deferred));
        }
        if f.errors > f.failed {
            detail.push_str(&format!(", {} other error(s)", f.errors - f.failed));
        }
        if f.skipped {
            detail = "not verified because of earlier errors".into();
        }
        println!("  {:<8} {:<24} {}", state, show_name(&f.name), detail);
        if verbose {
            for o in r.obligations.iter().filter(|o| o.function == f.name) {
                println!("             {:<15} {}", o.status.replace('_', " "), o.clause);
            }
        }
    }
    if !r.diags.is_empty() {
        println!();
    }
    for d in &r.diags {
        let place = if d.function.is_empty() {
            format!("line {}", d.line)
        } else {
            format!("{}, line {}", show_name(&d.function), d.line)
        };
        println!("{}[{}] {}: {}", d.severity, d.code, place, show_name(&d.message));
        if !d.clause.is_empty() {
            println!("    clause: {}", d.clause);
        }
        if !d.counterexample.is_empty() {
            let kv: Vec<String> =
                d.counterexample.iter().map(|(k, v)| format!("{} = {}", k, v)).collect();
            let note = match d.confirmed {
                Some(true) => " (confirmed by running it)",
                Some(false) => " (not confirmed: running it did not fail)",
                None => "",
            };
            println!("    counterexample: {}{}", kv.join(", "), note);
        }
        for s in &d.suggestions {
            println!("    suggestion: {}", show_name(s));
        }
    }
    let (proven, checked, failed) = totals(r);
    println!();
    println!(
        "{} function(s), {} obligation(s): {} proven, {} runtime-checked, {} failed",
        r.fns.len(),
        proven + checked + failed,
        proven,
        checked,
        failed
    );
    println!("{} example(s) run, {} failed", r.examples_run, r.examples_failed);
    println!(
        "{:.1} ms total ({:.1} ms generating, {:.1} ms in the solver)",
        r.total_ms, r.gen_ms, r.solver_ms
    );
    println!("{}", if r.errors() == 0 { "OK" } else { "FAILED" });
}

fn load(path: &str) -> Result<(String, Module), String> {
    let src = std::fs::read_to_string(path).map_err(|e| format!("cannot read {}: {}", path, e))?;
    let toks = lexer::lex(&src).map_err(|(l, m)| format!("{}:{}: {}", path, l, m))?;
    let module = parser::Parser::new(&src, toks)
        .module()
        .map_err(|(l, m)| format!("{}:{}: {}", path, l, m))?;
    Ok((src, module))
}

fn usage() -> ExitCode {
    eprintln!("usage:");
    eprintln!("  attesa check <file> [--json] [--verbose] [--z3 <path>] [--timeout <ms>]");
    eprintln!("  attesa eval  <file> \"<expression>\"");
    ExitCode::from(2)
}

fn main() -> ExitCode {
    // The interpreter recurses once per call in the program it runs, so it is
    // given a large stack. A runaway recursion then reaches the interpreter's
    // own depth limit and is reported, instead of crashing the checker.
    let worker = std::thread::Builder::new().stack_size(1 << 30).spawn(run);
    match worker.map(|h| h.join()) {
        Ok(Ok(code)) => code,
        _ => {
            eprintln!("error: the checker stopped unexpectedly");
            ExitCode::from(3)
        }
    }
}

fn run() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() < 2 {
        return usage();
    }
    let cmd = args[0].as_str();
    let path = args[1].as_str();
    let mut json = false;
    let mut verbose = false;
    let mut z3 = std::env::var("ATTESA_Z3").unwrap_or_else(|_| "z3".to_string());
    let mut timeout: u64 = 2000;
    let mut rest: Vec<String> = vec![];
    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => json = true,
            "--verbose" => verbose = true,
            "--z3" if i + 1 < args.len() => {
                i += 1;
                z3 = args[i].clone();
            }
            "--timeout" if i + 1 < args.len() => {
                i += 1;
                timeout = args[i].parse().unwrap_or(2000);
            }
            other => rest.push(other.to_string()),
        }
        i += 1;
    }

    let (_, module) = match load(path) {
        Ok(x) => x,
        Err(msg) => {
            if json {
                println!(
                    "{{ \"ok\": false, \"diagnostics\": [ {{ \"code\": \"E0101\", \"severity\": \"error\", \"kind\": \"syntax_error\", \"message\": {} }} ] }}",
                    json_str(&msg)
                );
            } else {
                eprintln!("error[E0101] {}", msg);
            }
            return ExitCode::from(1);
        }
    };

    // Generic definitions are expanded into concrete ones before anything
    // else looks at the module.
    let type_error = |msg: &str| {
        if json {
            println!(
                "{{ \"ok\": false, \"diagnostics\": [ {{ \"code\": \"E0201\", \"severity\": \"error\", \"kind\": \"type_error\", \"message\": {} }} ] }}",
                json_str(msg)
            );
        } else {
            eprintln!("error[E0201] {}", msg);
        }
        ExitCode::from(1)
    };

    match cmd {
        "check" => {
            let module = match generic::expand(&module, &[]) {
                Ok((m, _)) => m,
                Err(msg) => return type_error(&msg),
            };
            let report = verify::check_module(&module, &z3, timeout);
            if json {
                print_json(&report);
            } else {
                print_text(&report, verbose);
            }
            if report.errors() == 0 {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        "eval" => {
            let Some(text) = rest.first() else {
                return usage();
            };
            let toks = match lexer::lex(text) {
                Ok(t) => t,
                Err((_, m)) => {
                    eprintln!("error: {}", m);
                    return ExitCode::from(1);
                }
            };
            let expr = match parser::Parser::new(text, toks).expr() {
                Ok(e) => e,
                Err((_, m)) => {
                    eprintln!("error: {}", m);
                    return ExitCode::from(1);
                }
            };
            let (module, expr) = match generic::expand(&module, &[expr]) {
                Ok((m, mut es)) => (m, es.remove(0)),
                Err(msg) => {
                    eprintln!("error: {}", msg);
                    return ExitCode::from(1);
                }
            };
            let (ctx, dups) = ctx::Ctx::build(&module);
            if let Some((line, msg)) = dups.first() {
                eprintln!("error: line {}: {}", line, msg);
                return ExitCode::from(1);
            }
            // Type-check the module's own expressions and this one, which also
            // resolves any operators in them.
            if let Err(msg) = verify::resolve_operators(&module, &ctx) {
                eprintln!("error: {}", msg);
                return ExitCode::from(1);
            }
            if let Err(msg) = verify::infer(&expr, &HashMap::new(), &ctx) {
                eprintln!("error: {}", msg);
                return ExitCode::from(1);
            }
            let mut it = interp::Interp::new(&ctx, 1_000_000);
            match it.eval(&expr, &HashMap::new(), "eval") {
                Ok(v) => {
                    println!("{}", interp::val_text(&v));
                    ExitCode::SUCCESS
                }
                Err(interp::RunErr::Violation { msg, .. }) => {
                    eprintln!("contract broken: {}", msg);
                    ExitCode::from(1)
                }
                Err(interp::RunErr::Other(msg)) => {
                    eprintln!("error: {}", msg);
                    ExitCode::from(1)
                }
            }
        }
        _ => usage(),
    }
}
