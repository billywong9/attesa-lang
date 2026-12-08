//! End-to-end tests: run the checker on the example programs.
//! These need the `z3` solver on the PATH (or ATTESA_Z3 set).

use std::process::Command;

fn check(file: &str) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_attesa"))
        .args(["check", &format!("examples/{}.atsa", file), "--json"])
        .output()
        .expect("the checker should run");
    (out.status.success(), String::from_utf8_lossy(&out.stdout).to_string())
}

fn eval(file: &str, expr: &str) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_attesa"))
        .args(["eval", &format!("examples/{}.atsa", file), expr])
        .output()
        .expect("the checker should run");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.success(), text.trim().to_string())
}

#[test]
fn bank_is_fully_proven() {
    let (ok, json) = check("bank");
    assert!(ok, "{}", json);
    assert!(json.contains("\"proven\": 17,"), "{}", json);
    assert!(json.contains("\"failed\": 0,"), "{}", json);
    assert!(json.contains("\"examples_failed\": 0,"), "{}", json);
}

#[test]
fn math_is_fully_proven_including_recursion() {
    let (ok, json) = check("math");
    assert!(ok, "{}", json);
    assert!(json.contains("\"failed\": 0,"), "{}", json);
    assert!(json.contains("\"runtime_checked\": 0,"), "{}", json);
}

#[test]
fn bank_bug_is_rejected_with_confirmed_counterexamples() {
    let (ok, json) = check("bank_bug");
    assert!(!ok);
    // The unguarded subtraction is refuted with a concrete input.
    assert!(json.contains("\"code\": \"E0401\""), "{}", json);
    assert!(json.contains("\"counterexample\": { \"balance\": 0, \"amount\": 1 }"), "{}", json);
    assert!(json.contains("\"counterexample_confirmed\": true"), "{}", json);
    // The caller that skips the precondition is caught too.
    assert!(json.contains("call to checked_withdraw: amount <= balance"), "{}", json);
}

#[test]
fn undeclared_effects_are_rejected() {
    let (ok, json) = check("effects");
    assert!(!ok);
    assert!(json.contains("\"code\": \"E0301\""), "{}", json);
    assert!(json.contains("time.now"), "{}", json);
    // The function that declares its effects, and relies on the callee's
    // ensures to make its division safe, has no errors.
    assert!(json.contains("\"name\": \"convert\", \"proven\": 1, \"runtime_checked\": 0, \"failed\": 0, \"errors\": 0"), "{}", json);
}

#[test]
fn checked_level_downgrades_what_the_solver_cannot_prove() {
    let (ok, json) = check("checked");
    assert!(ok, "{}", json);
    assert!(json.contains("\"runtime_checked\": 1,"), "{}", json);
    assert!(json.contains("\"code\": \"I0601\""), "{}", json);
}

#[test]
fn interpreter_evaluates_and_enforces_contracts() {
    assert_eq!(eval("math", "gcd(12, 18) + factorial(4)"), (true, "30".to_string()));
    let (ok, text) = eval("bank", "withdraw(5, 9)");
    assert!(!ok);
    assert!(text.contains("contract broken"), "{}", text);
}
