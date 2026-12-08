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

/// Check source text given inline, by writing it to a temporary file.
fn check_text(name: &str, src: &str) -> (bool, String) {
    let path = std::env::temp_dir().join(format!("attesa_test_{}_{}.atsa", name, std::process::id()));
    std::fs::write(&path, src).expect("the temporary file should be writable");
    let out = Command::new(env!("CARGO_BIN_EXE_attesa"))
        .args(["check", path.to_str().unwrap(), "--json"])
        .output()
        .expect("the checker should run");
    let _ = std::fs::remove_file(&path);
    (out.status.success(), String::from_utf8_lossy(&out.stdout).to_string())
}

#[test]
fn transfer_from_the_specification_is_fully_proven() {
    let (ok, json) = check("transfer");
    assert!(ok, "{}", json);
    assert!(json.contains("\"proven\": 18,"), "{}", json);
    assert!(json.contains("\"failed\": 0,"), "{}", json);
    assert!(json.contains("\"examples_run\": 6,"), "{}", json);
    assert!(json.contains("\"examples_failed\": 0,"), "{}", json);
}

#[test]
fn record_conditions_and_spec_functions_are_proven() {
    let (ok, json) = check("shapes");
    assert!(ok, "{}", json);
    assert!(json.contains("\"failed\": 0,"), "{}", json);
}

#[test]
fn record_and_variant_mistakes_are_refuted_with_structured_counterexamples() {
    let (ok, json) = check("shapes_bug");
    assert!(!ok);
    // Each of the three planted mistakes is confirmed by running it.
    assert_eq!(json.matches("\"code\": \"E0401\"").count(), 3, "{}", json);
    assert!(json.contains("Range requires self.low <= self.high"), "{}", json);
    assert!(json.contains("\"counterexample\": { \"side\": -1 }"), "{}", json);
    assert!(json.contains("\"s\": \"Rectangle {"), "{}", json);
    // Downstream echoes of a confirmed failure are deferred, not reported.
    assert!(!json.contains("\"code\": \"E0402\""), "{}", json);
}

#[test]
fn a_match_must_cover_every_variant() {
    let (ok, json) = check_text(
        "exhaustive",
        "type Light = | Red | Amber | Green\n\
         fn go(l: Light) -> Bool\n  effects: none\n{\n  match l {\n    Red => false,\n    Green => true,\n  }\n}\n",
    );
    assert!(!ok);
    assert!(json.contains("match is not exhaustive: no arm for Amber"), "{}", json);
}

#[test]
fn a_spec_function_cannot_be_called_from_ordinary_code() {
    let (ok, json) = check_text(
        "speccall",
        "spec fn double(x: Int) -> Int\n  effects: none\n{\n  x + x\n}\n\
         fn twice(x: Int) -> Int\n  effects: none\n  ensures: result == double(x)\n{\n  double(x)\n}\n",
    );
    assert!(!ok);
    assert!(json.contains("\"code\": \"E0303\""), "{}", json);
}

#[test]
fn a_spec_function_is_transparent_inside_contracts() {
    let (ok, json) = check_text(
        "spectransparent",
        "spec fn double(x: Int) -> Int\n  effects: none\n{\n  x + x\n}\n\
         fn twice(x: Int) -> Int\n  effects: none\n  ensures: result == double(x)\n{\n  2 * x\n}\n",
    );
    assert!(ok, "{}", json);
}

#[test]
fn recursive_types_are_reported_as_unsupported() {
    let (ok, json) = check_text("rectype", "type Node = { value: Int, next: Node }\n");
    assert!(!ok);
    assert!(json.contains("recursive types are not supported yet"), "{}", json);
}

#[test]
fn loops_with_invariants_are_fully_proven() {
    let (ok, json) = check("loops");
    assert!(ok, "{}", json);
    assert!(json.contains("\"proven\": 45,"), "{}", json);
    assert!(json.contains("\"failed\": 0,"), "{}", json);
    assert!(json.contains("\"examples_failed\": 0,"), "{}", json);
}

#[test]
fn every_loop_mistake_is_rejected() {
    let (ok, json) = check("loops_bug");
    assert!(!ok);
    // Off by one: a real failure, confirmed by running it.
    assert!(json.contains("\"function\": \"sum_below\""), "{}", json);
    assert!(json.contains("sum_below returned"), "{}", json);
    // Correct code with an invariant too weak to prove it: not proven, not refuted.
    assert!(json.contains("\"code\": \"E0402\", \"severity\": \"error\", \"kind\": \"not_proven\", \"function\": \"multiply\""), "{}", json);
    assert!(json.contains("a loop invariant may say too little"), "{}", json);
    // A loop that never advances fails its termination proof.
    assert!(json.contains("\"code\": \"E0404\", \"severity\": \"error\", \"kind\": \"termination\", \"function\": \"count_up\""), "{}", json);
    assert!(json.contains("did not finish within the step limit"), "{}", json);
    // A false invariant is refuted.
    assert!(json.contains("the loop invariant left == n became false"), "{}", json);
}

/// Regression test. What holds after a loop ends must not be used to prove
/// anything inside the loop: doing so once made a non-terminating loop and a
/// false invariant both pass.
#[test]
fn facts_from_after_a_loop_do_not_leak_into_it() {
    let (ok, json) = check_text(
        "leak",
        "fn stuck(n: Int) -> Int\n  effects: none\n  requires: n > 0\n{\n  var i = 0\n  while i < n\n    invariant: i == 0\n    decreases: n - i\n  {\n    i = i\n  }\n  i\n}\n",
    );
    assert!(!ok, "{}", json);
    assert!(json.contains("\"kind\": \"termination\""), "{}", json);
}

#[test]
fn a_value_cannot_change_an_outer_variable() {
    let (ok, json) = check_text(
        "valueassign",
        "fn f(c: Bool) -> Int\n  effects: none\n{\n  var x = 0\n  let y = if c { x = 1\n 5 } else { 6 }\n  x + y\n}\n",
    );
    assert!(!ok);
    assert!(json.contains("cannot assign to 'x' here"), "{}", json);
}

#[test]
fn reusing_a_name_is_rejected() {
    let (ok, json) = check_text(
        "shadow",
        "fn f(x: Int) -> Int\n  effects: none\n{\n  let x = 1\n  x\n}\n",
    );
    assert!(!ok);
    assert!(json.contains("reusing a name is not allowed"), "{}", json);
}

#[test]
fn a_parameter_cannot_be_assigned() {
    let (ok, json) = check_text(
        "paramassign",
        "fn f(x: Int) -> Int\n  effects: none\n{\n  x = x + 1\n  x\n}\n",
    );
    assert!(!ok);
    assert!(json.contains("cannot assign to 'x' here"), "{}", json);
}

#[test]
fn a_loop_needs_a_decreases_clause() {
    let (ok, json) = check_text(
        "nodecreases",
        "fn f(n: Int) -> Int\n  effects: none\n{\n  var i = 0\n  while i < n {\n    i = i + 1\n  }\n  i\n}\n",
    );
    assert!(!ok);
    assert!(json.contains("this loop has no decreases clause"), "{}", json);
}

#[test]
fn vectors_and_matrices_are_fully_proven() {
    let (ok, json) = check("vectors");
    assert!(ok, "{}", json);
    assert!(json.contains("\"proven\": 83,"), "{}", json);
    assert!(json.contains("\"failed\": 0,"), "{}", json);
    assert!(json.contains("\"examples_failed\": 0,"), "{}", json);
    // Matrix multiplication, with its three nested loops, needs no runtime checks.
    assert!(json.contains("\"name\": \"multiply\", \"proven\": 23, \"runtime_checked\": 0, \"failed\": 0"), "{}", json);
}

#[test]
fn every_shape_and_index_mistake_is_refuted() {
    let (ok, json) = check("vectors_bug");
    assert!(!ok);
    for function in ["total", "mismatched", "bad_product", "transpose", "pick", "append"] {
        let needle = format!(
            "\"code\": \"E0401\", \"severity\": \"error\", \"kind\": \"contract_refuted\", \"function\": \"{}\"",
            function
        );
        assert!(json.contains(&needle), "no confirmed failure for {}: {}", function, json);
    }
    assert!(json.contains("its length is 4 but must be n (which is 3)"), "{}", json);
    assert!(json.contains("its length is 3 but must be k (which is 2)"), "{}", json);
    assert!(json.contains("index -1 is outside an array of length 0"), "{}", json);
    // The correct helpers in the same file are still proven.
    assert!(json.contains("\"name\": \"multiply\", \"proven\": 23, \"runtime_checked\": 0, \"failed\": 0"), "{}", json);
}

#[test]
fn a_fixed_length_is_part_of_the_type() {
    let (ok, json) = check_text(
        "fixedlen",
        "fn grow(a: Array<Int, 3>) -> Array<Int, 4>\n  effects: none\n{\n  a\n}\n",
    );
    assert!(!ok);
    assert!(json.contains("its length is 3 but must be 4"), "{}", json);
}

#[test]
fn sizes_are_compared_as_numbers_not_as_text() {
    let (ok, json) = check_text(
        "sizearith",
        "fn same<n: Size>(a: Array<Int, n + 1>, b: Array<Int, 1 + n>) -> Array<Int, 1 + n>\n  effects: none\n{\n  a\n}\n\
         fn id<n: Size>(a: Array<Int, n>) -> Array<Int, n>\n  effects: none\n{\n  a\n}\n",
    );
    // 'same' cannot work out n from 'n + 1', so it is rejected for that reason,
    // while 'id' is accepted.
    assert!(!ok);
    assert!(json.contains("size parameter 'n' cannot be worked out at a call"), "{}", json);
    let (ok2, json2) = check_text(
        "sizearith2",
        "fn widen<n: Size>(a: Array<Int, n>, extra: Array<Int, n + 1>) -> Array<Int, 1 + n>\n  effects: none\n{\n  extra\n}\n",
    );
    assert!(ok2, "{}", json2);
}

#[test]
fn floats_are_opaque_to_the_prover() {
    // Nothing about the result of float arithmetic is provable. This claim
    // is in fact false: -0.0 + 0.0 is 0.0, which is a different value.
    let (ok, json) = check_text(
        "floatopaque",
        "fn same(x: F64) -> F64\n  effects: none\n  ensures: result == x\n{\n  x + 0.0\n}\n",
    );
    assert!(!ok);
    assert!(json.contains("\"kind\": \"not_proven\""), "{}", json);
}

#[test]
fn float_equality_means_the_same_value() {
    // `==` is reflexive on floats, so a value can be shown to be passed on
    // unchanged, including through a generic function and inside a sum type.
    let src = "module t\ntype Option<T> =\n  | Some { value: T }\n  | None\nfn keep<T>(x: T) -> T\n  ensures: result == x\n{\n  x\n}\npub fn same(x: F64) -> F64\n  intent: \"The number unchanged.\"\n  effects: none\n  ensures: result == x\n  ensures: Some { value: result } == Some { value: x }\n  examples:\n    same(1.5) == 1.5\n    same(0.0 / 0.0) == 0.0 / 0.0\n{\n  keep(x)\n}\n";
    let (ok, json) = check_text("floatsame", src);
    assert!(ok, "{}", json);
    assert!(json.contains("\"name\": \"keep<F64>\""), "{}", json);
    assert!(!json.contains("\"status\": \"not_proven\""), "{}", json);
    // The IEEE comparison is separate and stays unprovable: it is false
    // when x is NaN.
    let (ok, json) = check_text(
        "floatieee",
        "fn refl(x: F64) -> Bool\n  effects: none\n  ensures: result\n{\n  ieee_eq(x, x)\n}\n",
    );
    assert!(!ok, "{}", json);
    // Zero and minus zero are different values, because 1.0 / x tells them
    // apart; a prover that merged them would prove false things.
    let (ok, json) = check_text(
        "floatzero",
        "fn f(x: F64, y: F64) -> Bool\n  effects: none\n  requires: ieee_eq(x, y)\n  ensures: result\n{\n  1.0 / x == 1.0 / y\n}\n",
    );
    assert!(!ok, "{}", json);
}

#[test]
fn float_equality_at_runtime_matches_the_prover() {
    std::fs::write(
        std::env::temp_dir().join("attesa_floatrun.atsa"),
        "module floatrun\nfn zero() -> F64\n{\n  0.0\n}\n",
    )
    .unwrap();
    let run = |expr: &str| {
        let out = std::process::Command::new(env!("CARGO_BIN_EXE_attesa"))
            .arg("eval")
            .arg(std::env::temp_dir().join("attesa_floatrun.atsa"))
            .arg(expr)
            .output()
            .unwrap();
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    };
    assert_eq!(run("zero() / zero() == zero() / zero()"), "true");
    assert_eq!(run("ieee_eq(zero() / zero(), zero() / zero())"), "false");
    assert_eq!(run("zero() == -zero()"), "false");
    assert_eq!(run("ieee_eq(zero(), -zero())"), "true");
    assert_eq!(run("1.0 / zero() == 1.0 / -zero()"), "false");
    assert_eq!(run("[1.5, zero()] == [1.5, 0.0]"), "true");
}

#[test]
fn int_and_float_cannot_be_mixed() {
    let (ok, json) = check_text(
        "mix",
        "fn f(x: F64) -> F64\n  effects: none\n{\n  x + 1\n}\n",
    );
    assert!(!ok);
    assert!(json.contains("Int and F64 cannot be mixed in arithmetic"), "{}", json);
}

#[test]
fn float_arithmetic_runs_in_the_interpreter() {
    assert_eq!(eval("vectors", "dot([1.0, 2.0], [3.0, 4.0])"), (true, "11.0".to_string()));
    assert_eq!(
        eval("vectors", "transpose([[1.0, 2.0], [3.0, 4.0]])"),
        (true, "[[1.0, 3.0], [2.0, 4.0]]".to_string())
    );
}

const VECTOR_ADD: &str = "type Vector<n: Size> = Array<F64, n>\n\
impl Add for Vector {\n  fn add<n: Size>(a: Vector<n>, b: Vector<n>) -> Vector<n>\n    effects: none\n  {\n    var out: Vector<n> = fill(n, 0.0)\n    var i = 0\n    while i < n\n      invariant: 0 <= i and i <= n\n      decreases: n - i\n    {\n      out[i] = a[i] + b[i]\n      i = i + 1\n    }\n    out\n  }\n}\n";

#[test]
fn a_linear_model_written_with_operators_is_fully_proven() {
    let (ok, json) = check("linear");
    assert!(ok, "{}", json);
    assert!(json.contains("\"proven\": 64,"), "{}", json);
    assert!(json.contains("\"failed\": 0,"), "{}", json);
    assert!(json.contains("\"examples_failed\": 0,"), "{}", json);
}

#[test]
fn operators_run_in_the_interpreter() {
    assert_eq!(
        eval("linear", "[1.0, 2.0] + 2.0 * [10.0, 20.0]"),
        (true, "[21.0, 42.0]".to_string())
    );
    assert_eq!(eval("linear", "mean([1.0, 2.0, 6.0])"), (true, "3.0".to_string()));
}

#[test]
fn an_operator_checks_shapes_like_any_call() {
    let src = format!(
        "{}fn f(a: Vector<3>, b: Vector<4>) -> Vector<3>\n  effects: none\n{{\n  a + b\n}}\n",
        VECTOR_ADD
    );
    let (ok, json) = check_text("opshape", &src);
    assert!(!ok);
    assert!(json.contains("its length is 4 but must be n (which is 3)"), "{}", json);
}

#[test]
fn an_undefined_operator_is_a_type_error() {
    let src = format!(
        "{}fn f(a: Vector<3>, b: Vector<3>) -> Vector<3>\n  effects: none\n{{\n  a * b\n}}\n",
        VECTOR_ADD
    );
    let (ok, json) = check_text("opmissing", &src);
    assert!(!ok);
    assert!(json.contains("'*' is not defined for Array<F64> and Array<F64>"), "{}", json);
}

#[test]
fn operators_on_numbers_cannot_be_redefined() {
    let (ok, json) = check_text(
        "opnumbers",
        "impl Add for Int {\n  fn add(a: Int, b: Int) -> Int\n    effects: none\n  {\n    a - b\n  }\n}\n",
    );
    assert!(!ok);
    assert!(json.contains("operators on numbers are built in"), "{}", json);
}

#[test]
fn an_operator_can_only_be_defined_once_per_pair_of_types() {
    let src = format!("{}{}", VECTOR_ADD, VECTOR_ADD.replace("type Vector<n: Size> = Array<F64, n>\n", ""));
    let (ok, json) = check_text("optwice", &src);
    assert!(!ok);
    assert!(json.contains("defined twice") || json.contains("already defined"), "{}", json);
}

#[test]
fn a_matrix_that_stores_its_dimensions_is_fully_proven() {
    let (ok, json) = check("matrix");
    assert!(ok, "{}", json);
    assert!(json.contains("\"proven\": 77,"), "{}", json);
    assert!(json.contains("\"failed\": 0,"), "{}", json);
    assert!(json.contains("\"examples_failed\": 0,"), "{}", json);
    // Multiplying three matrices of any sizes, zero included, needs no runtime checks.
    assert!(json.contains("\"name\": \"chain\", \"proven\": 15, \"runtime_checked\": 0, \"failed\": 0"), "{}", json);
}

#[test]
fn every_sized_record_mistake_is_refuted() {
    let (ok, json) = check("matrix_bug");
    assert!(!ok);
    for function in ["zeros", "bad_product", "corner", "ragged", "wrong_shape"] {
        let needle = format!(
            "\"code\": \"E0401\", \"severity\": \"error\", \"kind\": \"contract_refuted\", \"function\": \"{}\"",
            function
        );
        assert!(json.contains(&needle), "no confirmed failure for {}: {}", function, json);
    }
    assert!(json.contains("Matrix requires self.cols == n"), "{}", json);
    // A matrix built with rows that do not match its column count is caught
    // where it is first used as a Matrix.
    assert!(json.contains("element 0: its length is 1 but must be n (which is 5)"), "{}", json);
}

#[test]
fn a_result_size_can_come_from_an_ordinary_value() {
    let (ok, json) = check_text(
        "valuesize",
        "fn zeros(n: Int) -> Array<Int, n>\n  effects: none\n  requires: n >= 0\n{\n  fill(n, 0)\n}\n\
         fn three() -> Array<Int, 3>\n  effects: none\n{\n  zeros(3)\n}\n\
         fn wrong() -> Array<Int, 4>\n  effects: none\n{\n  zeros(3)\n}\n",
    );
    assert!(!ok);
    assert!(json.contains("\"name\": \"three\", \"proven\": 2, \"runtime_checked\": 0, \"failed\": 0"), "{}", json);
    assert!(json.contains("\"function\": \"wrong\""), "{}", json);
    assert!(json.contains("its length is 3 but must be 4"), "{}", json);
}

#[test]
fn contracts_about_array_contents_are_fully_proven() {
    let (ok, json) = check("contents");
    assert!(ok, "{}", json);
    assert!(json.contains("\"proven\": 154,"), "{}", json);
    assert!(json.contains("\"failed\": 0,"), "{}", json);
    assert!(json.contains("\"examples_failed\": 0,"), "{}", json);
    // The contract that could not be proven in the first AI-author test.
    assert!(json.contains("\"clause\": \"forall i in 0..n: result[i] == sum_to(a, i + 1)\", \"status\": \"proven\""), "{}", json);
}

#[test]
fn every_mistake_about_array_contents_is_rejected() {
    let (ok, json) = check("contents_bug");
    assert!(!ok);
    for function in ["total", "doubled", "largest", "is_sorted"] {
        let needle = format!(
            "\"code\": \"E0401\", \"severity\": \"error\", \"kind\": \"contract_refuted\", \"function\": \"{}\"",
            function
        );
        assert!(json.contains(&needle), "no confirmed failure for {}: {}", function, json);
    }
    // The search that reports the last match is not proven.
    assert!(json.contains("\"kind\": \"not_proven\", \"function\": \"find\""), "{}", json);
    // A definition that never ends fails its termination proof, and a function
    // relying on it is not trusted.
    assert!(json.contains("\"kind\": \"termination\", \"function\": \"endless\""), "{}", json);
    assert!(json.contains("\"code\": \"E0406\""), "{}", json);
    // The correct spec function in the same file still verifies.
    assert!(json.contains("\"name\": \"sum_to\", \"proven\": 4, \"runtime_checked\": 0, \"failed\": 0"), "{}", json);
}

/// Regression guard. A spec function's definition is given to the prover as an
/// axiom, so a definition that contradicts itself must never let a false claim
/// through in a function that uses it.
#[test]
fn an_inconsistent_spec_function_cannot_prove_a_false_claim() {
    let (ok, json) = check_text(
        "inconsistent",
        "spec fn bad(k: Int) -> Int\n  decreases: k\n{\n  bad(k) + 1\n}\n\
         fn lie(x: Int) -> Int\n  effects: none\n  ensures: result == bad(x) and result == x + 1\n{\n  x\n}\n",
    );
    assert!(!ok, "{}", json);
    assert!(json.contains("\"function\": \"lie\""), "{}", json);
    assert!(json.contains("\"code\": \"E0406\""), "{}", json);
}

#[test]
fn functions_that_call_each_other_are_rejected() {
    let (ok, json) = check_text(
        "mutual",
        "fn even(n: Int) -> Bool\n  effects: none\n  requires: n >= 0\n  decreases: n\n{\n  if n == 0 { true } else { odd(n - 1) }\n}\n\
         fn odd(n: Int) -> Bool\n  effects: none\n  requires: n >= 0\n  decreases: n\n{\n  if n == 0 { false } else { even(n - 1) }\n}\n",
    );
    assert!(!ok);
    assert!(json.contains("is part of a cycle of functions that call each other"), "{}", json);
}

#[test]
fn quantifiers_belong_in_contracts() {
    let (ok, json) = check_text(
        "quantcode",
        "fn all_positive<n: Size>(a: Array<Int, n>) -> Bool\n  effects: none\n{\n  forall i in 0..n: a[i] > 0\n}\n",
    );
    assert!(!ok);
    assert!(json.contains("forall and exists can only be used in contracts and spec functions"), "{}", json);
}

#[test]
fn an_ordinary_function_cannot_be_called_inside_a_quantifier() {
    let (ok, json) = check_text(
        "quantcall",
        "fn twice(x: Int) -> Int\n  effects: none\n  ensures: result == 2 * x\n{\n  2 * x\n}\n\
         fn f<n: Size>(a: Array<Int, n>) -> Int\n  effects: none\n  ensures: forall i in 0..n: twice(a[i]) == 2 * a[i]\n{\n  0\n}\n",
    );
    assert!(!ok);
    assert!(json.contains("cannot be called inside forall or exists"), "{}", json);
}

#[test]
fn quantifiers_run_in_the_interpreter() {
    assert_eq!(eval("contents", "is_sorted([1, 2, 3])"), (true, "true".to_string()));
    assert_eq!(eval("contents", "running_total([2, 2, 2])"), (true, "[2, 4, 6]".to_string()));
    assert_eq!(eval("contents", "forall i in 0..3: i < 3"), (true, "true".to_string()));
    assert_eq!(eval("contents", "exists i in 0..3: i == 7"), (true, "false".to_string()));
}

#[test]
fn guide_patterns_verify() {
    // Every pattern the guide teaches for quantifiers, early exit and
    // witnesses must keep verifying, or the guide is wrong.
    let (ok, out) = check("guide_patterns");
    assert!(ok, "{}", out);
    assert!(out.contains("\"failed\": 0") || out.contains("\"failed\":0"), "{}", out);
}

#[test]
fn clauses_without_a_value_are_reported() {
    // Reading outside an array, or calling a spec function outside its
    // precondition, inside a contract. The last case is proven by the
    // solver and must still be rejected.
    let (ok, out) = check("undefined_bug");
    assert!(!ok, "{}", out);
    assert_eq!(out.matches("E0407").count(), 4, "{}", out);
    for f in ["biggest", "first_pos", "count", "same"] {
        assert!(out.contains(&format!("\"function\": \"{}\"", f)), "{}: {}", f, out);
    }
    assert!(out.contains("index 0 is outside an array of length 0"), "{}", out);
    assert!(out.contains("max_to requires"), "{}", out);
}

#[test]
fn guarded_clauses_are_not_reported() {
    let (ok, out) = check_text(
        "guarded",
        "module guarded\npub fn first_or_zero<n: Size>(a: Array<Int, n>) -> Int\n  intent: \"First element, or zero.\"\n  ensures: n >= 1 implies result == a[0]\n  ensures: n == 0 or result == a[0]\n  examples:\n    first_or_zero([7]) == 7\n{\n  if n >= 1 { a[0] } else { 0 }\n}\n",
    );
    assert!(ok, "{}", out);
    assert!(!out.contains("E0407"), "{}", out);
}

#[test]
fn generic_types_and_functions_verify() {
    let (ok, out) = check("generics");
    assert!(ok, "{}", out);
    // One verified copy per set of type arguments, named after them.
    for f in ["unwrap_or<Int>", "unwrap_or<Array<Int>>", "count<Bool>", "swap<Int, Bool>", "peek<Int>"] {
        assert!(out.contains(&format!("\"name\": \"{}\"", f)), "{}: {}", f, out);
    }
    assert!(!out.contains("\"status\": \"not_proven\""), "{}", out);
    let (ok, v) = eval("generics", "unwrap_or(first([9, 8]), 0)");
    assert!(ok && v.trim() == "9", "{}", v);
    let (ok, v) = eval("generics", "swap(Pair { first: 2, second: first([true]) })");
    assert!(ok && v.trim() == "Pair { first: Some { value: true }, second: 2 }", "{}", v);
    let (ok, v) = eval("generics", "flatten(Some { value: None }) == find([1], 2)");
    assert!(ok && v.trim() == "true", "{}", v);
}

#[test]
fn bugs_in_generic_code_are_found() {
    let (ok, out) = check("generics_bug");
    assert!(!ok, "{}", out);
    for f in ["debt", "has_first<Bool>", "count<Int>", "peek<Int>", "unwrap_or<Int>"] {
        let row = format!("\"name\": \"{}\", \"proven\"", f);
        let at = out.find(&row).unwrap_or_else(|| panic!("{} missing: {}", f, out));
        let line = &out[at..out[at..].find('\n').map(|i| at + i).unwrap_or(out.len())];
        assert!(!line.contains("\"failed\": 0"), "{} was accepted: {}", f, line);
    }
    assert!(out.contains("Money requires self >= 0"), "{}", out);
}

fn generic_error(body: &str) -> String {
    let src = format!(
        "module t\ntype Option<T> =\n  | Some {{ value: T }}\n  | None\ntype Money = Int where self >= 0\n{}",
        body
    );
    let (ok, out) = check_text("generic_error", &src);
    assert!(!ok, "accepted: {}", body);
    out
}

#[test]
fn generic_mistakes_are_explained() {
    let out = generic_error("fn f(x: Option) -> Int\n{\n  0\n}\n");
    assert!(out.contains("write Option<...>"), "{}", out);
    let out = generic_error("fn f(x: Option<Int, Bool>) -> Int\n{\n  0\n}\n");
    assert!(out.contains("takes 1 type argument(s), 2 given"), "{}", out);
    let out = generic_error("fn f(x: Int) -> Int\n{\n  let y = None\n  0\n}\n");
    assert!(out.contains("cannot be worked out here"), "{}", out);
    let out = generic_error("fn f() -> Option<Int>\n{\n  Some { value: true }\n}\n");
    assert!(out.contains("must be Int, found Bool"), "{}", out);
    let out = generic_error("fn f(x: Option<Int>) -> Option<Bool>\n{\n  x\n}\n");
    assert!(out.contains("produces Option<Int> but the function returns Option<Bool>"), "{}", out);
    let out = generic_error("fn h<T>(x: Int) -> Option<T>\n{\n  None\n}\nfn k() -> Int\n{\n  let y = h(1)\n  0\n}\n");
    assert!(out.contains("type parameter 'T' of 'h' cannot be worked out"), "{}", out);
}

#[test]
fn a_generic_body_must_work_for_any_type() {
    // Used only at Int, where `x + 1` would make sense. It must still be
    // rejected, because T could be anything.
    let out = generic_error("fn g<T>(x: T) -> T\n{\n  x + 1\n}\nfn u() -> Int\n{\n  g(2)\n}\n");
    assert!(out.contains("'+' is not defined for T and Int"), "{}", out);
}

#[test]
fn expected_types_settle_a_bare_variant() {
    let src = "module t\ntype Option<T> =\n  | Some { value: T }\n  | None\nfn h<T>(x: Int) -> Option<T>\n{\n  None\n}\nfn pick(c: Bool) -> Int\n{\n  let a: Option<Bool> = h(1)\n  let o = if c { None } else { Some { value: 2 } }\n  var p: Option<Int> = None\n  p = o\n  match p {\n    Some { value } => value,\n    None => 0,\n  }\n}\n";
    let (ok, out) = check_text("expected", src);
    assert!(ok, "{}", out);
}

#[test]
fn every_read_in_a_contract_is_proven_to_have_a_value() {
    let (ok, out) = check("undefined_proof_bug");
    assert!(!ok, "{}", out);
    for f in ["big", "grid", "pairs", "wit", "m", "dz"] {
        let row = format!("\"name\": \"{}\", \"proven\"", f);
        let at = out.find(&row).unwrap_or_else(|| panic!("{} missing: {}", f, out));
        let line = &out[at..out[at..].find('\n').map(|i| at + i).unwrap_or(out.len())];
        assert!(!line.contains("\"failed\": 0"), "{} was accepted: {}", f, line);
    }
    // Guarded reads are accepted.
    let row = "\"name\": \"ok\", \"proven\"";
    let at = out.find(row).expect("ok missing");
    let line = &out[at..out[at..].find('\n').map(|i| at + i).unwrap_or(out.len())];
    assert!(line.contains("\"failed\": 0"), "{}", line);
    // Found by proof, not by trying small inputs.
    assert!(out.contains("index 1000 is outside an array of length 1000"), "{}", out);
    assert_eq!(out.matches("\"code\": \"E0407\"").count(), 6, "{}", out);
}

#[test]
fn preconditions_are_a_set_not_a_sequence() {
    // The first clause has a value only because of the second.
    let src = "module t\npub fn head<n: Size>(a: Array<Int, n>) -> Int\n  intent: \"The first element, which must be positive.\"\n  requires: a[0] > 0\n  requires: n >= 1\n  ensures: result > 0\n  examples:\n    head([3]) == 3\n{\n  a[0]\n}\n";
    let (ok, out) = check_text("reqset", src);
    assert!(ok, "{}", out);
}
