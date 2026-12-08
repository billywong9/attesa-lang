# Attesa

Attesa is a programming language for software that is written mostly by AI and
reviewed by people. Every function states its contract, its effects and its
resource use, and the compiler proves the body against them.

This repository holds the **prototype checker**, version 0.1. It covers a small
subset of the language and exists to test two claims the design depends on:

1. A useful share of contracts can be proven automatically.
2. Checking is fast enough to sit inside an AI author's edit loop.

The design specification (draft 0.1) is kept separately as a document.

## What the prototype does

```
attesa check examples/bank.atsa          # verify a module
attesa check examples/bank.atsa --json   # the same, as structured data
attesa eval  examples/math.atsa "gcd(12, 18)"
```

For each function, `check`:

- type-checks the body and every contract clause;
- checks that the function calls nothing whose effects it has not declared;
- turns each guarantee into a proof obligation and sends it to the Z3 solver;
- replays any counterexample in an interpreter, to confirm it is a real failure;
- runs the `examples` clause;
- applies the module's strictness level to whatever could not be proven.

A rejected function gets a diagnostic with a stable code, the clause that
failed, a concrete counterexample and suggested fixes:

```
error[E0401] withdraw, line 9: the return type refinement does not hold: withdraw returned -1: Money requires self >= 0
    clause: the result: Money requires self >= 0
    counterexample: balance = 0, amount = 1 (confirmed by running it)
    suggestion: fix the body of 'withdraw' so the guarantee holds
    suggestion: or add a requires clause that excludes the failing inputs
```

## Language subset in 0.1

| Area | Supported |
| --- | --- |
| Types | `Int` (unbounded), `Bool`, refinement types (`type Money = Int where self >= 0`) |
| Functions | Parameters, a return type, an expression body with `let` and `if`/`else` |
| Contracts | `intent`, `effects`, `requires`, `ensures`, `ensures(checked)`, `decreases`, `examples` |
| Recursion | Self-recursion, with termination proven from `decreases` |
| Effects | Declared effect lists, checked at every call; `extern fn` for effectful primitives |
| Strictness | `level: strict`, `proven` or `checked`, per module |

Obligations the checker raises: postconditions, return-type refinements,
preconditions at call sites, refinements on annotated `let` bindings, division
by zero, and termination.

### Strictness levels

- `strict` and `proven`: an unproven obligation fails the build. The two levels
  behave the same in 0.1, because there is no proof language yet.
- `checked`: an unproven obligation is kept as a runtime check, and the function
  must declare the `abort` effect. A contract with a confirmed counterexample is
  rejected at every level.

## Not in 0.1

Records, sum types and pattern matching; collections and text; loops and local
mutation; ownership, regions and the `allocates` clause; traits; concurrency;
effect handlers; supplied proofs; the code store; compilation to native code.
`eval` is the only way to run a program.

## First measurements

From `scripts/bench.sh` on the five example modules (15 runs each, one machine):

| Module | Obligations | Proven | Runtime-checked | Failed | Median check time |
| --- | --- | --- | --- | --- | --- |
| `bank` | 17 | 17 | 0 | 0 | 11 ms |
| `math` | 27 | 27 | 0 | 0 | 17 ms |
| `effects` | 1 | 1 | 0 | 0 | 9 ms |
| `bank_bug` (two planted bugs) | 7 | 4 | 0 | 3 | 8 ms |
| `checked` | 9 | 8 | 1 | 0 | 2,017 ms |

What these numbers do and do not show:

- The examples are small integer programs written alongside the checker. They
  show the pipeline works. They are **not** evidence about real-world code.
- Check time is dominated by starting the solver, about 8 ms. A whole module is
  re-checked on every run, since there is no incremental checking yet.
- One obligation the solver cannot decide costs the full timeout, 2 seconds by
  default. This is the main threat to the 100 ms target, and it is why cached
  proof certificates matter.

## Building

Requires Rust (1.75 or later) and the `z3` solver on the `PATH`. The solver
path can also be given with `--z3` or the `ATTESA_Z3` environment variable.

```
cargo build --release
cargo test --release
scripts/bench.sh
```

The checker has no Rust dependencies outside the standard library.

## Layout

| Path | Contents |
| --- | --- |
| `src/lexer.rs`, `src/parser.rs`, `src/ast.rs` | Source text to syntax tree |
| `src/verify.rs` | Type and effect checking, proof obligations, strictness policy |
| `src/smt.rs` | Running the solver and reading its answers |
| `src/interp.rs` | Interpreter for examples and counterexample replay |
| `src/main.rs` | Command line and output formats |
| `examples/` | Example modules, including two that are meant to fail |
| `tests/` | End-to-end tests over the examples |

## Next steps

1. Records, sum types and exhaustive `match`, so realistic data can be modelled.
2. Loops with invariants, and local mutation.
3. Incremental checking with cached results per definition.
4. A task set for AI models: given the specification and this checker, how often
   do they produce verified programs?
