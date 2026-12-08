# Attesa

Attesa is a programming language for software that is written mostly by AI and
reviewed by people. Every function states its contract, its effects and its
resource use, and the compiler proves the body against them.

This repository holds the **prototype checker**, version 0.2. It covers a small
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

## Language subset in 0.2

| Area | Supported |
| --- | --- |
| Types | `Int` (unbounded), `Bool`, refinement types (`type Money = Int where self >= 0`) |
| Records | `type Account = { id: Int, balance: Money }`, field access, `with` updates, an optional `where` condition on the whole record |
| Sum types | `type E = \| A \| B { x: Int }`, with exhaustive `match` |
| Functions | Parameters, a return type, an expression body with `let`, `if`/`else` and `match` |
| Contracts | `intent`, `effects`, `requires`, `ensures`, `ensures(checked)`, `decreases`, `examples` |
| Spec functions | `spec fn`: callable only from contracts, and transparent to the prover |
| Recursion | Self-recursion, with termination proven from `decreases` |
| Effects | Declared effect lists, checked at every call; `extern fn` for effectful primitives |
| Strictness | `level: strict`, `proven` or `checked`, per module |

Obligations the checker raises: postconditions, return-type refinements,
preconditions at call sites, refinements on record and variant fields when a
value is built or updated, record conditions, refinements on annotated `let`
bindings, division by zero, and termination.

An ordinary function is opaque to its callers: they may rely on its contract
and nothing else, so its body can change without breaking them. A `spec fn` is
the exception, which is what lets a contract say `length(result) == length(r) + by`.

`examples/transfer.atsa` is the transfer example from section 2 of the design
specification. It uses a module-specific `TransferResult` type in place of
`Result<T, E>`, because generic types are not implemented yet.

### Strictness levels

- `strict` and `proven`: an unproven obligation fails the build. The two levels
  behave the same in 0.2, because there is no proof language yet.
- `checked`: an unproven obligation is kept as a runtime check, and the function
  must declare the `abort` effect. A contract with a confirmed counterexample is
  rejected at every level.

### Two layout rules

The prototype's grammar ignores line breaks, with two exceptions that keep it
unambiguous:

- The `(` of a call and the `{` of a record literal must be on the same line as
  the name before them.
- A function body's `{` starts a new line.

## Not in 0.2

Generic types (so no `Option<T>`, `Result<T, E>` or collections); recursive
types; text; loops and local mutation; ownership, regions and the `allocates`
clause; traits; concurrency; effect handlers; supplied proofs; the code store;
compilation to native code. `eval` is the only way to run a program.

## Measurements so far

From `scripts/bench.sh` on the eight example modules (15 runs each, one machine):

| Module | Obligations | Proven | Runtime-checked | Failed | Median check time |
| --- | --- | --- | --- | --- | --- |
| `bank` | 17 | 17 | 0 | 0 | 9 ms |
| `math` | 27 | 27 | 0 | 0 | 16 ms |
| `transfer` | 18 | 18 | 0 | 0 | 14 ms |
| `shapes` | 10 | 10 | 0 | 0 | 14 ms |
| `effects` | 1 | 1 | 0 | 0 | 8 ms |
| `bank_bug` (two planted bugs) | 6 | 4 | 0 | 2 | 8 ms |
| `shapes_bug` (three planted bugs) | 6 | 3 | 0 | 3 | 13 ms |
| `checked` | 9 | 8 | 1 | 0 | 2,015 ms |

What these numbers do and do not show:

- The examples are small programs written alongside the checker. They show the
  pipeline works. They are **not** evidence about real-world code.
- Check time is dominated by starting the solver, about 8 ms. A whole module is
  re-checked on every run, since there is no incremental checking yet. The first
  run after a build can take over a second while the solver loads from disk.
- One obligation the solver cannot decide costs the full timeout, 2 seconds by
  default. This is the main threat to the 100 ms target, and it is why cached
  proof certificates matter.
- When a function has a confirmed failure, later unproven obligations in the
  same function are deferred and left out of the counts, because they are
  usually the same mistake seen again downstream.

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
| `src/ctx.rs` | Lookup tables for functions, types and variants |
| `src/verify.rs` | Type and effect checking, proof obligations, strictness policy |
| `src/smt.rs` | Running the solver and reading its answers |
| `src/interp.rs` | Interpreter for examples and counterexample replay |
| `src/main.rs` | Command line and output formats |
| `examples/` | Example modules, including three that are meant to fail |
| `tests/` | End-to-end tests over the examples |

## Next steps

1. Loops with invariants, and local mutation. This is where automatic proof
   usually gets hard.
2. Generic types, so `Option`, `Result` and collections can be written.
3. A task set for AI models: given the specification and this checker, how often
   do they produce verified programs?
4. Incremental checking with cached results per definition.
