# Attesa

Attesa is a programming language for software that is written mostly by AI and
reviewed by people. Every function states its contract, its effects and its
resource use, and the compiler proves the body against them.

This repository holds the **prototype checker**, version 0.8. It covers a small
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

## Language subset in 0.8

| Area | Supported |
| --- | --- |
| Types | `Int` (unbounded), `Bool`, `F64`, refinement types (`type Money = Int where self >= 0`) |
| Arrays | `Array<T>` and `Array<T, n>`, literals, indexing, element assignment, `len` and `fill` |
| Sizes in types | Size parameters on functions, aliases and records: `fn dot<n: Size>(a: Vector<n>, b: Vector<n>)` |
| Operators | `impl Add for Vector { fn add(...) }` for `+ - * /` and unary `-`; `float(n)` converts an `Int` |
| Records | `type Account = { id: Int, balance: Money }`, field access, `with` updates, an optional `where` condition on the whole record |
| Sum types | `type E = \| A \| B { x: Int }`, with exhaustive `match` |
| Type parameters | Generic records, sum types and functions: `type Option<T> = \| Some { value: T } \| None`, `fn first<T, n: Size>(a: Array<T, n>) -> Option<T>` |
| Functions | Parameters, a return type, a body of statements ending in a value |
| Statements | `let`, `var`, assignment, `if` with or without `else`, `while` with `invariant` and `decreases` |
| Contracts | `intent`, `effects`, `requires`, `ensures`, `ensures(checked)`, `decreases`, `examples` |
| Spec functions | `spec fn`: callable only from contracts, transparent to the prover, and may be recursive |
| Quantifiers | `forall i in 0..n: ...` and `exists i in 0..n: ...` in contracts |
| Recursion | Self-recursion, with termination proven from `decreases` |
| Effects | Declared effect lists, checked at every call; `extern fn` for effectful primitives |
| Strictness | `level: strict`, `proven` or `checked`, per module |

Obligations the checker raises: postconditions, return-type refinements,
preconditions at call sites, refinements on record and variant fields when a
value is built or updated, record conditions, refinements on annotated `let`
and `var` bindings, loop invariants (on entry and after each pass), array
lengths, index bounds, division by zero, and termination of recursion and loops.

### Vectors, matrices and sizes

```
type Vector<n: Size> = Array<F64, n>
type Matrix<m: Size, n: Size> = Array<Vector<n>, m>

pub fn multiply<m: Size, k: Size, n: Size>(a: Matrix<m, k>, b: Matrix<k, n>) -> Matrix<m, n>
```

- **A length is part of a type.** Passing a `Vector<4>` where a `Vector<3>` is
  expected is an error, with the offending values shown.
- **Size parameters are worked out at each call** from the lengths of the
  arguments. Each one must therefore be the length of some array parameter.
- **Sizes are numbers to the prover**, so `Array<Int, n + 1>` and
  `Array<Int, 1 + n>` are the same type.
- **Every index is proven in range.** There are no bounds checks left to run.
- **A `var` with a sized type keeps its shape.** Declaring
  `var out: Matrix<m, n>` is enough for the checker to re-prove the shape on
  every assignment, so loops over matrices need no shape invariants.

`examples/vectors.atsa` has dot product, vector addition, transpose and matrix
multiplication, all fully proven.

### Operators

```
impl Mul for Matrix {
  fn mul<m: Size, n: Size>(a: Matrix<m, n>, x: Vector<n>) -> Vector<m>
    effects: none
  { ... }
}

pub fn predict<m: Size, n: Size>(weights: Matrix<m, n>, bias: Vector<m>, x: Vector<n>) -> Vector<m>
  effects: none
{
  weights * x + bias
}
```

An `impl` block defines one operator for one pair of operand types, using the
traits `Add`, `Sub`, `Mul`, `Div` and `Neg`. Which function an operator means
is settled during type checking. From there it is an ordinary call, so its
shapes, preconditions and effects are checked like any other. Operators on
`Int` and `F64` are built in and cannot be redefined. General traits, with
laws and generic bounds, are not implemented.

`examples/linear.atsa` defines vector and matrix operators and a small linear
model on top of them.

### Contracts about array contents

```
pub fn running_total<n: Size>(a: Array<Int, n>) -> Array<Int, n>
  ensures: forall i in 0..n: result[i] == sum_to(a, i + 1)
```

`forall` and `exists` range over whole numbers, so a contract can say what
every element of an array holds. Because the ranges are finite they can also
be run, which keeps such contracts checkable at runtime.

A spec function is a real function to the prover: two calls with equal
arguments are known to be equal, and its definition is supplied as an axiom
that unfolds once per application. That is what makes a recursive definition
such as `sum_to` usable in a loop invariant.

Three guards keep those axioms from proving false claims:

- a function is verified without its own axioms;
- functions that call each other in a cycle are rejected, since termination is
  only proven for a function calling itself;
- if a spec function fails to verify, every function that relies on it is
  reported as untrusted.

`examples/contents.atsa` has sum, running total, largest element, linear
search and a sortedness test, each with a complete contract. This closes the
gap found by the first AI-author test (see `eval/RESULTS.md`).

### Sized records

```
type Matrix<m: Size, n: Size> = {
  cols: Int,
  rows: Array<Vector<n>, m>,
} where self.cols == n

pub fn zeros(r: Int, c: Int) -> Matrix<r, c>
```

A record can take size parameters. A parameter is read off a value either as
the length of an array field or from a field that the record's condition
equates to it, as `cols` is here. That matters for matrices: written as rows
alone, a matrix with no rows would have no column count, and proofs about
generic code would fail whenever a dimension might be zero. With the count
stored, `examples/matrix.atsa` proves a three-matrix product for every size.

- **A size can be an ordinary value.** A return type may use the function's
  parameters as sizes, so `zeros(2, 3)` is a `Matrix<2, 3>`.
- **A sized record is checked where it meets a declared type**, not where it is
  built, because its sizes are not known until then. A matrix built with rows
  that do not match its column count is rejected at its first use as a
  `Matrix<m, n>`.
- **Records that hold floats or arrays can be compared** with `==`, field by
  field.

### Type parameters

```
type Option<T> =
  | Some { value: T }
  | None

pub fn first<T, n: Size>(a: Array<T, n>) -> Option<T>
  ensures: n == 0 implies result == None
  ensures: n >= 1 implies result == Some { value: a[0] }
{
  if n == 0 { None } else { Some { value: a[0] } }
}
```

Records, sum types and functions take type parameters. The checker expands
each generic definition into one concrete copy per set of type arguments it is
used at (`first<Int>`, `first<Bool>`) and verifies every copy, so nothing is
assumed about `T` that is not true of the type it stands for. Type arguments
are never written at a call or a constructor: they are worked out from the
arguments, or from the type the surroundings expect, which is how a bare
`None` gets its type. Where neither settles it, the checker asks for a type
annotation.

Three consequences of expanding by copy:

- A generic body is also type-checked once with `T` unknown, so `x + 1` on a
  `T` is rejected even if the function is only ever used at `Int`.
- A contract is proven separately at each type, so a copy can fail at one
  type and pass at another.
- A generic function that nothing uses is verified with `Int` standing for
  each type parameter.

Lengths are not tracked inside a type argument: `Option<Array<Int, 3>>` is
`Option<Array<Int>>`.

### Floating-point numbers

`F64` values are opaque to the prover. It proves shapes, bounds and effects for
code that uses floats, and nothing about the results of float arithmetic.
Contracts about those results need the `checked` level. `Int` and `F64` cannot
be mixed in arithmetic.

`==` on floats means "the same value", not the IEEE comparison:

| | `a == b` | `ieee_eq(a, b)` |
| --- | --- | --- |
| NaN and NaN | true | false |
| `0.0` and `-0.0` | false | true |
| anything else | the same as IEEE | IEEE |

This makes `==` reflexive, so the prover can show that a float was passed on,
stored or returned unchanged, and generic code proves at `F64` as it does at
`Int`. It is also what keeps the prover honest: it reasons that equal inputs
give equal results, which is false for the IEEE comparison (`1.0 / 0.0` and
`1.0 / -0.0` differ). `<` and `<=` are the IEEE comparisons.

### When the solver cannot decide

For an obligation the solver neither proves nor refutes, the checker runs the
function on a few hundred small generated inputs. A run that breaks the
contract is a real counterexample and is reported as one. This matters most
for arrays, where the solver often answers "unknown" for a false claim.

### Clauses that have no value

A contract clause such as `ensures: a[0] == result` has no value when `a` is
empty. The solver treats a read outside an array as some unknown number, so
left alone it could even prove such a clause (`a[0] == a[0]`). The checker
therefore raises a proof obligation for every read inside a function's own
`requires`, `ensures` and `invariant` clauses: an index must be in range, a
divisor must not be zero, and a spec function must be called within its
`requires`. `and`, `or`, `implies`, `if` and `match` guard what follows them,
and a quantifier's range guards its body.

A read that can fail is reported as `E0407` with an input that shows it. The
`requires` clauses of a function are treated as one set: a clause may rely on
another, whichever is written first.

### Loops

```
var total = 0
var i = 0
while i < n
  invariant: 0 <= i and i <= n
  invariant: 2 * total == i * (i - 1)
  decreases: n - i
{
  total = total + i
  i = i + 1
}
```

A loop is checked without unrolling it. The checker proves each invariant holds
when the loop starts and is preserved by one pass from any state that satisfies
it. After the loop, the only things known about the changed variables are the
invariants and that the condition is false. An invariant that is true but says
too little therefore leads to "not proven", not to a counterexample.

Three rules keep mutation local and easy to follow:

- Only a `var` can be assigned, never a parameter or a `let`.
- An expression used for its value cannot assign a variable declared outside it.
- A name cannot be reused while it is in scope.

An ordinary function is opaque to its callers: they may rely on its contract
and nothing else, so its body can change without breaking them. A `spec fn` is
the exception, which is what lets a contract say `length(result) == length(r) + by`.

`examples/transfer.atsa` is the transfer example from section 2 of the design
specification. It uses a module-specific `TransferResult` type in place of
`Result<T, E>`, because generic types are not implemented yet.

### Strictness levels

- `strict` and `proven`: an unproven obligation fails the build. The two levels
  behave the same in 0.8, because there is no proof language yet.
- `checked`: an unproven obligation is kept as a runtime check, and the function
  must declare the `abort` effect. A contract with a confirmed counterexample is
  rejected at every level.

### Two layout rules

The prototype's grammar ignores line breaks, with two exceptions that keep it
unambiguous:

- The `(` of a call and the `{` of a record literal must be on the same line as
  the name before them.
- A function body's `{` starts a new line.

## Not in 0.8

Size parameters on sum types; type parameters on aliases and operators;
bounds on type parameters; general traits; indexing defined by an impl; slices;
conversion from `F64` to `Int`; recursive types; text; `for` loops;
assignment to a single field; ownership, regions and the `allocates`
clause; traits; concurrency; effect handlers; supplied proofs; the code store;
compilation to native code. `eval` is the only way to run a program.

## Measurements so far

From `scripts/bench.sh` on the seventeen example modules (15 runs each, one machine):

| Module | Obligations | Proven | Runtime-checked | Failed | Median check time |
| --- | --- | --- | --- | --- | --- |
| `bank` | 17 | 17 | 0 | 0 | 14 ms |
| `math` | 27 | 27 | 0 | 0 | 19 ms |
| `transfer` | 18 | 18 | 0 | 0 | 17 ms |
| `shapes` | 12 | 12 | 0 | 0 | 16 ms |
| `loops` | 45 | 45 | 0 | 0 | 24 ms |
| `vectors` | 83 | 83 | 0 | 0 | 34 ms |
| `linear` | 64 | 64 | 0 | 0 | 22 ms |
| `matrix` | 77 | 77 | 0 | 0 | 40 ms |
| `contents` | 154 | 154 | 0 | 0 | 55 ms |
| `effects` | 1 | 1 | 0 | 0 | 11 ms |
| `bank_bug` (two planted bugs) | 6 | 4 | 0 | 2 | 12 ms |
| `shapes_bug` (three planted bugs) | 7 | 4 | 0 | 3 | 14 ms |
| `loops_bug` (four planted bugs) | 23 | 19 | 0 | 4 | 450 ms |
| `vectors_bug` (six planted bugs) | 70 | 64 | 0 | 6 | 45 ms |
| `matrix_bug` (five planted bugs) | 52 | 47 | 0 | 5 | 123 ms |
| `contents_bug` (seven planted bugs) | 55 | 48 | 0 | 7 | 38 ms |
| `generics` | 69 | 69 | 0 | 0 | 37 ms |
| `generics_bug` (five planted bugs) | 18 | 13 | 0 | 5 | 21 ms |
| `undefined_bug` (four clauses with no value) | 32 | 28 | 0 | 4 | 24 ms |
| `undefined_proof_bug` (six clauses with no value) | 30 | 24 | 0 | 6 | 20 ms |
| `guide_patterns` | 115 | 115 | 0 | 0 | 46 ms |
| `checked` | 9 | 8 | 1 | 0 | 2,017 ms |

What these numbers do and do not show:

- The examples are small programs written alongside the checker. They show the
  pipeline works. They are **not** evidence about real-world code.
- Check time is dominated by starting the solver, about 8 ms. A whole module is
  re-checked on every run, since there is no incremental checking yet. The first
  run after a build can take over a second while the solver loads from disk.
- One obligation the solver cannot decide costs the full timeout, 2 seconds by
  default. This is the main threat to the 100 ms target, and it is why cached
  proof certificates matter.
- `loops_bug` is slow because one of its bugs is a loop that never ends. The
  checker runs it to a step limit to gather evidence, which takes about 400 ms.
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
| `src/generic.rs` | Expanding generic types and functions into concrete copies |
| `src/verify.rs` | Type and effect checking, proof obligations, strictness policy |
| `src/smt.rs` | Running the solver and reading its answers |
| `src/interp.rs` | Interpreter for examples and counterexample replay |
| `src/main.rs` | Command line and output formats |
| `examples/` | Example modules, including ten that are meant to fail |
| `tests/` | End-to-end tests over the examples |
| `docs/guide.md` | A guide to writing Attesa, for an author new to the language |
| `eval/` | The AI-author test: tasks, harness and results |

## Next steps

1. A third AI-author test, once the harness keeps reference solutions out of
   the authors' reach and records their commands independently. See
   `eval/RESULTS-hard.md`.
2. Calling existing numerical libraries through trusted interop, with shapes
   proven at the boundary.
3. Incremental checking with cached results per definition.
