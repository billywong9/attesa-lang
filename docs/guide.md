# Writing Attesa: a guide to the prototype (version 0.8)

Attesa is a language in which every function states a contract and a checker
proves the body against it. This guide covers what the prototype checker
accepts. It is complete: anything not described here is not in the language.

## 1. Running the checker

```
attesa check file.atsa            # verify a module
attesa check file.atsa --verbose  # also list everything that was proven
attesa eval  file.atsa "f(1, 2)"  # run an expression
```

`check` prints one line per function (`proven`, `checked` or `FAILED`), then
any diagnostics, then `OK` or `FAILED`. A diagnostic names the clause that
failed and, where it can, shows a counterexample: inputs for which the
function really does break its contract.

## 2. A complete module

```
module bank
  level: proven

type Money = Int where self >= 0

type Account = {
  id: Int,
  balance: Money,
}

type Outcome =
  | Paid { account: Account }
  | Refused { shortfall: Money }

pub fn withdraw(account: Account, amount: Money) -> Outcome
  intent:  "Take an amount from an account, or say how much is missing."
  effects: none
  ensures: match result {
             Paid { account: after } => after.balance == account.balance - amount,
             Refused { shortfall } => shortfall == amount - account.balance,
           }
  examples:
    withdraw(Account { id: 1, balance: 50 }, 20) == Paid { account: Account { id: 1, balance: 30 } }
{
  if amount <= account.balance {
    Paid { account: account with { balance: account.balance - amount } }
  } else {
    Refused { shortfall: amount - account.balance }
  }
}
```

A file is: an optional `module name` line, an optional `level:` line, then
type definitions and functions in any order. Comments start with `//`.

## 3. Types

| Type | Written | Notes |
| --- | --- | --- |
| Whole number | `Int` | Unbounded. Literals: `0`, `42`, `1_000` |
| Truth value | `Bool` | `true`, `false` |
| Floating point | `F64` | Literals need digits on both sides of the point: `0.0`, `2.5` |
| Array | `Array<T>` or `Array<T, n>` | `n` is the length, any whole-number expression |

### Refinement types

```
type Natural = Int where self >= 0
type Percent = Int where 0 <= self and self <= 100
```

A refinement narrows a type with a condition on `self`. Wherever a value is
used as a `Percent`, the checker proves the condition. Wherever a `Percent`
is received, the condition may be relied on.

### Records

```
type Range = {
  low: Int,
  high: Int,
} where self.low <= self.high
```

- Build one with `Range { low: 1, high: 5 }`. Every field must be given.
- Read a field with `r.low`.
- Make a changed copy with `r with { high: 9 }`.
- The optional `where` condition must hold for every value of the type.

### Sum types and `match`

```
type Shape =
  | Square { side: Natural }
  | Rectangle { width: Natural, height: Natural }
  | Dot
```

- A sum type starts with `|`. Type and variant names start with a capital letter.
- Build a variant with `Square { side: 3 }`, or just `Dot` if it has no fields.
- Take one apart with `match`, which must cover every variant:

```
match s {
  Square { side } => side * side,
  Rectangle { width: w, height: h } => w * h,
  Dot => 0,
}
```

A pattern names the fields it wants. `side` binds the field to the name
`side`; `width: w` binds the field `width` to the name `w`. `_` matches any
remaining variants. Arms are separated by commas.

### Arrays and sizes

```
type Vector<n: Size> = Array<F64, n>
type Matrix<m: Size, n: Size> = Array<Vector<n>, m>   // m rows of n numbers
```

- A literal is `[1, 2, 3]`. It cannot be empty: use `fill(0, value)`, which
  also works in `examples`, as in `all_positive(fill(0, 0)) == true`. The
  value only fixes the element type.
- `fill(count, value)` makes an array of `count` copies. `count` must be
  proven not negative.
- Each copy is separate: after `var m: Array<Array<Int, n>, n> = fill(n, fill(n, 0))`,
  assigning `m[i][i] = 1` changes one row only.
- `len(a)` is the length. `a[i]` reads an element, and `a[i][j]` an element of
  an array of arrays.
- Every index must be proven to be in range, `0 <= i` and `i < len(a)`.
- `Array<Int, 3>` and `Array<Int, 4>` are different types. A length can be any
  whole-number expression, and lengths are compared as numbers, so
  `Array<Int, n + 1>` and `Array<Int, 1 + n>` are the same.

A function can take **size parameters**:

```
pub fn add<n: Size>(a: Vector<n>, b: Vector<n>) -> Vector<n>
```

- A size parameter is not passed. Its value is the length of the matching
  argument, so each one must be the length of some array parameter.
- Inside the function a size parameter is an ordinary `Int` that is known to
  equal that length. Use it in loops and contracts: `while i < n`.
- A return type can also use the ordinary parameters as sizes:
  `fn zeros(n: Int) -> Array<Int, n>`.

A record can take size parameters too. Each must be the length of an array
field or be equated to a field by the record's condition:

```
type Table<n: Size> = {
  count: Int,
  values: Array<Int, n>,
} where self.count == n
```

### Type parameters

A record, a sum type or a function can be written once for any type:

```
type Option<T> =
  | Some { value: T }
  | None

type Pair<A, B> = {
  first: A,
  second: B,
}

pub fn unwrap_or<T>(o: Option<T>, fallback: T) -> T
  ensures: match o {
             Some { value } => result == value,
             None => result == fallback,
           }
{
  match o {
    Some { value } => value,
    None => fallback,
  }
}

pub fn first<T, n: Size>(a: Array<T, n>) -> Option<T>
```

- Type parameters start with a capital letter and come before any size
  parameters: `<T, n: Size>`.
- Where a type is written, give the type arguments: `Option<Int>`,
  `Pair<Int, Bool>`, `Option<Option<Int>>`. `Option` alone is an error.
- Where a value is built or a function is called, never write them:
  `Some { value: 3 }`, `unwrap_or(o, 0)`. The checker works them out from
  the arguments.
- A value that does not show its own type takes it from its surroundings:
  `None` is an `Option<Int>` when it is returned from a function that
  returns one, assigned to a variable of that type, passed where one is
  expected, compared with one using `==`, or is the other branch of an `if`
  that produces one.
- If nothing settles the type, the checker says so. Add an annotation:
  `var best: Option<Int> = None`.
- All a generic function may do with a value of type `T` is pass it on, store
  it and compare it with `==`. Arithmetic on a `T` is a type error.
- The checker makes one copy of a generic function for each type it is used
  at and verifies each copy. Its report names them: `unwrap_or<Int>`.
- Lengths are not tracked inside a type argument: `Option<Array<Int, 3>>` is
  the same type as `Option<Array<Int>>`.

## 4. Functions

```
pub fn name<n: Size>(param: Type, other: Type) -> ReturnType
  intent:    "One sentence saying what it is for."
  effects:   none
  requires:  condition the caller must establish
  ensures:   condition that holds afterwards, using result
  decreases: whole-number measure that shrinks on each recursive call
  examples:
    name(1, 2) == 3
    name(0, 0) == 0
{
  body
}
```

- All clauses are optional and may come in any order. `requires` and
  `ensures` may each appear several times.
- `pub` marks a public function. A public function without `intent` or
  `examples` gets a warning, which does not fail the check. A function
  without `pub` gets no such warning.
- `decreases` takes any whole-number expression, including a conditional:
  `decreases: if found { 0 } else { n - i }`.
- In `ensures`, `result` is the returned value.
- `examples` is a list of conditions, each run when the module is checked.
- There is no `return`. The value of a function is the last expression in its
  body.
- Put the opening `{` of the body on a line of its own.
- Parameters cannot be changed.

### Other kinds of function

- `spec fn` is a function used only inside contracts: it cannot be called
  from ordinary code. Unlike an ordinary function, the checker can see inside
  it, so it is the way to give a contract a vocabulary of its own. It must have
  no effects and no loops, and may call only other spec functions. It may call
  itself, with a `decreases` clause.
- `extern fn` has a contract and no body. It stands for something outside the
  language, and its contract is taken on trust.

### How calls are checked

An ordinary function is a closed box to its callers. At a call, the checker
proves the callee's `requires` and parameter types, and afterwards knows only
the callee's `ensures` and return type. It does **not** look at the callee's
body. If a caller needs a fact about a result, the callee's contract has to
state it.

### Recursion

A function may call itself if it has a `decreases` clause. The checker proves
the measure is not negative and is smaller at each recursive call. Two
functions that call each other are not supported.

### Effects

`effects: none` (the default) means the function touches nothing outside
itself. Otherwise list effects: `effects: [io.sensor, time.now]`. A function
may only call functions whose effects it also declares.

## 5. Statements and expressions

A body, and any `{ ... }` block, is a sequence of statements followed by an
optional final expression, which is the block's value.

| Form | Meaning |
| --- | --- |
| `let x = e` | Name a value. It never changes. |
| `let x: Natural = e` | The same, proving `e` fits the type. |
| `var x = e` | A variable that can be assigned. |
| `var x: Natural = e` | A variable that always holds a `Natural` (see section 6). An array variable can start as a copy of a parameter: `var out: Array<Int, n> = a`. |
| `x = e` | Assign a variable. |
| `a[i] = e`, `a[i][j] = e` | Assign one element of an array variable. |
| `if c { ... }` | Statement form: no value, `else` optional, `else if` allowed. It may be followed by the block's final expression. |
| `if c { a } else { b }` | Expression form: both branches give a value. `else if` is allowed. Braces are always needed: there is no `then`. |
| `while c ... { ... }` | Loop (see section 6). |
| `match e { ... }` | See section 3. |

Operators, from loosest to tightest:

| Operators | Notes |
| --- | --- |
| `implies` | `a implies b` is true unless `a` is true and `b` is false |
| `or` | |
| `and` | |
| `not` | |
| `==` `!=` `<` `<=` `>` `>=` | Not chained: write `0 <= i and i < n` |
| `+` `-` | |
| `*` `/` `%` | On `Int`, `/` rounds down for a positive divisor and `%` is never negative. The divisor must be proven non-zero. |
| unary `-` | |

There is no `&&`, `||` or `!`. Built-in functions are `len`, `fill`,
`float` (which converts an `Int` to an `F64`) and `ieee_eq` (see
"Floating-point numbers" in section 6).

### `forall` and `exists`

```
forall i in 0..n: a[i] >= 0
exists i in 0..n: a[i] == wanted
```

- The range starts at the first number and stops before the second, so
  `0..n` covers every index of an array of length `n`.
- `..` binds more loosely than arithmetic: `1..n - 1` is the range from `1`
  to `n - 1`.
- Over an empty range, such as `0..0`, `forall` is true and `exists` is
  false. This is why a `forall k in 0..i` invariant holds before the first
  pass, when `i` is `0`.
- They are allowed only in contracts (`requires`, `ensures`, `invariant`,
  `where`) and in spec functions.
- The condition runs as far to the right as it can. Wrap the whole thing in
  parentheses to use it inside a larger condition:
  `result == (forall i in 0..n: a[i] > 0)`.
- Because the condition runs to the right, `p implies forall i in 0..n: q`
  needs no parentheses, but `(exists i in 0..n: q) implies p` does.
- One can sit inside another: `forall i in 0..n: forall j in 0..i: a[j] <= a[i]`.
- Inside one, only spec functions and the built-ins can be called.

### Rules that differ from other languages

- **A name cannot be reused** while it is in scope. A `let`, a `var` or a
  pattern cannot take the name of a parameter or of an earlier local.
- **Only a `var` can be assigned.**
- **An expression used for its value cannot assign** a variable declared
  outside it. Assign in a statement instead.
- **Statements are separated by line breaks**, with no semicolons.
- **A call's `(`, an index's `[` and a record literal's `{` must be on the same
  line as the name before them.**
- **In the condition of `if` or `while`, or the subject of `match`, wrap a
  record literal in parentheses.**
- `Int` and `F64` cannot be mixed. Use `float(i)`.
- `==` works on numbers, booleans, records, arrays and sum types. The one
  exception is a sum type that holds arrays.

## 6. What the checker proves, and how to help it

For each function the checker proves:

- every `ensures`, and that the result fits the return type;
- at each call, the callee's `requires` and parameter types;
- every refinement, wherever a value is given a refined type;
- every array index is in range, and every divisor is non-zero;
- every loop invariant, and that every loop and recursion ends.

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

- A loop needs a `decreases` measure: a whole number that is not negative and
  gets smaller on every pass.
- An `invariant` is a condition that holds before the first pass and after
  every pass. The checker proves both.
- **After a loop, the checker knows only the invariants and that the condition
  is false.** It forgets everything else about the variables the loop assigns.
  The same holds at the start of each pass. If a later proof needs a fact
  about such a variable, an invariant must state it.
- A variable the loop does not assign keeps everything known about it.
- An invariant that is true but says too little leads to "could not be
  proven", not to a counterexample. Strengthen it.
- The usual invariant for a counting loop bounds the counter, as in
  `0 <= i and i <= n`, and relates the running result to the counter.

### Contracts about what an array holds

To say what every element of a result is, use `forall` in the `ensures`, and
carry the same statement through the loop as an invariant, with the loop
counter as the upper end of the range:

```
spec fn sum_to<n: Size>(a: Array<Int, n>, k: Int) -> Int
  requires:  0 <= k and k <= n
  decreases: k
{
  if k == 0 { 0 } else { sum_to(a, k - 1) + a[k - 1] }
}

pub fn running_total<n: Size>(a: Array<Int, n>) -> Array<Int, n>
  effects: none
  ensures: forall i in 0..n: result[i] == sum_to(a, i + 1)
{
  var out: Array<Int, n> = a
  var sum = 0
  var i = 0
  while i < n
    invariant: 0 <= i and i <= n
    invariant: sum == sum_to(a, i)
    invariant: forall k in 0..i: out[k] == sum_to(a, k + 1)
    decreases: n - i
  {
    sum = sum + a[i]
    out[i] = sum
    i = i + 1
  }
  out
}
```

- The invariant covers the elements done so far, `0..i`. When the loop ends,
  `i == n` turns it into the `ensures`.
- If a proof needs to know that elements the loop has not reached yet are
  unchanged, say so in a second invariant, such as
  `forall k in i..n: out[k] == 0`.
- A recursive spec function such as `sum_to` gives a name to a quantity the
  contract needs. The checker unfolds its definition one step wherever it is
  applied, which is what a step of a loop needs.

### Indexes and spec functions inside contracts

A contract clause must have a value for every input the function accepts. A
clause that reads outside an array, divides by zero or calls a spec function
outside its `requires` is reported as `E0407`, with an input that shows it.
Guard such a clause with `implies`, `and` or `or`, which read their right
side only when the left side leaves the answer open. `if` and `match` guard
their branches the same way, and a quantifier's range guards its body, so
`forall i in 0..n: a[i] >= 0` needs no guard. One `requires` clause may rely
on another, in either order.

```
ensures:   n >= 2 implies result[0] == a[n - 1]
invariant: i >= 1 implies best == max_to(a, i)     // max_to requires 1 <= k
```

### A Boolean result that equals a `forall`

Carry the same equation through the loop. The checker proves it in both
directions on each pass:

```
pub fn all_positive<n: Size>(a: Array<Int, n>) -> Bool
  ensures: result == (forall i in 0..n: a[i] > 0)
{
  var ok = true
  var i = 0
  while i < n
    invariant: 0 <= i and i <= n
    invariant: ok == (forall k in 0..i: a[k] > 0)
    decreases: n - i
  {
    if a[i] <= 0 {
      ok = false
    }
    i = i + 1
  }
  ok
}
```

### Stopping a loop early

There is no `break`. Put the stopping condition in the loop's condition, and
give a measure that is still valid on the pass that stops:

```
var at = -1
var i = 0
while i < n and at == -1
  invariant: 0 <= i and i <= n
  invariant: at == -1 implies forall k in 0..i: a[k] != wanted
  invariant: at != -1 implies 0 <= at and at < n and a[at] == wanted
  decreases: if at == -1 { n - i } else { 0 }
{
  if a[i] == wanted {
    at = i
  } else {
    i = i + 1
  }
}
```

### Proving an `exists`

The checker does not search for the index that makes an `exists` true. Keep
it in a variable, a witness, and state in an invariant what is true at that
index. `exists` then follows from the witness:

```
// ensures: exists i in 0..n: a[i] == result      (with requires: n >= 1)
var best = a[0]
var w = 0
...
  invariant: 0 <= w and w < n and a[w] == best
```

The same holds across a call: a caller can use an `exists` from a callee's
`ensures`, and can prove one of its own only from a value it can name.

### Nested loops

An inner loop sits inside the body of an outer one. Variables the inner loop
does not assign, including the outer counter, keep what is known about them,
so the inner loop does not repeat the outer loop's invariants. A `var`
declared with a sized type, including an alias such as `Matrix<m, n>`, keeps
its shape through both loops, and `a[i][j]` is in range whenever `i < m` and
`j < n`.

### Declared types on variables

A `var` declared with a type keeps that type for good:

```
var out: Array<Natural, n> = fill(n, 0)
```

The checker proves the type again at every assignment to `out`, and in return
knows it everywhere, including inside and after loops. No invariant is needed
to say that `out` still has length `n` or that its elements are still
`Natural`. This is the normal way to build an array result in a loop.

### Floating-point numbers

The checker knows nothing about the result of float arithmetic. It proves
lengths, indices and effects for code that uses floats, and cannot prove a
claim such as `result == x * 2.0` or `result >= 0.0`.

`==` on floats means "the same value". It differs from the usual float
comparison in two cases: NaN equals NaN, and `0.0` does not equal `-0.0`. So
the checker can prove that a float is passed on unchanged (`result == x`,
`out[i] == a[i]`), which is often all a contract needs. The usual comparison
is the built-in `ieee_eq(a, b)`, about which nothing can be proven.

### Arithmetic limits

Sums, comparisons and multiplication by a constant are always handled.
Multiplying two variables usually works too, including identities such as
`2 * total == i * (i - 1)`, but is not guaranteed. If such a proof fails,
state the relationship in its simplest form, for example
`product == done * b`. There is no need to add helper variables in advance.

### Names

A name bound by a pattern inside a contract clause belongs to that clause
only. It is not in scope in the body or in other clauses, so it can be used
again there.

## 7. Diagnostics

| Code | Meaning | What to do |
| --- | --- | --- |
| `E0101` | Syntax error | Check the layout rules in section 5 |
| `E0201` | Type error | Read the message; it names the mismatch |
| `E0301` | An effect is used but not declared | Declare it, or remove the call |
| `E0303`, `E0304` | A spec function or quantifier used in ordinary code, or an ordinary function called inside a quantifier | Keep them in contracts; make the function a `spec fn` |
| `E0401` | A contract is false, with a confirmed counterexample | The code or the contract is wrong for those inputs |
| `E0402` | A contract could not be proven | It may be true but need a stronger invariant or `requires`, or it may be false |
| `E0403` | No input satisfies the `requires` | Relax it |
| `E0404` | Termination not proven, no `decreases`, or functions that call each other | Add or correct the measure |
| `E0406` | The function relies on a spec function that did not verify | Fix that spec function first |
| `E0407` | A contract clause has no value for some input: it reads outside an array or calls a spec function outside its `requires` | Guard the clause, for example `n >= 1 implies ...`, or add a `requires` |
| `E0501` | An example evaluates to false or breaks a contract | Fix the example or the function |
| `W0701`, `W0702` | Missing `intent` or `examples` on a public function | Optional |

When a function has a confirmed failure, later unproven conditions in the same
function are not reported, because they are usually the same mistake again.

## 8. Strictness levels

`level: proven` (the default) and `level: strict` fail the check for any
contract that is not proven. `level: checked` keeps an unproven contract as a
runtime check instead, and the function must then declare `effects: [abort]`.
A contract with a confirmed counterexample fails at every level.

## 9. Not in the language

Strings; `for` loops; `return`, `break` and `continue`; tuples; closures;
methods; bounds on type parameters; type arguments written at a call; mutually recursive functions;
recursive types; converting an `F64` to an `Int`.
