# AI-author test: harder run, 8 December 2026

The second run used harder tasks and two models. Every task passed again, for
both models, so the test still cannot tell a strong author from a weak one.
The run also has an isolation problem, described below, that limits how much
weight the pass rates can carry.

## Result

| Author model | Authors | Tasks | Passed | First submission | Checker runs |
| --- | --- | --- | --- | --- | --- |
| Same model as the language's designer | 2 | 16 | 16 | 16 | 16 |
| Claude Haiku | 2 | 16 | 16 | 14 | 18 |

Counts come from the submit script's logs in `results/run-2026-12-08-hard/`,
not from the authors' reports. Checker version 0.7.

The two failed submissions, both by Haiku authors, were syntax errors:

- `h15-all-positive`: an empty array literal `[]` in an example (E0201).
- `h06-search`: `if c then a else b` in a `decreases` clause (E0101).

No submission failed a proof, a hidden behaviour test or a contract-strength
test.

## Tasks

Sixteen tasks in `hard/`, each given to one author per model:

- Nine with the contract given and the body to write, all needing invariants
  about array contents (reverse, concatenate, prefix maximum, palindrome, dot
  product, argmax, count, binary search, identity matrix).
- `h10`: correct code whose invariants are too weak; add invariants only.
- `h11`: a planted bug in the body to find and fix.
- `h12`: a function that must be built from two helpers with their own
  contracts.
- `h13` to `h16`: only the signature given. The author's contract is tested
  for strength by swapping in wrong bodies, which the contract must reject.

## Isolation: what can and cannot be claimed

**Twelve of the 32 accepted solutions are identical to the reference
solutions**, once whitespace is normalised: eight from the same-model authors
(h01, h02, h03, h04, h07, h08, h09, h10) and four from Haiku (h03, h07, h09,
h10). The identical bodies are 13 to 23 lines long.

Two explanations fit, and this run cannot separate them:

- Convergence. The tasks have one obvious solution, the guide's worked
  examples use the same variable names (`out`, `i`, `k`) and invariant shapes,
  and the same-model authors are the model that wrote the references. `h10`
  allowed only added invariant lines, so there was little room to differ.
- Contamination. The references were moved out of the repository for the run
  but stayed on the same machine, and the authors had a shell. Isolation was
  by instruction only.

Evidence gathered afterwards:

- All four authors were asked to list every path they read and every command
  they ran. All four reported reading nothing outside their run directory.
  This is self-reported and no independent transcript was available to check
  it against.
- Two authors read the submit script, which they had been told only to run:
  one same-model author read its first 30 lines (and disclosed this
  unprompted), one Haiku author read all of it. The script shows the hidden
  checker directory and that strength tests exist. It does not contain the
  reference solutions or the hidden tests.
- The other 20 solutions differ from the references, some in approach: one
  Haiku binary search ends its loop with a `pos == -1` condition and a
  conditional measure, and its `h12` helpers track witness indexes.
- The two Haiku failures are the kind made by an author working from the
  guide, not from a reference.

Conclusion: the pass rates are an upper bound. The claim this run supports is
that both models produced accepted proofs for all tasks; it does not establish
that every solution was derived independently.

## What the run shows

- The tasks are still too easy. Array-content invariants, a planted bug and
  self-written contracts did not cause a single proof failure for either
  model.
- The contract-strength test worked as a mechanism: all eight author-written
  contracts rejected every wrong body. Authors noted that the submit output
  gives no sign the test ran.
- Where a weaker model lost attempts, it was on syntax the guide leaves
  unstated, not on proof.

## Gaps in the guide reported by the authors

1. No way to write an empty array in an example; `fill(0, v)` works but is not
   mentioned.
2. Which expression forms `decreases` accepts, and that `if` needs braces.
3. No pattern for a loop that stops early (there is no `break`).
4. `result == (forall ...)` is shown in `ensures` but not as an invariant.
5. How `exists` is proved, and that a witness variable is needed.
6. How to guard a spec function call that is outside its `requires`
   (`i >= 1 implies best == max_to(a, i)`).
7. Whether indexing inside a contract raises its own obligation, and whether
   `implies` guards it.
8. Nested `forall`, how `implies` combines with `forall`, and that an empty
   range is trivially true.
9. Precedence of `..` against arithmetic.
10. Statement-form `else if`; starting an array `var` from a parameter; that
    rows of `fill(n, fill(n, 0))` are independent.
11. W0702 ("no examples") fires for private helpers.

## Changes needed before the next run

- Keep reference solutions and hidden tests off the authors' machine, or
  unreadable by the authors' user, and record each author's commands
  independently instead of asking afterwards.
- Compile the submit script, or run it as a service, so that it can be run
  but not read.
- Write tasks with more than one reasonable solution, so that identical text
  is informative.
- Raise the difficulty until some proofs fail: multi-function modules with
  contracts that must fit together, matrix code, and specifications given in
  prose only.
