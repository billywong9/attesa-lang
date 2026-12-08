# AI-author test: first run, 8 December 2026

Can a model that has never seen Attesa write verified programs, given only the
language guide and the checker? In this first run the answer was yes for every
task, which mostly shows that the tasks were too easy to tell us much.

## Result

| Measure | Value |
| --- | --- |
| Tasks | 25 |
| Passed | 25 |
| Passed on the first submission | 24 |
| Checker runs in total | 28 |
| Authors | 4 fresh Claude instances, 6 or 7 tasks each |
| Checker version | 0.6 |

The one task that took more than one submission was `25-running-total`, which
passed on the fourth.

Counts come from the submit script's logs in `results/run-2026-12-08/`, not
from the authors' own reports. Every logged attempt is kept there with the
checker's output.

## Setup

- Each author was given `docs/guide.md`, its task descriptions, starter files
  and the submit script. It was told to use nothing else.
- In 21 tasks the contract was given and the author wrote a body the checker
  could prove. In 4 tasks only the signature was given and the author wrote
  the contract as well.
- The submit script rejects a changed contract, an added precondition or a
  lowered strictness level, and runs hidden tests of behaviour.
- Each task allowed 8 submissions.

## What this does and does not show

It shows that a strong model can learn the language from a 300-line guide and
produce proofs, including loop invariants and array shapes, without practice.
The syntax was designed to be familiar, and that appears to have worked.

It does not show that the language is easy in general:

- **The tasks were too easy.** With 24 of 25 passing first time, the test has
  hit its ceiling and cannot rank anything.
- **One model family.** The authors are the same model that wrote the guide
  and the checker. Nothing here speaks for weaker models or other vendors.
- **Isolation was by instruction.** The checker's source, the examples and the
  reference solutions were moved out of the repository during the run, and
  the authors were told to stay in their own directory. That was not enforced.
- **The task author checked every task had a solution**, so the tasks may suit
  the language better than real work would.

## Findings

### 1. Recursive spec functions do not work in proofs

In `25-running-total` the author did what a careful author should: it defined
a recursive `spec fn sum_to` so the contract could say exactly what each
element holds, with the invariant `total == sum_to(a, i)`. The checker could
not prove it. It treats each call to a spec function as a separate unknown
value, so `sum_to(a, i)` in one place is not known to equal `sum_to(a, i)` in
another, and a recursive definition is unfolded only to a fixed depth.

The author had to weaken its contract to two local facts (the first element,
and how the last relates to the one before). The contract it wanted cannot be
proven in 0.6. Since the language has no quantifiers either, there is at
present no way to state and prove a full property of an array's contents.

This is the most important result of the run: a real limit on what can be
specified, found by an author working from the guide alone.

### 2. Weak contracts pass silently

Three authors pointed out, unprompted, that a passing check says only that the
contract is consistent with the body, not that it says enough. `20-argmax` as
set only bounds the result, so returning 0 would also be proven. The design
specification describes a contract strength report for this. It is not built.

Of the four contracts the authors wrote themselves, three were complete
(`abs_diff`, `days_in_month`, `deposit`). The fourth was the weakened
`running_total` above.

### 3. Feedback on diagnostics

- A successful check counts obligations but does not list them, so an author
  cannot see what was proven.
- When a loop invariant fails, the message shows the function's inputs but not
  the values of the loop's variables at the failing pass.
- When the obstacle is a spec function, the message says the invariant may be
  too weak, which points the wrong way.

### 4. Gaps in the guide

- No example of a nested loop, or of element assignment into an array of
  arrays.
- It does not say that a `var` may be declared with a sized alias such as
  `Vector<m>`, or that an inner length follows from `Matrix<m, n>`.
- The note on arithmetic limits gives no way to predict which proofs fail. Two
  authors added variables they did not need as a precaution.
- It does not say whether names bound by patterns in a contract are in scope
  in the body, or that a spec function cannot be called from ordinary code.

## What to do next

1. Make spec functions real functions to the prover, so recursive definitions
   can be used in invariants, and add quantifiers to contracts.
2. Build a harder task set: properties of array contents, multi-function
   modules, and bugs to find in existing code.
3. Run the same tasks with a weaker model, to get a result that discriminates.
4. List proven obligations in the checker's output and show loop state in
   failing loop diagnostics.
