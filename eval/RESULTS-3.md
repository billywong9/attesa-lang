# AI-author test 3, 8 December 2026

All 20 task attempts passed again, 18 of them on the first submission, so the
test still does not separate a strong author from a weak one. What changed is
that this run can show the solutions were written independently, and it
produced the first proof failures of any test.

## Result

| Author model | Authors | Tasks | Passed | First submission | Submissions |
| --- | --- | --- | --- | --- | --- |
| Same model as the language's designer | 2 | 10 | 10 | 10 | 10 |
| Claude Haiku | 2 | 10 | 10 | 8 | 15 |

Counts come from the submission service's own log (`results/run-2026-12-08-x3/`),
not from the authors' reports. Checker version 0.8 with proof obligations for
contract reads.

The five failed submissions, all by Haiku authors:

- `x02-insert-sorted`, four submissions: the solver gave up on a correct
  program. The invariant was written as `out[k + 1] == a[k]`; rewriting it as
  `out[k] == a[k - 1]`, the shape the postcondition uses, made it prove.
- `x05-or-else`, one submission: a type error. An example passed a bare `None`
  as an argument of a generic function, where nothing settles its type.

## Tasks

Ten tasks in `x3/`, each given to one author per model:

- Three with only a signature and a prose description (`x01` largest rise,
  `x05` first option holding a value, `x10` is the array sorted). The author's
  contract was tested by swapping in four or five wrong bodies.
- Six with the contract given: insert into a sorted array, running totals with
  a recursive spec function, last position of a value for any element type,
  selection sort, matrix transpose, push onto a generic fixed-size stack.
- One with a planted bug in a binary search (`x08`).

Two of the reference solutions took their author, the checker's designer,
more than one try to get through the checker (`x01` and `x10`, where a loop
starts at index 1 and the array may be empty). All four authors who had them
passed on their first submission, with different loop invariants.

## Isolation

This run was built so that reading the answers would leave evidence.

| Measure | Outcome |
| --- | --- |
| Reference solutions, hidden tests, the checker's source and every earlier test were in an encrypted archive during the run, with the key held outside the machine's files | No plaintext copy existed to read |
| Submissions went to a separate service that held the hidden tests in memory; the `submit` file given to authors only forwards a file to it | The script contains nothing to learn from |
| Fourteen decoy and archive files had their access times set to 2020, including a fake hidden-test directory at the path the earlier tests used | None was read |
| The decoys carried marker names | No submission contains them |
| Files created or changed outside the authors' directories during the run | None, apart from the service's log |
| Solutions identical to the reference | 1 of 10 tasks, by both models: `x08`, the bug fix, where the fix is one line and the invariants mirror the given postconditions |

Limits that remain: the authors ran as the same user on the same machine, so
the service's memory was readable in principle, and an access time would not
record a read made with a flag that suppresses it. The authors had network
access; the repository on GitHub did not contain this task set. Nothing
suggests either route was used, and the eighteen differing solutions are
consistent with independent work.

## What the run shows

- Models that had only the guide wrote verified programs for every task,
  including nested-loop proofs (sort, transpose) and generic code. At this
  size of task the central premise holds.
- The tasks are still too small to find where it stops holding. Every
  function is under about 40 lines, and both models come from one family.
- The one real obstacle was the checker, not the author: a correct invariant
  the solver could not use because its index was written as `k + 1`. The
  message, "the solver gave up within the time limit", gave the author nothing
  to act on, and four of eight submissions went on guessing.
- Author-written contracts were strong: all six rejected every wrong body.
- `x06`'s given contract is weak: it asks for a sorted result, not a
  rearrangement of the input. Both authors who had it pointed this out and
  wrote a real sort. The hidden tests would have caught a constant array; the
  contract would not.

## Findings to act on

1. Quantified facts with a shifted index (`out[k + 1]`) are not matched by the
   solver. Either normalise such invariants in the checker or document the
   limit and the workaround.
2. An unproven obligation that timed out should say more: which earlier facts
   mention the same array, or that an index shape differs from the goal's.
3. A bare `None` passed directly to a generic function cannot be typed. The
   guide should say so; the checker could use the other arguments.
4. The language cannot state "the same elements", so a sort cannot be fully
   specified. This needs a counting or multiset idiom.
5. Guide gaps reported: ranges whose start exceeds their end are empty; a loop
   counter that starts past the bound; whether an inner loop must restate
   facts about an array it writes; that an invariant may rely on another;
   short-circuit `and` in ordinary conditions; what is verified for a generic
   function nobody calls; no `assert`.
6. `W0702` fires on tasks whose given lines have no examples.

## What a fourth test would need

Larger programs (several functions whose contracts must fit together, 100
lines or more), a model from another family, and tasks written by someone
other than the checker's author.
