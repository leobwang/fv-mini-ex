# E132 · FIFO's Belady anomaly: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`, `Seq` and `seq![..]` literals. E035 (*Evaluate by computation*): `assert(F) by (compute);`
evaluates a closed term with Verus's interpreter. E070 (*Memoized evaluation*): `by (compute_only)`
leaves nothing to the SMT solver. **New here:** the interpreter on `Seq`-valued spec fns (a cache
simulation that threads its frames through a trace), and why a membership test it can evaluate
must be a recursion, not `Seq::contains`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E132` checks that.
A failing `by (compute_only)` probe does not report an ordinary failed goal: the interpreter stops
Verus with one error and no `verification results` line. Those rows say `✗ unknown`, and the
paragraph above the table gives the error.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | the SMT solver unfolds a recursive spec fn one level per use, so it cannot run a 12-access simulation | evaluate the clause with the interpreter: `assert(F) by (compute_only);` (R1) |
| assertion failed | a plain `assert(F);` gets the same single unfolding | add `by (compute_only)` to it (R1) |
| ``expression simplifies to `a == b`, which evaluates to false`` | the interpreter ran the simulation and the count differs from the one you wrote | fix the number (R1) |
| `assert_by_compute_only failed to simplify down to true. Instead got: (exists \|i\| …)` | the interpreter met a quantifier, here the `exists` inside `Seq::contains`, and cannot decide it | use a recursive membership spec fn such as `has` or the exercise's `mem` (R2) |

These interpreter errors end the run before the `verification results` line, so `./check` reports
`FAIL`, not `TODO`.

---

## Part 1 · `fifo_belady_anomaly`

Statement: FIFO page replacement with `cap` frames keeps the resident pages in a `Seq`, oldest at
index 0. An access to page `x` is a hit when `mem(frames, x)` (`x` is resident) and changes
nothing. Otherwise it is a fault: `fifo_step` loads `x` at the end, first evicting the oldest page
`frames[0]` when all `cap` frames are full. `fifo_faults(t, cap, frames)` counts the faults of the
trace `t` from the state `frames`. On `belady_trace()` = 1 2 3 4 1 2 5 1 2 3 4 5, from empty
frames, 3 frames give 9 faults and 4 frames give 10 (Belady's anomaly: more memory, more faults).

### Running a simulation by computation

**R1 · `assert(F) by (compute_only);` on a simulation** changes the **goal**: Verus's interpreter
evaluates `F` alone, and `F` is known afterwards. It handles `Seq` values as well as numbers:
`seq![..]` literals, `push`, `drop_first`, `drop_last`, `len` and indexing, through every level of
the recursion, carrying the frames from one access to the next. The SMT solver unfolds each
recursive call one level only, so a plain `assert` fails. A wrong count stops Verus with
``expression simplifies to `2 == 3`, which evaluates to false``. Placeholders: `has(xs, p)`
(membership), an MRU cache (`mru_step` evicts the newest page when full) and
`mru_hits(trace, k, cache)`, the number of hits; on 1 2 3 1 3 with 2 frames the cache goes
[1], [1 2], [1 3] (3 replaces 2), then 1 and 3 hit.

| Experiment | Verifier |
|---|---|
| probe `assert(mru_hits(seq![1, 2, 3, 1, 3], 2, seq![]) == 2);` | ✗ unknown |
| probe `assert(mru_hits(seq![1, 2, 3, 1, 3], 2, seq![]) == 3) by (compute_only);` | ✗ unknown |
| off R1 `assert(mru_hits(seq![1, 2, 3, 1, 3], 2, seq![]) == 2) by (compute_only);` | ✗ postcondition `mru_hits(seq![1, 2, 3, 1, 3], 2, seq![]) == 2,` |

The exercise's two clauses are closed terms of the same kind: each is one R1 line.

### Membership the interpreter can evaluate

**R2 · a recursive membership spec fn** changes the **goal** that `by (compute_only)` can reach:
`has(xs, p)` is a recursion on `xs`, so the interpreter unfolds it down to `true` or `false`.
`xs.contains(p)` is defined as `exists|i| 0 <= i < xs.len() && xs[i] == p`, a quantifier the
interpreter cannot decide: it stops with `assert_by_compute_only failed to simplify down to true.
Instead got: (exists |i| 0 <= i && i < 3 && array_view([3, 1, 2]).index(i) == 3)`. That is why the
exercise's frozen `mem` is a recursion. Placeholders: `has`, the literal `seq![3, 1, 2]`.

| Experiment | Verifier |
|---|---|
| probe `assert(seq![3nat, 1, 2].contains(3)) by (compute_only);` | ✗ unknown |
| off R2 `assert(has(seq![3, 1, 2], 3)) by (compute_only);` | ✗ postcondition `has(seq![3, 1, 2], 3),` · ✘ `has([3, 1, 2].view().drop_last(), 3)` |

Without the step, the solver unfolds `has` once (the last element, 2, is not 3) and stops at the
shorter sequence: that is the `✘` part.

## Traps

- **The default fuel is 1** (E009: one unfolding per call in a goal). With an empty body both
  `ensures` clauses fail: the solver unfolds `fifo_faults` once and stops there.
- **Assert each clause itself.** `by (compute_only)` proves exactly the `F` in front of it. One
  assert per clause is simplest; one assert of both clauses joined by `&&` also works.
- **Do not write `Seq::contains` in a spec fn you evaluate by computation** (R2). Under
  `by (compute_only)` it fails at once with `Instead got: (exists |i| …)` on a short literal, and
  with `contains` in place of `mem`, the exercise's 12-access simulation ran over a minute with no
  answer. `by (compute)` on `contains` crashes Verus with an internal
  panic (`unknown variable: VarIdent("self", …)`). The exercise's `mem` is already a recursion.
- **`by (compute)` also proves the exercise.** `compute_only` says that the interpreter alone
  closes the goal, which is the case for any true closed simulation count.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the value of a recursive simulation on a concrete trace | `assert(faults(seq![1, 2, 3], 2, seq![]) == v) by (compute_only);` | R1 |
| check a computed count | `by (compute_only)` stops with ``evaluates to false`` if `v` is wrong | R1 |
| membership the interpreter can evaluate | a recursive spec fn: `if xs.len() == 0 { false } else { xs.last() == p \|\| has(xs.drop_last(), p) }` | R2 |
| avoid | `xs.contains(p)` under `by (compute_only)` / `by (compute)` | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
