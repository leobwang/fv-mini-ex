# M226 · Shared-memory tree reduction equals the sum: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, sequences, slices `s[..k]` and
`s[k..]`, recursive functions, helper lemmas called from a proof. The topic's synchronous phase
model (E132: a phase is one seq comprehension over the threads). **New here:** induction lemmas
with `{:induction false}` and a recursive call, extensionality steps that let a lemma about
appends apply to slices, and an induction over a halving stride whose values are listed as a set.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M226` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (related location: the `ensures`) | on that path (an `if` branch is its own path) the context does not give the `ensures` | the recursive call (R2, R4), a helper call (W2), or an extensionality step (R1, R3, R5) |
| a postcondition could not be proved, related location `ensures Run(input, BLOCK / 2)[0] == Sum(input)` | KernelSum is missing the generalized helper's fact at `s = BLOCK / 2` | call your step-4 helper (R4) |
| Verification out of resource | the verifier gave up within its limit. In this exercise it means one of two missing steps: on KernelSum, the whole-slice step; on the one-phase helper, the call to the append helper | on KernelSum, `assert input[..BLOCK] == input;` (R5); on the one-phase helper, the append-lemma call (W1, the last line of W2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `KernelSum`

Statement: a block of `BLOCK = 128` threads sums its shared-memory array with Harris's reduction
kernel #3 (*sequential addressing*: the active threads are `0 .. s - 1`, contiguous, and thread
`tid` adds in the cell `s` places to its right). `RedStep(sh, s)` is one barrier phase: cell
`tid < s` becomes `sh[tid] + sh[tid + s]`, and every other cell keeps its value. `Run(sh, s)` runs
the phases at strides `s, s / 2, …, 1` and stops at `s = 0`. `Sum(a)` is the sum of the ints in
`a`, peeling off the last element. Prove `Run(input, BLOCK / 2)[0] == Sum(input)`: after the
phases at 64, 32, …, 1, cell 0 holds the total.

The phases are synchronous: every thread reads `sh` as it was before the phase, and all writes land
together at the barrier. That model is sound here because each phase is race-free (thread `tid < s`
reads cells `tid` and `tid + s` and writes cell `tid`; no other thread writes cell `tid`, and no
thread writes `tid + s`, which is in `s .. 2s - 1`). The idea of the proof: before the phase at stride `s` the cells still to be added are the
*live part* `sh[..2 * s]`; the phase folds it into its first `s` cells and keeps its total.

### Sum over appends and slices

**R1 · `assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];`** changes the **context**. A
last-element recursive function (`Total` in the guide, `Sum` in the exercise) unfolds on `a + b`
by itself, but to `Total((a + b)[..|a + b| - 1])`. The probe shows that much is known. A fact
about `a + b[..|b| - 1]` (an induction hypothesis on the shorter `b`) is about a different term.
The assert compares the two sequences element by element (extensionality); afterwards `Total` of
one is `Total` of the other. Placeholders: `a b: seq<int>` with `|b| > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert Total(a + b) == Total((a + b)[..\|a + b\| - 1]) + b[\|b\| - 1];` | ✓ known |
| off R1 `assert (a + b)[..\|a + b\| - 1] == a + b[..\|b\| - 1];` | ✗ postcondition `ensures Total(a + b) == Total(a + b[..\|b\| - 1]) + b[\|b\| - 1]` |

**R2 · `{:induction false}` with a recursive call on shorter sequences** changes the **context**.
With the attribute, the lemma's own `ensures` at smaller arguments is known only where the body
calls the lemma; the call is the induction hypothesis, and `decreases |day|` is its termination
measure. The guide's lemma: if each day's count is the morning walk plus the evening walk, the
total is the morning total plus the evening total. The call's `requires` on the three prefixes
holds by itself (the probe). Without the attribute Dafny's automatic induction makes this call
itself and proves the lemma with an empty body; the exercise's pointwise helper can be left that
way. The append lemma (W1) still needs its extensionality steps. Placeholders:
`day am pm: seq<int>` of one length, `n = |day| - 1`.

| Experiment | Verifier |
|---|---|
| probe `assert forall i :: 0 <= i < n ==> day[..n][i] == am[..n][i] + pm[..n][i];` | ✓ known |
| off R2 `R2_pairwise(day[..n], am[..n], pm[..n]);` | ✗ postcondition `ensures Total(day) == Total(am) + Total(pm)` |

**R3 · `assert v[..2 * k] == v[..k] + v[k..2 * k];`** changes the **context**. A fact about an
append, `Total(a + b) == …`, applies to a slice only once the slice is known to BE that append. The
assert proves it element by element; afterwards `Total(v[..2 * k])` and
`Total(v[..k] + v[k..2 * k])` are interchangeable. The probe shows that the split of the total
itself still needs the append lemma (W1). Placeholders: `v: seq<int>`, `k` with
`0 <= k && 2 * k <= |v|`.

| Experiment | Verifier |
|---|---|
| probe `assert Total(v[..2 * k]) == Total(v[..k]) + Total(v[k..2 * k]);` | ✗ unknown |
| off R3 `assert v[..2 * k] == v[..k] + v[k..2 * k];` | ✗ postcondition `ensures Total(v[..2 * k]) == Total(v[..k] + v[k..2 * k])` |

### Induction over a halving stride

**R4 · `requires r in {1, 2, 4, 8, 16, 32, 64}`, `decreases r` and a recursive call at `r / 2`**
change the **context**. The call is the induction hypothesis for the next round, on what that
round leaves (the guide's `line[..r]`; the exercise's `RedStep(sh, s)`). The probes show what needs
no step: `r / 2` is again in the set, the function unfolds one round, and the last case `r = 1`
closes by itself. What the call adds is the hypothesis at the smaller round, which is unknown
before it. Listing the values as a set states "a power of two up to 64" in a form the verifier
case-splits. In the guide, a talent show keeps the first `r` people of the line each round, and
the winner is whoever stood first. Placeholders: `line: seq<int>`, `r` with `r <= |line|`.

| Experiment | Verifier |
|---|---|
| probe `assert r / 2 in {1, 2, 4, 8, 16, 32};` | ✓ known |
| probe `assert Cut(line, r) == Cut(line[..r], r / 2);` | ✓ known |
| probe `assert Cut(line[..r], r / 2) == line[..r][..1];` | ✗ unknown |
| off R4 `R4_halving(line[..r], r / 2);` | ✗ postcondition `ensures Cut(line, r) == line[..1]` |

**R5 · `assert v[..WEEK] == v;`** changes the **context**. A slice of the whole length equals the
sequence, and the lengths agree by themselves (the probe), but `Total(v[..WEEK])` and `Total(v)`
are different terms until the assert compares the sequences element by element. In the exercise
the same step turns `Sum(input[..BLOCK])` into `Sum(input)`; there, without it, the verifier runs
out of resource instead of failing cleanly. Placeholders: `v: seq<int>` with `|v| == WEEK = 7`.

| Experiment | Verifier |
|---|---|
| probe `assert \|v[..WEEK]\| == \|v\|;` | ✓ known |
| off R5 `assert v[..WEEK] == v;` | ✗ postcondition `ensures Total(v[..WEEK]) == Total(v)` |

### Worked combinations

**W1 · R1 + R2:** the steps of two logs one after the other add up,
`Total(a + b) == Total(a) + Total(b)`. Induction on `b` with `{:induction false}`: when `b` is
empty, `a + b` is `a` (one extensionality step); otherwise unfold the last day (R1) and call the
lemma on `b[..|b| - 1]` (R2). Every step is needed, on its own branch.

| Experiment | Verifier |
|---|---|
| off W1 `assert a + b == a;` | ✗ postcondition `ensures Total(a + b) == Total(a) + Total(b)` |
| off W1 `assert (a + b)[..\|a + b\| - 1] == a + b[..\|b\| - 1];` | ✗ postcondition `ensures Total(a + b) == Total(a) + Total(b)` |
| off W1 `W1_append(a, b[..\|b\| - 1]);` | ✗ postcondition `ensures Total(a + b) == Total(a) + Total(b)` |

**W2 · R2 + R3 + W1:** two shifts folded into one. A log `v` holds a morning shift `v[..k]` and an
evening shift `v[k..2 * k]`, and `x[i] == v[i] + v[k + i]` is day `i` with both shifts added.
Then `Total(x) == Total(v[..2 * k])`: R2 on `x`, `v[..k]`, `v[k..2 * k]` (the probe after it is
known), R3 to see `v[..2 * k]` as the two shifts appended, W1 to add them.

| Experiment | Verifier |
|---|---|
| off W2 `R2_pairwise(x, v[..k], v[k..2 * k]);` | ✗ postcondition `ensures Total(x) == Total(v[..2 * k])` |
| probe `assert Total(x) == Total(v[..k]) + Total(v[k..2 * k]);` | ✓ known |
| off W2 `assert v[..2 * k] == v[..k] + v[k..2 * k];` | ✗ postcondition `ensures Total(x) == Total(v[..2 * k])` |
| off W2 `W1_append(v[..k], v[k..2 * k]);` | ✗ postcondition `ensures Total(x) == Total(v[..2 * k])` |

The exercise's one-phase helper is W2 with `x` the first `s` cells of `RedStep(sh, s)`; its
pointwise fact comes from RedStep's second `ensures`. One difference: there, leaving out the
append call (W2's last line) gives `Verification out of resource` on the helper, not the
postcondition error above; the fix is the same call. The stride induction is R4 with
`RedStep(sh, s)` for `line[..r]` and the one-phase helper for the fact about one round.

## Traps

- **Only the case `s = 64` is asked, but only the general case is provable.** KernelSum's own
  statement has no smaller instance to induct on. State the fact for every stride in
  `{1, 2, 4, 8, 16, 32, 64}` as a helper, about the live part `sh[..2 * s]`, and instantiate it.
- **Powers of two, not a range.** With `requires 1 <= s <= 64` the helper is false (at `s = 3` the
  phase leaves three partial sums, and the next phase, at `s = 1`, never adds cell 2): the
  postcondition error on the `if s > 1` path of your helper. The set also gives `s / 2` in the set with no step.
- **Extensionality is never automatic for a function argument.** `Sum(a + b)` vs
  `Sum(a + b[..|b| - 1] + …)`, `Sum(sh[..2 * s])` vs `Sum(sh[..s] + sh[s..2 * s])`, and
  `Sum(input[..BLOCK])` vs `Sum(input)` each need an `assert` that the two sequences are equal
  (R1, R3, R5). Without the last one KernelSum runs out of resource.
- **"Out of resource" here is a missing step, not a slow proof.** Without the whole-slice step
  (KernelSum) or the append call (one-phase helper) the verifier searches until its limit
  instead of failing cleanly. Add the step; do not raise the limit.
- **Each branch of an induction is its own path.** In the append helper the empty case needs
  `assert a + b == a;` and the other case the R1 step plus the recursive call; the error is
  reported on the branch that lacks its step.
- **`{:induction false}` makes the recursive call yours.** Without the attribute Dafny's automatic
  induction supplies the hypothesis: the pointwise helper verifies with an empty body (the
  SKELETON leaves it that way), the stride helper with only the one-phase call, and the append
  helper with only its two extensionality steps. With the attribute (as the guide does), every
  hypothesis is a call you can see; the pointwise helper with the attribute and an empty body
  fails with the postcondition error.
- **Synchronous semantics are a model.** RedStep reads only the old `sh`; that matches the CUDA
  kernel because each phase is race-free (thread `tid` reads its own cell, which no other thread
  writes, and `tid + s >= s`, which no thread writes). The proof never runs threads.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact: usually a recursive
  call or an extensionality step.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a last-element recursive function on `a + b` | `assert (a + b)[..\|a + b\| - 1] == a + b[..\|b\| - 1];` | R1 |
| the empty case of an append | `assert a + b == a;` (when `\|b\| == 0`) | W1 |
| an induction hypothesis on shorter sequences | `{:induction false}`, `decreases \|x\|`, then `L(x[..n], a[..n], b[..n]);` | R2 |
| apply an append lemma to a slice | `assert v[..2 * k] == v[..k] + v[k..2 * k];` | R3 |
| `F(x) == F(a) + F(b)` from a pointwise sum | a pointwise lemma: by R2, or no attribute and an empty body | R2, W2 |
| induction over strides 64, 32, …, 1 | `requires s in {1, 2, 4, 8, 16, 32, 64}`, `decreases s`, call at `s / 2` | R4 |
| a whole-length slice is the sequence | `assert v[..N] == v;` | R5 |
| one phase keeps a total | pointwise lemma + concatenation step + append lemma | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
