# M227 · Hillis-Steele inclusive scan: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, recursive functions on integers and
sequences, `forall` in specs, helper lemmas called from a proof, and the seq comprehension
`seq(n, i => e)` with a lambda precondition (E132). **New here:** strengthening an induction
hypothesis to a fact that holds before every phase, an induction on a stride that doubles
(`decreases BLOCK - s`), and a `forall` statement over a range of threads with a split lemma
called where two ranges meet.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M227` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (related location: the `ensures`) | what is known at the end does not give the `ensures`; for a fact about a recursive function such as `Run`, usually a missing induction hypothesis | a stronger lemma that holds before every phase, proved by induction (R3), then called once |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary element of its range | the lemma call that gives it, at arguments written in terms of the bound variable (R2) |
| a precondition for this call could not be proved (related location: the callee's `requires`) | at the call, the arguments are not known to meet the callee's `requires`: for a split, `lo <= mid` fails; for a recursive call, the new buffer is not yet known to satisfy the hypothesis | restrict the range (`s <= t < BLOCK`), or first call the lemma that gives the hypothesis for the new buffer |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the default measure (the parameters in order); here the stride goes up | `decreases BLOCK - s` (R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `ScanCorrect`

Statement: the naive inclusive scan of GPU Gems 3, ch. 39 (Hillis and Steele's algorithm). A block
of `BLOCK = 128` threads holds `BLOCK` ints in shared memory. In the phase with stride `s`,
`HSStep(sh, s)`, thread `t` adds `sh[t - s]` to its element when `t >= s` and keeps `sh[t]` when
`t < s`. `Run(sh, s)` applies the phases with strides `s, 2s, 4s, …` while the stride is below
`BLOCK`, and `Scan(input) = Run(input, 1)` runs strides 1, 2, 4, …, 64. Prove that every element
`t` of `Scan(input)` is `SumR(input, 0, t + 1)`, the sum `input[0] + … + input[t]`.
`SumR(a, lo, hi) = a[lo] + … + a[hi - 1]`, and 0 when `lo == hi`.

*Inclusive* means element `t` counts `input[t]` itself (an exclusive scan would stop at
`t - 1`). Each phase is *synchronous*: every thread reads the buffer as it was before the phase,
and all writes land together. That is exact here because the kernel *double-buffers*: each phase
reads one shared buffer and writes the other, so no thread overwrites a cell another thread still
has to read. The published listing writes `+=` into the out-buffer, which reads a stale value; the
model uses the corrected line, `out[t] = in[t] + in[t - s]`.

`ScanCorrect` speaks about the end of the run only, and an induction over `Run` needs a fact that
holds before *every* phase. Before the phase with stride `s`, element `t` holds the sum of the
`s` inputs ending at `t`, cut off at index 0 (a *window* of width `s`). After the phase with
stride `s`, the windows have width `2s`. Once `s >= BLOCK`, every window starts at 0, which is the
statement. W1 does one phase of this on the guide's rain gauge.

### The elements of a phase

**R1 · applying a seq comprehension, `Spread(w, k)[i]`,** changes the **context**: its length and
its element at `i` are known with no step, with the lambda's if-then-else already split into its
two cases. That is why, in the exercise, the inactive threads `t < s` of a phase need nothing:
their element is `sh[t]`, unchanged. What the element does not say by itself is not known (the
last probe: a day that knows of rain need not have had rain itself). No step: every probe is
either known or unknown. Placeholders: `w: seq<bool>` of length `DAYS = 30`, the round
`Spread(w, k)` with `0 <= k < DAYS`, a day `i`.

| Experiment | Verifier |
|---|---|
| probe `assert \|Spread(w, k)\| == DAYS;` | ✓ known |
| probe `assert i >= k ==> Spread(w, k)[i] == (w[i] \|\| w[i - k]);` | ✓ known |
| probe `assert i < k ==> Spread(w, k)[i] == w[i];` | ✓ known |
| probe `assert Spread(w, k)[i] ==> w[i];` | ✗ unknown |

### Cutting a range at a point that depends on the element

**R2 · `forall i | R(i) ensures Q(i) { L(.., i); }` over a range** changes the **context**. A call
of a split lemma cuts ONE range at ONE point. A `forall` statement makes the call for an arbitrary
`i` in its range, with the cut point written in terms of `i` (here `i - k`), and afterwards
`forall i :: R(i) ==> Q(i)` is known. The range matters twice: every call must meet the lemma's
`requires` (the cut point must lie inside the range of days), and outside `R(i)` nothing is
concluded. The split lemma itself, `RainedSplit` in the guide and your `SumR` split in the
exercise, is proved by Dafny's automatic induction: its body is empty. Placeholders: rain
readings `r: seq<int>` of length `DAYS`, a width `1 <= k <= DAYS`, `Rained(r, lo, hi)` = "it
rained on some day `lo .. hi - 1`".

| Experiment | Verifier |
|---|---|
| probe `assert Rained(r, 0, DAYS) == (Rained(r, 0, DAYS - k) \|\| Rained(r, DAYS - k, DAYS));` | ✗ unknown |
| off R2 `forall i \| k <= i <= DAYS ensures Rained(r, 0, i) == (Rained(r, 0, i - k) \|\| Rained(r, i - k, i)) { RainedSplit(r, 0, i - k, i); }` | ✗ postcondition `ensures forall i :: k <= i <= DAYS ==> Rained(r, 0, i) == (Rained(r, 0, i - k) \|\| Rained(r, i - k, i))` |

The probe fails because nothing has cut that range yet: the verifier does not unfold `Rained`
over a symbolic number of days.

### Induction on a doubling stride

**R3 · `decreases N - k` and the recursive call at `2 * k`** change the **goal list**. `Rounds(w, k)`
calls itself at `2 * k`, so a lemma about it does too: the recursive call
`R3_stays_dry(Spread(w, k), 2 * k)` is the induction hypothesis for the buffer after one round.
Its `requires` must hold for that new buffer, which is where a one-phase lemma (step 3 of the
exercise's SKELETON) comes in; here R1 gives it with no step (the probe). The stride goes UP, so
the default measure (the parameters in order) does not shrink, and `decreases DAYS - k` (the same
measure as `Rounds`) is needed. At the end, `k >= DAYS`, the function returns its buffer
unchanged, so the end needs no step (the last probe). The lemma is stated for EVERY buffer `w`
that satisfies the hypothesis, not only for the starting one: that is what lets the recursive call
apply it to `Spread(w, k)`. Dafny's automatic induction would find this recursive call by itself
(it does in the exercise); the guide lemma carries `{:induction false}` so that the step shows.
Placeholders: `w: seq<bool>` of length `DAYS` with no `true` day, a stride `k >= 1`.

| Experiment | Verifier |
|---|---|
| off R3 `decreases DAYS - k` | ✗ termination `R3_stays_dry(Spread(w, k), 2 * k);` |
| probe `assert forall i :: 0 <= i < DAYS ==> !Spread(w, k)[i];` | ✓ known |
| off R3 `R3_stays_dry(Spread(w, k), 2 * k);` | ✗ postcondition `ensures forall i :: 0 <= i < DAYS ==> !Rounds(w, k)[i]` |
| probe `assert k >= DAYS ==> Rounds(w, k) == w;` | ✓ known |

### Worked combination

**W1 · R1 + R2:** one round of the phone tree doubles the window. If day `i` knows whether it
rained in the `k` days ending at `i`, cut off at day 0 (`w[i] == Rained(r, From(k, i), i + 1)`,
with `From(k, i)` = `i - k + 1` clamped at 0), then after `Spread(w, k)` it knows the same for
the `2k` days ending at `i`. For `i >= k`, `w[i]` covers `From(k, i) = i - k + 1 .. i` and
`w[i - k]` covers `From(2 * k, i) .. i - k`, so the cut goes at `i - k + 1`, where the two windows
meet (R2). For `i < k` both windows already start at day 0, and R1 gives the element: no step
(the probe).

| Experiment | Verifier |
|---|---|
| off W1 `RainedSplit(r, From(2 * k, i), i - k + 1, i + 1);` | ✗ forall postcondition `forall i \| k <= i < DAYS ensures Spread(w, k)[i] == Rained(r, From(2 * k, i), i + 1) {` |
| probe `assert forall i :: 0 <= i < k ==> Spread(w, k)[i] == w[i];` | ✓ known |

The exercise is W1 with `+` for `||` and `SumR` for `Rained`, followed by R3's induction with
W1's window as the hypothesis, and one call at `s = 1`. Work out which buffer the run lemma
starts from.

## Traps

- **`ScanCorrect` alone is not inductive.** It speaks about `Run(input, 1)`; one level down the
  stride is 2 and the buffer is no longer `input`. Prove a lemma about `Run(sh, s)` for every `s`
  and every `sh` that satisfies the window hypothesis, then call it once.
- **The window is cut off at 0.** `SumR(input, t - s + 1, t + 1)` is not even well-formed for
  `t < s - 1` (`SumR` requires `0 <= lo`). Clamp the start, with a named function of `(s, t)`.
- **Cut where the windows meet.** In a phase with stride `s`, `sh[t]` covers `t - s + 1 .. t` and
  `sh[t - s]` covers `<start for 2 * s> .. t - s`, so the split runs from the start for `2 * s`,
  cut at `t - s + 1`. Starting it at 0 (`lo = 0`) gives "possible violation of postcondition of
  forall statement". Cutting at 0 (`mid = 0`) gives that error and also "a precondition for this
  call could not be proved" (`lo <= mid`), since the start for `2 * s` is above 0 once `t >= 2 * s`.
- **Only the active threads.** A `forall` over every thread calls the split with `mid = t - s + 1`
  below `lo` for `t < s - 1`: "a precondition for this call could not be proved". Range it over
  `s <= t < BLOCK`; the threads below `s` come for free (R1).
- **The stride goes up.** A lemma recursing at `2 * s` needs `decreases BLOCK - s`, or Dafny
  reports "cannot prove termination".
- **No powers of two.** `Run` stops as soon as `s >= BLOCK`, and then every window starts at 0
  whatever `s` is. The run lemma works for every `s >= 1`; nothing needs `s` to be a power of two.
- **Automatic induction hides steps.** Dafny proves the `SumR` split with an empty body, and the
  run lemma still verifies without its recursive call. Both are fine; they are its automatic
  induction at work. The step-3 call in the run lemma is not optional: without it the recursive
  call's hypothesis about `HSStep(sh, s)` is unknown.
- **Synchronous semantics needs double buffering.** The model reads every element from the buffer
  before the phase. Written in place (`sh[t] += sh[t - s]` in one buffer), thread `t` could read
  `sh[t - s]` after thread `t - s` has already updated it: a race, and a different result.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact: a hypothesis, a split
  call, or a `decreases`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an element of a phase | known with no step: `Spread(w, k)[i]` is the lambda's body at `i` | R1 |
| split a range sum | `lemma Split(a, lo, mid, hi) requires 0 <= lo <= mid <= hi <= \|a\| ensures …` with an empty body (automatic induction) | R2 |
| cut every element's range at its own point | `forall t \| s <= t < N ensures Q(t) { Split(a, lo(t), mid(t), hi(t)); }` | R2 |
| a hypothesis that holds before every phase | a lemma about `Run(sh, s)` for every `sh` satisfying it, called once at the start | R3 |
| induction on a doubling stride | `decreases N - s`, then the lemma at `(Step(sh, s), 2 * s)` | R3 |
| the hypothesis for the next buffer | a one-phase lemma, called before the recursive call | W1 |
| a window cut off at 0 | `function Start(s: int, t: int): int { if t - s + 1 < 0 then 0 else t - s + 1 }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
