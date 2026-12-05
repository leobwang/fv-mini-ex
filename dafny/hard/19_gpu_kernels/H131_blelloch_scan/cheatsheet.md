# H131 · Blelloch work-efficient exclusive scan: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, recursive functions on integers and
sequences, slices `s[..k]`, `forall` in specs, helper lemmas called from a proof, and the seq
comprehension `seq(n, i requires … => e)` (E132); the M020 unfolding step for a sum that peels off
the last element; the Hillis-Steele scan of M227, whose run lemma generalizes over the buffer.
**New here:** a loop-shaped recursion over tree levels whose recursive call changes both the
level and the array it carries, so the lemma you induct on is a stronger one of your own, stated
for every level; a reindexing sum lemma between an array and its pair sums; and a `forall`
statement that splits on the parity of the index.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H131` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (related location: the `ensures`) | what is known at the end does not give the `ensures`: a missing induction hypothesis, a missing unfolding, or a missing helper call; on `ScanOK`, a claim about one start of a run that needs a stronger lemma | the recursive call (R3, R5), an unfolding call (R1), the lemma for every level (R5), or the milestone that bridges two levels |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary index of its range; often one parity is not covered | the lemma call each case needs, inside an `if i % 2 == …` (R4) |
| a precondition for this call could not be proved (related location: the callee's `requires`) | at the call, the arguments are not known to meet the callee's `requires`: an index `i - 1` that may be `-1`, or an invariant about the next level's array that nothing has established | guard the call by the case where it is legal, or first make the call that gives the fact (the milestone one level down) |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the default measure (the parameters in order); with `s` before `j`, the first parameter that changes is `s`, and `Expand(…, s)` is not a part of `s` | parameters in the order `a, k, j, s`, or `decreases j` (R5) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `ScanOK`

Statement: the work-efficient scan of GPU Gems 3, ch. 39 (Blelloch's algorithm). `n = Pow(k) =
2^k` ints are scanned by `n / 2` threads with O(n) additions; the naive (Hillis-Steele) scan of
M227 does O(n log n). The result is the **exclusive** scan: element `i` becomes
`Sum(a[..i]) = a[0] + … + a[i - 1]`, so element 0 becomes 0 and `a[i]` itself is not counted.
`Sum` peels off the last element, like M020's.

The kernel works on a binary tree over the array, one barrier phase per tree level.

- **Up-sweep.** One level, `Contract(a)`, adds adjacent pairs: thread `t` computes
  `a[2t] + a[2t + 1]`. Repeated, it builds the tree of partial sums, and the root holds the total.
- **Clear the root.** The total is replaced by 0: `[0]`, the exclusive scan of the one-element
  top level, is where the down-sweep starts.
- **Down-sweep.** One level, `Expand(a, s)`, goes back down. Thread `t` gives its left child
  (position `2t`) the parent's value `s[t]`, and its right child (position `2t + 1`) the value
  `s[t] + a[2t]`, where `a` is the array that level had on the way up.

`UpSweep(a, k, j)` is the up-sweep loop after `j` iterations: level `j`, with `Pow(k - j)`
elements. `DownSweep(a, k, j, s)` is the down-sweep loop from level `j`, where `s` is what level
`j` holds, down to level 0; each step is `Expand(UpSweep(a, k, j - 1), s)`. `Scan(a, k) =
DownSweep(a, k, k, [0])`: up-sweep, clear the root, down-sweep. The kernel itself runs in place
in one shared array, with a stride (`offset`) that doubles on the way up and halves on the way
down; the frozen comment maps each kernel line to the model, and that map is not verified. Each
level is modeled **synchronously** (every thread reads the level as it was before the phase, and
all writes land together). That is valid because the threads of one level touch disjoint pairs
of elements, so no thread reads a cell another thread writes in the same phase.

Why it works, at one level. Suppose `s` is the exclusive scan of `Contract(a)`: `s[t]` is the sum
of the first `t` pair sums, which is the sum of the first `2t` elements of `a` (the reindexing
fact). Then the left child `2t` gets `Sum(a[..2t])`, which is right, and the right child
`2t + 1` gets `Sum(a[..2t]) + a[2t] = Sum(a[..2t + 1])`, also right. Over the whole down-sweep:
`[0]` is the exclusive scan of the one-element top level, and each step keeps "`s` is the
exclusive scan of the current level" true one level lower, down to level 0, which is `a`. The
guide works on a tennis draw (`Best` with `Max`, where the exercise has `Sum` with `+`).

### Unfolding a sum one element

**R1 · `assert s[..k + 1][..k] == s[..k];`** changes the **context**. `Best(s[..k + 1])` unfolds
by itself to `Max(Best(s[..k + 1][..k]), s[k])` (the probe), but the verifier does not see that
`s[..k + 1][..k]` is `s[..k]`. The assert makes it compare the two sequences element by element
(extensionality), and afterwards `Best(s[..k + 1])` is known in terms of `Best(s[..k])`. Put it in
a lemma of its own (the exercise's `SumSnoc` milestone) and call it wherever a prefix grows by one
element. Placeholders: `s: seq<nat>` (ratings), `k` with `0 <= k < |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert Best(s[..k + 1]) == Max(Best(s[..k + 1][..k]), s[k]);` | ✓ known |
| off R1 `assert s[..k + 1][..k] == s[..k];` | ✗ postcondition `ensures Best(s[..k + 1]) == Max(Best(s[..k]), s[k])` |

### The elements of one level

**R2 · applying a seq comprehension** changes the **context**: its length and its element at an
index are known with no step, and so is the arithmetic of `/` and `%` by the constant 2 inside it
(`i == 2 * (i / 2)` for even `i`, `i - 1 == 2 * (i / 2)` for odd `i`). That is why `Contract`'s
elements, `Expand`'s two cases and the sizes `|Contract(a)| == |a| / 2` need nothing in the
exercise; so does `UpSweep(a, k, j) == Contract(UpSweep(a, k, j - 1))` for `j > 0` (R5's first
probe, on the guide's `Stage`). What is not known is an unfolding over a slice of the
comprehension (the last probe): R1 is needed on `Round(p)` (in the exercise, on `Contract(a)`)
just as on `p`. No step: every probe is either known or unknown. Placeholders: a line-up `p` of even length, a match `t < |p| / 2`;
two draws `a`, `b` of the same length interleaved by `Court(a, b)` (even slots `a`, odd slots
`b`), a slot `i < 2 * |a|`.

| Experiment | Verifier |
|---|---|
| probe `assert \|Round(p)\| == \|p\| / 2;` | ✓ known |
| probe `assert Round(p)[t] == Max(p[2 * t], p[2 * t + 1]);` | ✓ known |
| probe `assert i % 2 == 0 ==> Court(a, b)[i] == a[i / 2] && i == 2 * (i / 2);` | ✓ known |
| probe `assert i % 2 == 1 ==> Court(a, b)[i] == b[i / 2] && i - 1 == 2 * (i / 2);` | ✓ known |
| probe `assert Best(Round(p)[..t + 1]) == Max(Best(Round(p)[..t]), Round(p)[t]);` | ✗ unknown |

### Induction on a prefix length

**R3 · `{:induction false}` plus a recursive call at `i - 1`** changes the **context**: the call
`R3_double(s, i - 1)` is the induction hypothesis, the lemma's own `ensures` for the prefix one
shorter (the probe before it fails). Then each side's prefix grows by one element, and each side
needs its own R1 call: one on `s`, one on `Dbl(s)`. `{:induction false}` turns off Dafny's
automatic induction, so the recursive call shows as a step. In the exercise, `ContractSum` has
the same shape: count how much each prefix grows (W1 shows the count on a different pairing).
Placeholders: `s: seq<nat>`, `Dbl(s)` every rating doubled, `0 <= i <= |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert Best(Dbl(s)[..i - 1]) == 2 * Best(s[..i - 1]);` | ✗ unknown |
| off R3 `R3_double(s, i - 1);` | ✗ postcondition `ensures Best(Dbl(s)[..i]) == 2 * Best(s[..i])` |
| off R3 `R1_unfold(s, i - 1);` | ✗ postcondition `ensures Best(Dbl(s)[..i]) == 2 * Best(s[..i])` |
| off R3 `R1_unfold(Dbl(s), i - 1);` | ✗ postcondition `ensures Best(Dbl(s)[..i]) == 2 * Best(s[..i])` |

### Splitting on the parity of a position

**R4 · `forall i | R(i) ensures Q(i) { if i % 2 == 0 { L1(..); } else { L2(..); } }`** changes
the **context**. One lemma call covers one index. The `forall` statement makes the calls for an
arbitrary `i` of its range, and the `if` picks what each parity needs, at arguments written in
terms of `i` (here `i / 2`). Afterwards `forall i :: R(i) ==> Q(i)` is known. A call whose
`requires` holds only in one case (in the exercise, `SumSnoc(a, i - 1)` needs `i >= 1`, true for
odd `i`) goes inside that branch. Placeholders: `a`, `b` two draws of the same length,
`Court(a, b)` the order of play, `AtMost(s, j)`: `s[j] <= Best(s)` (a guide object, proved).

| Experiment | Verifier |
|---|---|
| probe `assert Court(a, b)[i] <= Max(Best(a), Best(b));` | ✗ unknown |
| off R4 `if i % 2 == 0 { AtMost(a, i / 2); } else { AtMost(b, i / 2); }` | ✗ forall postcondition `forall i \| 0 <= i < 2 * \|a\| ensures Court(a, b)[i] <= Max(Best(a), Best(b)) {` |

### A lemma for every level of a run

**R5 · a lemma for every state of a run** changes the **goal list**. `Back(p, k, j, c)` is a loop
written as a recursion: its recursive call changes both the level `j` and the sequence `c` it
carries. A claim about one start (`R5_top`: `j = k`, `c` the champion's rating alone) is no
induction you can run, because the call's `c` is a different sequence. So state the claim for
**every** `j` and **every** `c` that meets an invariant (here: every entry of `c` is `x`), prove
that by induction on `j` (`R5_back`: the recursive call at `(j - 1, Court(c, c))` is the
hypothesis), then call it once at the start (`R5_top`). The goal list changes twice: the run's
claim becomes the invariant lemma's `ensures`, and at each call the invariant becomes a
`requires` to prove. Here `Court(c, c)` meets the invariant with no step (a probe), and so does
the start; in the exercise the next level's invariant needs the `ExpandScans` milestone first.
Write the parameters in the order `p, k, j, c`: the default measure (the parameters in order)
then shrinks at `j - 1`, and no `decreases` is needed. `{:induction false}` is on `R5_back` so the
recursive call shows as a step; without it Dafny's automatic induction makes it by itself (in
the exercise too, so your invariant lemma's recursive call may be redundant). Placeholders:
`Draw(k)` = 2^k, a line-up `p` with `|p| == Draw(k)`, `Stage(p, k, j)` the line-up after `j`
rounds, `c` of size `Draw(k - j)`, `x` a rating.

| Experiment | Verifier |
|---|---|
| probe `assert Stage(p, k, j) == Round(Stage(p, k, j - 1));` | ✓ known |
| probe `assert forall t :: 0 <= t < \|Court(c, c)\| ==> Court(c, c)[t] == x;` | ✓ known |
| off R5 `R5_back(p, k, j - 1, Court(c, c), x);` | ✗ postcondition `ensures forall i :: 0 <= i < \|p\| ==> Back(p, k, j, c)[i] == x` |
| probe `assert forall t :: 0 <= t < 1 ==> [Stage(p, k, k)[0]][t] == Stage(p, k, k)[0];` | ✓ known |
| off R5 `R5_back(p, k, k, [Stage(p, k, k)[0]], Stage(p, k, k)[0]);` | ✗ postcondition `ensures forall i :: 0 <= i < \|p\| ==> Back(p, k, k, [Stage(p, k, k)[0]])[i] == Stage(p, k, k)[0]` |

### Worked combination

**W1 · R1 + R2 + R3:** the first `2i` slots of the order of play have the same best rating as
the first `i` players of the two draws together:
`Best(Court(a, b)[..2 * i]) == Max(Best(a[..i]), Best(b[..i]))`. By induction on `i`: the
hypothesis at `i - 1` (R3), then one unfolding per element gained. Here the comprehension
`Court(a, b)` is the **longer** sequence: its prefix grows by two slots (two R1 calls on it), and
each draw's prefix by one player (one R1 call each). Each of the five calls is needed.

| Experiment | Verifier |
|---|---|
| off W1 `W1_court(a, b, i - 1);` | ✗ postcondition `ensures Best(Court(a, b)[..2 * i]) == Max(Best(a[..i]), Best(b[..i]))` |
| off W1 `R1_unfold(Court(a, b), 2 * i - 2);` | ✗ postcondition `ensures Best(Court(a, b)[..2 * i]) == Max(Best(a[..i]), Best(b[..i]))` |
| off W1 `R1_unfold(Court(a, b), 2 * i - 1);` | ✗ postcondition `ensures Best(Court(a, b)[..2 * i]) == Max(Best(a[..i]), Best(b[..i]))` |
| off W1 `R1_unfold(a, i - 1);` | ✗ postcondition `ensures Best(Court(a, b)[..2 * i]) == Max(Best(a[..i]), Best(b[..i]))` |
| off W1 `R1_unfold(b, i - 1);` | ✗ postcondition `ensures Best(Court(a, b)[..2 * i]) == Max(Best(a[..i]), Best(b[..i]))` |

In the exercise, `ContractSum` makes the same count the other way round: there the comprehension
`Contract(a)` is the shorter sequence. `ExpandScans` is R4's forall statement: work out which calls
each parity needs (the paragraph "Why it works" above). `ScanOK` is R5: an invariant lemma for
every level of the down-sweep, with `ExpandScans` before its recursive call, called once at the
top.

## Traps

- **Induction on `ScanOK` itself goes nowhere.** `ScanOK` fixes the start `(k, [0])`;
  `DownSweep`'s recursive call is at `(k - 1, Expand(…))`, which is not an instance of `ScanOK`.
  The induction is on your own invariant lemma, for every level `j` and every `s` (R5).
- **Parameter order of the invariant lemma.** With `s` before `j` and no `decreases`, the
  default measure looks at `s` first, and `Expand(…, s)` is not a part of `s`: "cannot prove
  termination". Order the parameters `a, k, j, s`, or write `decreases j`.
- **The milestone comes before the recursive call.** Without the `ExpandScans` call, the recursive
  call fails its requires about `s` ("a precondition for this call could not be proved"): the
  expanded array is the scan of level `j - 1` only by `ExpandScans`.
- **Your invariant lemma's recursive call may be redundant.** Without `{:induction false}` Dafny's
  automatic induction supplies it; that is fine. `ExpandScans` is not redundant.
- **Unfold on both sides.** `Sum(Contract(a)[..i])` does not unfold by itself any more than
  `Sum(a[..2 * i])` does: `ContractSum` needs a `SumSnoc` call on `Contract(a)` as well as two on
  `a`.
- **`SumSnoc(a, i - 1)` only for odd `i`.** At `i = 0` its index `-1` breaks `requires
  0 <= j < |a|`. Put it inside `if i % 2 == 1`; the even case needs only `ContractSum`.
- **No `Pow` lemma is needed.** The sizes `|UpSweep(a, k, j)| == Pow(k - j)` are the frozen
  `ensures`, `Pow(k - j + 1) == 2 * Pow(k - j)` unfolds by itself, and the cases `j = 0`
  (`DownSweep` returns `s`, level 0 is `a`) and the top (`[0]`, `Sum(x[..0]) == 0`) verify with no
  step.
- **Exclusive, not inclusive.** `Sum(a[..i])` stops at `a[i - 1]`. The right child `2t + 1` gets
  `s[t] + a[2t]`: the left sibling's up-sweep value, not its own.
- **Synchronous semantics, in place.** Unlike M227, this kernel needs no second buffer: within one
  level, thread `t` reads and writes only its own two cells, so the synchronous model is valid.
  What is proved is the level-by-level algorithm; the map from levels to `temp[]` is the frozen
  comment's.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact: a hypothesis, an
  unfolding, or a case.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a last-element sum one step | `assert s[..k + 1][..k] == s[..k];` in a lemma of its own, called per element | R1 |
| an element of a level, `/` and `%` by 2 | known with no step: `Contract(a)[t]`, `Expand(a, s)[i]` | R2 |
| unfold a sum over a slice of a comprehension | the R1 lemma, called on the comprehension as well | R2, W1 |
| induction on a prefix length | `{:induction false}`; `if i > 0 { L(.., i - 1); <unfoldings> }` | R3 |
| a prefix of one sequence vs a prefix of a paired one | R3, then one unfolding per element each prefix gains | W1 |
| a fact at every position, by parity | `forall i \| 0 <= i < n ensures Q(i) { L(.., i / 2); if i % 2 == 1 { … } }` | R4 |
| a call legal in one case only | inside that branch of the `if` | R4 |
| a claim about the start of a run | a lemma for every level `j` and every carried `s` meeting an invariant; call it once at the start | R5 |
| induction on the level, run going down | `if j > 0 { <fact for the next s>; L(a, k, j - 1, <next s>); }` | R5 |
| termination of that lemma | parameters in the order `a, k, j, s` (default measure), or `decreases j` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
