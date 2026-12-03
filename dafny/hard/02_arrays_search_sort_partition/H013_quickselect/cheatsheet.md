# H013 · Quickselect: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `while`/`for` loops with invariants, arrays and
slices `a[lo..hi]`, `multiset(s)`; method contracts on an array range (the range is permuted, the
rest unchanged) and H012's Partition with its Swap milestone
([H012 cheatsheet](../H012_quicksort/cheatsheet.md)); a membership assert at a multiset (H002's
R2). **New here:** a `while true` loop that ends only by `return`, a fence invariant (a
two-index `forall` across a split point), a ghost snapshot at the start of a loop pass, carrying
facts across a call that permutes a window, and splitting a multiset into three slices.

**Modeling (topic 02):** integers are unbounded `int` (no overflow); arrays are `array<int>`.
A method on a range `[lo, hi)` states three things: the range is permuted
(`multiset(a[lo..hi]) == multiset(old(a[lo..hi]))`), everything outside is unchanged, and
`modifies a`. A selection spec, like a sort spec, states the order (everything before `k` is
`<= a[k]`, everything after is `>= a[k]`) AND the permutation; without the multiset, writing
zeros everywhere would meet it. The algorithm's characteristic step, `Partition`, is frozen with
its own contract, but the spec cannot see running time: a full sort also meets `QuickSelect`'s
ensures (H012's `QS(a, 0, a.Length)` plus H012's two R10 slice equalities verifies as the body).
Expected linear time is not checkable here.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H013` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that `return` (or the end), the context does not imply that `ensures` | an invariant, or a lemma call that restores the missing fact |
| this invariant could not be proved to be maintained by the loop (+ related location inside `Fenced`) | one pass of the body loses the invariant; with a predicate, the related location points into its body | after a call that modifies the array, the lemma that carries the fact across it |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny guessed no measure (the guard `true` is not a comparison) | `decreases hi - lo` |
| decreases expression might not decrease (at `while true`) | some pass that does not return leaves the window as wide as before | narrow past the pivot: `hi := p` and `lo := p + 1` (not `lo := p` or `hi := p + 1`) |
| possible violation of postcondition of forall statement | the body of a `forall i, j \| … ensures …` statement does not prove its `ensures` for every case | a step in each case (R2's assert) |
| assertion might not hold | the asserted fact is not known there | the step that supplies it |
| index out of range | an invariant reads `a[k]` for `k < i` before the invariant that bounds `i` | put the bounding invariant first |
| Verification out of resource (QuickSelect) | the method's context is too big for the slice-splitting steps | move them into a lemma (`WindowPerm`) |

---

## Part 1 · `Partition`

Statement: H012's `Partition` milestone, unchanged and now frozen: the last cell is the pivot;
afterwards it sits at `p`, everything in `[lo, p)` is `<= a[p]`, everything in `(p, hi)` is
`> a[p]`, the window is permuted and the rest of `a` is unchanged. The constructs are H012's: the
loop shape of H012's W1 (two regions instead of one), range-multiset and frame invariants (H012's R3) and the `Swap` milestone
(H012's R1). Its SKELETON lists the six invariants; the one new rule is their order: the boundary
`lo <= i <= j` comes first, since the left-region invariant reads `a[k]` for `k < i`.

## Part 2 · `QuickSelect`

Statement: keep a window `[lo, hi)` that contains `k`. Partition it; if the pivot lands on `k`,
stop; otherwise keep only the side that holds `k`. Two fences say why the discarded sides can be
forgotten for good: `Fenced(a[..], lo)` (everything left of `lo` is `<=` everything from `lo` on)
and `Fenced(a[..], hi)`. The milestones `KeepFence` and `WindowPerm` carry the fences and the
whole-array multiset across each `Partition` call. The loop is **W2 with a window `[lo, hi)`
instead of a suffix**, and `KeepFence` is **W1 mirrored (`<=` for `>=`) with both cases**: the
pair's right index in the window, or its left index.

### The loop

**R1 · `while true` with `decreases e` and `return`** changes the **goal list**. The guard never
fails, so the loop ends only at a `return`, where every `ensures` is a goal; the invariants are not
checked on that pass. After the loop the verifier knows `!true`, so that point is unreachable.
Dafny guesses no measure for the guard `true`: every pass that does not return must make `e`
smaller and keep it `>= 0`. Placeholders: a window `[lo, hi)` of `int`s around a target `t`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases hi - lo` | ✗ termination `while true` |
| probe `assert lo < hi;` | ✓ known |
| probe `assert false;` | ✓ known |

In the exercise, `hi := p` and `lo := p + 1` both shrink `hi - lo`, because `lo <= p < hi`. An
off-by-one (`lo := p` or `hi := p + 1`) can leave the window unchanged: "decreases expression might
not decrease" at `while true`.

### Facts across a call that permutes part of the array

**R2 · `assert t[j] in multiset(s[lo..]);`** changes the **context**. `t[lo..]` is a permutation of
`s[lo..]` and `t[j]` (with `j >= lo`) is one of `t[lo..]`'s elements. The verifier sees that half
by itself, but does not carry it across the multiset equation. Asserting the membership **at the
multiset** connects the two: afterwards `t[j]` is known to be some element of `s[lo..]`, so a fact
about all of them applies. No `:|` witness is needed. Placeholders: `s t: seq<int>` of equal
length, a suffix start `lo`, a bound `x`.

| Experiment | Verifier |
|---|---|
| probe `assert t[j] in t[lo..];` | ✓ known |
| probe `assert t[j] in s[lo..];` | ✗ unknown |
| off R2 `assert t[j] in multiset(s[lo..]);` | ✗ postcondition `ensures t[j] <= x` |

**R3 · `assert s == s[..lo] + s[lo..];`** changes the **context**. `multiset(u + v) ==
multiset(u) + multiset(v)` is known only on a written `u + v`. Writing `s` and `t` as two pieces
splits both multisets; the pieces left of `lo` are equal by one more extensionality step; the
pieces from `lo` on have equal multisets by the `requires`. Each of the three steps is needed. In
the exercise the window is in the middle, so there are three pieces (`s[..lo] + s[lo..hi] +
s[hi..]`) and two outer equalities. Placeholders: `s t: seq<int>`, a split point `lo`.

| Experiment | Verifier |
|---|---|
| off R3 `assert s == s[..lo] + s[lo..];` | ✗ postcondition `ensures multiset(t) == multiset(s)` |
| off R3 `assert t == t[..lo] + t[lo..];` | ✗ postcondition `ensures multiset(t) == multiset(s)` |
| off R3 `assert t[..lo] == s[..lo];` | ✗ postcondition `ensures multiset(t) == multiset(s)` |

**R4 · `ghost var before := b[..];` at the start of a pass** changes the **context**: it names the
array's contents at that point. A callee's `ensures` say `old(…)` for "just before the call", but
in your own method `old(…)` always means the method's start. To hand "the array before this call"
to a lemma, snapshot it first and pass `before` and `b[..]`. Placeholders: `b: array<int>` with
at least two cells, and `Turn(b, lo)`, which permutes `b[lo..]` and leaves `b[..lo]` alone.

| Experiment | Verifier |
|---|---|
| probe `assert multiset(b[1..]) == multiset(old(b[1..]));` | ✗ unknown |
| probe `assert multiset(b[1..]) == multiset(before[1..]);` | ✓ known |
| off R4 `R3_whole(before, b[..], 1);` | ✗ invariant maintained `invariant multiset(b[..]) == multiset(old(b[..]))` |

### Worked combinations

**W1 · R2 inside a `forall` statement over two indices:** permuting the suffix from `lo` on keeps
a fence `Over(t, m)` at any `m <= lo` (`Over` is the mirrored fence: big elements first). A pair
`i < m <= j` with `j < lo` is unchanged; when `j` is in the suffix, R2 names `t[j]` as an element
of `s`'s suffix, which lies right of `m`, and the old fence applies. `KeepFence` in the exercise
also has the case where `i` is in the window (a fence at `m >= hi`).

| Experiment | Verifier |
|---|---|
| off W1 `assert t[j] in multiset(s[lo..]);` | ✗ forall postcondition `forall i, j \| 0 <= i < m <= j < \|t\| ensures t[i] >= t[j] {` |

**W2 · R1 + R4 + W1 + R3:** a `while true` loop that calls `Turn` on a shrinking suffix and keeps
the fence at `m` and the whole multiset. Each pass: snapshot (R4), the call, then one lemma per
fact the call made the verifier forget.

| Experiment | Verifier |
|---|---|
| off W2 `decreases b.Length - lo` | ✗ termination `while true` |
| off W2 `W1_keep_over(before, b[..], lo, m);` | ✗ invariant maintained `invariant Over(b[..], m)` · ✗ postcondition `ensures Over(b[..], m)` |
| off W2 `R3_whole(before, b[..], lo);` | ✗ invariant maintained `invariant multiset(b[..]) == multiset(old(b[..]))` · ✗ postcondition `ensures multiset(b[..]) == multiset(old(b[..]))` |

The exercise adds what W2 lacks: a window `[lo, hi)` with a fence at each end, and the narrowing.
The narrowing needs **no step**: after `hi := p`, the new fence at `p` follows from the two old
fences and Partition's two order ensures (everything in `[lo, p)` is `<= a[p]`, everything in
`(p, hi)` is `> a[p]`), and the same for `lo := p + 1`.

## Traps

- **Partition's call forgets the fences.** It `modifies a`, so afterwards only its ensures are
  known about `a`, and they speak about the window only. Both fences and the whole-array multiset
  need a lemma call after every `Partition` (the SKELETON's checkpoints show the errors).
- **`old(a[..])` in the loop is the method's start,** not the pass's start. A lemma about "before
  and after this call" needs a `ghost var before := a[..];` taken before the call (R4).
- **The slice-splitting steps inline run out of resource.** With the four `WindowPerm` asserts
  written in `QuickSelect`'s body instead of a lemma, leaving out any one of the last three gives
  "Verification out of resource (QuickSelect)" rather than a pointed error. In a lemma of its own,
  each missing step is a plain postcondition error.
- **Invariant order in Partition.** With `lo <= i <= j` after the left-region invariant: "index
  out of range" on `a[k]` there.
- **No `decreases`, no termination.** For `while true` Dafny guesses no measure: write
  `decreases hi - lo`. With it, an off-by-one narrowing (`lo := p`, `hi := p + 1`) gives
  "decreases expression might not decrease" at `while true`.
- **A full sort meets the spec.** `QS(a, 0, a.Length)` from H012, followed by H012's two R10
  steps (`a[0..a.Length] == a[..]`, now and inside `old`), verifies as the body; the call alone
  fails on the multiset ensures. Any sort works the same way; the spec cannot ask for expected
  linear time. The exercise is the fenced-window loop.
- **`:|` is not needed.** Membership at the multiset (R2) is enough for KeepFence; no witness has
  to be named.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop that ends only by `return` | `while true invariant … decreases hi - lo { … return; … }` | R1 |
| the window shrinks on both sides | `hi := p;` or `lo := p + 1;` with `lo <= p < hi` | R1 |
| everything left of `m` is `<=` everything from `m` on | `Fenced(s, m)`: `forall i, j :: 0 <= i < m <= j < \|s\| ==> s[i] <= s[j]` | W1 |
| an element of a permuted slice comes from the old slice | `assert t[j] in multiset(s[lo..hi]);` | R2 |
| prove a two-index fact case by case | `forall i, j \| R(i, j) ensures Q(i, j) { if … { step } }` | W1 |
| whole multiset from a permuted window | `assert s == s[..lo] + s[lo..hi] + s[hi..];` (and for `t`), outer pieces equal | R3 |
| the array at the start of this pass | `ghost var before := a[..];` before the call | R4 |
| restore facts after a call that modifies `a` | a lemma call with `before` and `a[..]` | R4, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
