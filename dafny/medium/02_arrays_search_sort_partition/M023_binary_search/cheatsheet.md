# M023 · Binary search: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, arrays,
sequences and slices `a[..]`. **New here:** using an all-pairs sorted precondition, a half-open
window `[lo, hi)` with its bounds invariant, the midpoint of a window, termination measures
(`decreases`), and `return` from inside a loop.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M023` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that `return` does not imply that `ensures` | an invariant that supplies the missing fact (here: one per side of the window) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | a fact the step needs (the sorted precondition, R1), or a move that keeps it (`hi := mid`, not `mid - 1`) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values (`hi := a.Length`, not `a.Length - 1`) |
| index out of range | `a[i]` with `i` not known to be in `0 .. a.Length - 1` | the bounds invariant `0 <= lo <= hi <= a.Length` (R2) |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny's measure (guessed, or your `decreases`) is not shown to shrink in every pass | make every pass shrink the window (`lo := mid + 1`, return on a hit), or write `decreases hi - lo` (R4) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `BinarySearch`

Statement: `a` is sorted (every pair of indices `i < j` has `a[i] <= a[j]`). Return an index of `a`
holding `key`, or `-1`, and then `key` must not occur in `a` at all (`key !in a[..]`). The intended
cost is O(log n) comparisons, but the spec does not check the cost. The problem's `BANNED: :|` line
forbids the such-that operator `:|` outside the spec, so the index has to come from a search.

### Using the sorted precondition

**R1 · an all-pairs sorted precondition** `requires forall p, q :: 0 <= p < q < |s| ==> s[p] <= s[q]`
changes the **context**: for any two indices the verifier meets, it knows their elements are in
order. So one comparison at `m` settles a whole side: `s[m] < x` gives `s[k] < x` for every
`k <= m`. That is why binary search may throw away half of the window after one comparison. The
adjacent form (`s[p] <= s[p + 1]`) says the same thing mathematically, but chaining it over a
distance needs an induction the verifier does not do by itself. Placeholders: `s: seq<int>`, an
index `m`, a value `x` with `s[m] < x`.

| Experiment | Verifier |
|---|---|
| off R1 `requires forall p, q :: 0 <= p < q < \|s\| ==> s[p] <= s[q]` | ✗ postcondition `ensures forall k :: 0 <= k <= m ==> s[k] < x` |
| probe `assert s[0] <= s[m];` | ✓ known |
| probe `assert forall k :: m <= k < \|s\| ==> s[m] <= s[k];` | ✓ known |
| probe `assert t[0] <= t[j];` | ✗ unknown |

The last probe is in `R1_adjacent`, whose precondition is the adjacent form.

### The window

**R2 · a half-open window** `lo, hi := 0, b.Length; while lo < hi` with the bounds invariant
`0 <= lo <= hi <= b.Length` changes the **goal list** (the three loop goals). The window `[lo, hi)`
holds the elements still in play; inside the loop it is nonempty, so `b[lo]` and `b[hi - 1]` are
safe to read. After the loop the guard is false and `lo <= hi` still holds, so `lo == hi`: the
window is empty, and facts about "left of `lo`" and "from `hi` on" together cover the whole array.
Placeholders: `b: array<int>`; each pass drops one element from one end.

| Experiment | Verifier |
|---|---|
| off R2 `invariant 0 <= lo <= hi <= b.Length` | ✗ postcondition `ensures 0 <= lo == hi <= b.Length` · ✗ index `if b[lo] % 2 == 0` |
| probe `assert lo == hi;` | ✓ known |

**R3 · the midpoint** `mid := lo + (hi - lo) / 2` changes the **context**: `lo <= mid < hi`, but only
when the window is **nonempty** (`lo < hi`, which the loop guard gives you). Then both halves that
leave `mid` out are smaller than the window: `[lo, mid)` because `mid < hi`, and `[mid + 1, hi)`
because `mid + 1 > lo`. The half `[mid, hi)` need not be smaller: when `hi == lo + 1`, `mid == lo`.
Placeholders: integers `lo`, `hi`.

| Experiment | Verifier |
|---|---|
| off R3 `requires lo < hi` | ✗ postcondition `ensures lo <= mid < hi` |
| probe `assert mid - lo < hi - lo;` | ✓ known |
| probe `assert hi - (mid + 1) < hi - lo;` | ✓ known |
| probe `assert hi - mid < hi - lo;` | ✗ unknown |

### Termination

**R4 · `decreases hi - lo`** changes the **goal list**: every pass must make `hi - lo` smaller, and
it must not go below 0. For a guard `lo < hi` Dafny guesses this measure by itself, so the exercise
needs no `decreases` line, but its goal is still there: a pass that does not shrink the window
(`lo := mid`, or a hit that does not `return`) fails with "cannot prove termination". Dafny cannot
guess a measure when the guard is not a comparison, as in `while true` with a `break`, which is the
guide's setting. Placeholders: `n: nat`; a `ghost var w` records the width at the start of a pass
(a `ghost` variable exists only for the verifier and is erased from compiled code).

| Experiment | Verifier |
|---|---|
| off R4 `decreases hi - lo` | ✗ termination `while true` |
| probe `assert hi - lo < w;` | ✓ known |

### Leaving the loop early

**R5 · `return e;` inside a loop** changes the **goal list**: the method ends there, so its `ensures`
must hold at that point (with the result equal to `e`), and the loop invariant is not checked for
that pass. Without the return, the pass goes on and must keep the invariant. Placeholders:
`b: array<int>`; the method returns the first negative entry's index, or `-1`.

| Experiment | Verifier |
|---|---|
| probe `assert forall k :: 0 <= k <= i ==> b[k] >= 0;` | ✗ unknown |
| off R5 `return i;` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> b[k] >= 0` |

The probe sits just before the `return`: the invariant at `i + 1` is false there, and the return is
what makes that harmless.

### Worked combinations

**W1 · R1 + R2 + R3:** the first `true` entry of a monotone boolean array `b` (once true, true to the
end). The window `[lo, hi)` is the part not yet decided: left of `lo` every entry is false, from `hi`
on every entry is true. One look at `b[mid]` decides a whole half because `b` is monotone in the
all-pairs form (R1), and both moves (`hi := mid`, `lo := mid + 1`) shrink the window (R3).

| Experiment | Verifier |
|---|---|
| off W1 `requires forall p, q :: 0 <= p < q < b.Length && b[p] ==> b[q]` | ✗ invariant maintained `invariant forall k :: 0 <= k < lo ==> !b[k]` · ✗ invariant maintained `invariant forall k :: hi <= k < b.Length ==> b[k]` |
| off W1 `invariant forall k :: 0 <= k < lo ==> !b[k]` | ✗ postcondition `ensures forall k :: 0 <= k < r ==> !b[k]` |
| off W1 `invariant forall k :: hi <= k < b.Length ==> b[k]` | ✗ postcondition `ensures forall k :: r <= k < b.Length ==> b[k]` |

**W2 · R2 + R5:** look for `x` from both ends of an unsorted array, one element per side and pass.
The window is what is left to look at: `x` is not left of `lo` and not from `hi` on. A hit returns at
once (R5). After the loop `lo == hi` (R2), so the two sides cover the array, and `x !in b[..]`
follows with no extra step: `x in b[..]` means "some index of `b` holds `x`".

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall k :: hi <= k < b.Length ==> b[k] != x` | ✗ postcondition `ensures r < 0 ==> x !in b[..]` |
| off W2 `if b[hi - 1] == x { return hi - 1; }` | ✗ invariant maintained `invariant forall k :: hi <= k < b.Length ==> b[k] != x` |
| probe `assert forall k :: 0 <= k < b.Length ==> b[k] != x;` | ✓ known |

The exercise combines the two: W1's window, midpoint and side invariants, with W2's three outcomes
(a hit returns, otherwise one side moves) and its `!in` conclusion.

## Traps

- **`lo := mid` does not shrink the window** when `hi == lo + 1` (then `mid == lo`, R3). It fails with
  "cannot prove termination". Since `a[mid]` is already ruled out, move past it: `lo := mid + 1`.
- **`hi := mid - 1` breaks the half-open window.** `hi` is one past the last candidate, so after
  ruling out `a[mid]` the new `hi` is `mid`. `mid - 1` can drop below `lo` and skips `a[mid - 1]`:
  "this invariant could not be proved to be maintained by the loop".
- **Start with `hi := a.Length`, not `a.Length - 1`.** The window is half-open; with `a.Length - 1`
  the bounds invariant (empty array) and the right-side invariant are false on entry: "this loop
  invariant could not be proved on entry".
- **A hit must `return`.** If the equal case changes nothing, the window does not shrink, and Dafny
  reports "cannot prove termination" (R4).
- **`(lo + hi) / 2` is fine on Dafny's `int`** (no overflow); `lo + (hi - lo) / 2` is the habit from
  machine integers, and the same form works in Verus.
- **`:|` is banned.** `idx :| 0 <= idx < a.Length && a[idx] == key` (Dafny picks some index with
  that property) after testing `key in a[..]` would meet the spec with no loop at all. `./check`
  reports it as "banned for this problem: :|".
- **The spec does not check O(log n).** A linear scan also meets this spec; cost is checked in a later
  problem with a probe budget.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use sortedness at two indices | nothing: the all-pairs `requires` gives `a[i] <= a[j]` for any `i < j` you mention | R1 |
| a search window | `var lo, hi := 0, a.Length; while lo < hi` | R2 |
| keep indices in bounds | `invariant 0 <= lo <= hi <= a.Length` | R2 |
| "key is not outside the window" | one `forall` invariant for `[0, lo)` and one for `[hi, a.Length)` | R2, W1 |
| the midpoint | `var mid := lo + (hi - lo) / 2;` (inside the window when `lo < hi`) | R3 |
| shrink the window | `lo := mid + 1;` or `hi := mid;` | R3, R4 |
| termination of `while lo < hi` | nothing (guessed); otherwise `decreases hi - lo` | R4 |
| stop on a hit | `return mid;` inside the loop: the `ensures` must hold there | R5 |
| `key !in a[..]` | nothing extra once every index is ruled out | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
