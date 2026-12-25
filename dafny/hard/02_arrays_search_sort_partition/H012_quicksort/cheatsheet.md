# H012 · Quicksort: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`/`modifies`, loops with
invariants, `for` loops, arrays, sequences, slices `a[lo..hi]`, multisets `multiset(s)`, `old(e)`,
and the `forall x | R(x) ensures Q(x) { … }` statement. **New here:** simultaneous assignment and
range multisets, frame postconditions, carrying a range contract through a loop, membership through
a multiset, pairwise proofs over a concatenation, `decreases` for recursion on ranges, ghost
snapshots, slice equality across calls, splitting a slice, and `a[lo..a.Length]` versus `a[lo..]`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H012` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant, `assert` or lemma call that supplies the missing fact |
| a precondition for this call could not be proved (+ related location: the `requires`) | the caller does not know the callee's `requires` at the call | supply the fact before the call (R8: a slice equality; R7: a snapshot) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | a stronger invariant (bounds such as `lo <= i <= j`), or a step in the body |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary element | a lemma call or a membership `assert` in the body (R4, R5, R7) |
| cannot prove termination; try supplying a decreases clause | Dafny's guessed measure does not shrink at a recursive call | `decreases hi - lo` (R6) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| index out of range | an index is not known to be in bounds | a bound in an invariant or `requires` |
| Verification out of resource | the verifier gave up searching, often because a needed fact was missing and it searched blindly | add the missing intermediate fact as an `assert` (R9) |

---

## Part 1 · `Swap`

Statement: swap `a[i]` and `a[j]`; promise the two values, the unchanged other cells, and that the
range `a[lo..hi]` (which holds both cells) is a permutation of what it was.

**R1 · `a[i], a[j], a[k] := a[j], a[k], a[i];`** (simultaneous assignment) changes the **context**:
every right-hand side is read first, then every cell is written, so each cell receives an old value
and every other cell keeps its own. The multiset of the whole array `a[..]` is then known, but the
multiset of a slice `a[lo..hi]` is a different term. For a two-cell swap the verifier still finds
it (measured on this exercise's `Swap`). For the three-cell rotation in the guide it needs the slice
spelled out as a sequence display, `assert a[lo..lo + 3] == [old(a[lo + 1]), old(a[lo + 2]), old(a[lo])];`.
Placeholders: `a: array<int>`, the three cells `lo`, `lo + 1`, `lo + 2`.

| Experiment | Verifier |
|---|---|
| off R1 `a[lo], a[lo + 1], a[lo + 2] := a[lo + 1], a[lo + 2], a[lo];` | ✗ assertion `assert a[lo..lo + 3] == [old(a[lo + 1]), old(a[lo + 2]), old(a[lo])];` |
| probe `assert multiset(a[..]) == multiset(old(a[..]));` | ✓ known |
| probe `assert multiset(a[lo..lo + 3]) == multiset(old(a[lo..lo + 3]));` | ✗ unknown |
| off R1 `assert a[lo..lo + 3] == [old(a[lo + 1]), old(a[lo + 2]), old(a[lo])];` | ✗ postcondition `ensures multiset(a[lo..lo + 3]) == multiset(old(a[lo..lo + 3]))` |

Without the assignment only the display assert fails: a failed `assert` is still assumed afterwards,
so the postconditions follow from it.

## Part 2 · `Partition`

Statement: rearrange `a[lo..hi]` around a pivot value and return `p` so that `a[p]` is the pivot, every cell of `[lo, p)` is `<=` it, every cell of `(p, hi)` is `>` it, the
range is a permutation, and the cells outside the range are unchanged.

**R2 · a frame postcondition** `ensures forall k :: 0 <= k < lo || hi <= k < a.Length ==> a[k] == old(a[k])`
changes the **context** of every **caller**. After a call to a method with `modifies a`, the caller
knows nothing about `a`'s cells except what the callee's `ensures` say. So a range method promises
two things: the range is a permutation (multiset) and the outside is unchanged (frame). Partition's
loop relies on Swap's; QS relies on Partition's and on its own. Placeholders: `R2_SwapEnds(a, lo, hi)`
swaps the two ends of the range; `R2_caller` calls it on `[1, 3)`.

| Experiment | Verifier |
|---|---|
| off R2 `ensures forall k :: 0 <= k < lo \|\| hi <= k < a.Length ==> a[k] == old(a[k])` | ✗ postcondition `ensures a[0] == old(a[0]) && a[3] == old(a[3])` |
| probe `assert multiset(a[1..3]) == multiset(old(a[1..3]));` | ✓ known |
| probe `assert a[1] == old(a[1]);` | ✗ unknown |

**R3 · the range contract as loop invariants** `invariant multiset(a[lo..hi]) == multiset(old(a[lo..hi]))`
and the frame invariant change the **goal list**. A loop forgets everything about the cells of an
array it may write, so the method's two promises must be carried through the loop as invariants.
`old(…)` in a loop invariant means the method's start, as in `ensures`. Placeholders:
`R3_reverse(a, lo, hi)` reverses the range with a `for` loop.

| Experiment | Verifier |
|---|---|
| off R3 `invariant multiset(a[lo..hi]) == multiset(old(a[lo..hi]))` | ✗ postcondition `ensures multiset(a[lo..hi]) == multiset(old(a[lo..hi]))` |
| off R3 `invariant forall k :: 0 <= k < lo \|\| hi <= k < a.Length ==> a[k] == old(a[k])` | ✗ postcondition `ensures forall k :: 0 <= k < lo \|\| hi <= k < a.Length ==> a[k] == old(a[k])` |

**W1 · R1 + R3:** one pass that carries the largest element of `a[lo..hi)` to `a[hi - 1]`. A role
invariant ("everything scanned so far is `<=` the current cell `a[j]`") plus the two promises as
invariants (R3); the body swaps two neighbours (R1: the verifier keeps the range multiset by
itself). Partition's loop has the same shape with two regions instead of one.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall k :: lo <= k <= j ==> a[k] <= a[j]` | ✗ postcondition `ensures forall k :: lo <= k < hi ==> a[k] <= a[hi - 1]` |
| off W1 `invariant multiset(a[lo..hi]) == multiset(old(a[lo..hi]))` | ✗ postcondition `ensures multiset(a[lo..hi]) == multiset(old(a[lo..hi]))` |
| off W1 `invariant forall k :: 0 <= k < lo \|\| hi <= k < a.Length ==> a[k] == old(a[k])` | ✗ postcondition `ensures forall k :: 0 <= k < lo \|\| hi <= k < a.Length ==> a[k] == old(a[k])` |

## Part 3 · `PermBound`

Statement: if `s` and `t` have the same multiset, a bound that holds for every element of `s`
(`<= b`, or `> b`) holds for every element of `t`.

**R4 · `assert x in multiset(t);`** changes the **context**. The verifier knows
`x in multiset(s) <==> x in s`, but uses it only for a term `x in multiset(…)` that occurs in the
proof. Naming it makes membership travel across a multiset equality: `x in t`, so
`x in multiset(t)`, which is `multiset(s)`, so `x in s`. For a statement about every `x`, put the
step in the body of a `forall x | x in t ensures x in s { … }` statement. Placeholders:
`s t: seq<int>` with equal multisets, `x in t`.

| Experiment | Verifier |
|---|---|
| probe `assert x in s;` | ✗ unknown |
| off R4 `assert x in multiset(t);` | ✗ postcondition `ensures x in s` |

## Part 4 · `Combine`

Statement: two sorted sequences `L` and `R`, every element of `L` `<= pivot`, every element of `R`
`> pivot`; then `L + [pivot] + R` is sorted.

**R5 · a pairwise `forall i, j | 0 <= i < j < |u| ensures … { … }` over a concatenation `u`**
changes the **context**: the body proves one pair `(i, j)` at a time, split by where `i` and `j`
fall. Indexing into `s + [x]` is known by itself; but when an element is bounded only through a
membership fact (`forall y :: y in s ==> …`), name its membership (`assert u[i] in s;`) so the fact
applies to it. Placeholders: `NonInc(s)` (never goes up), `s + [x]` with every element of `s`
`>= x`.

| Experiment | Verifier |
|---|---|
| probe `assert (s + [x])[i] == s[i];` | ✓ known |
| off R5 `if j == \|s\| { assert (s + [x])[i] in s; }` | ✗ forall postcondition `forall i, j \| 0 <= i < j < \|s + [x]\| ensures (s + [x])[i] >= (s + [x])[j] {` |

## Part 5 · `QS`

Statement: sort the range `a[lo..hi]`, keep it a permutation, leave the outside unchanged;
`decreases hi - lo`.

**R6 · `decreases hi - lo`** changes the **goal list** of a recursive method: each recursive call
must make `hi - lo` smaller, and it stays `>= 0`. Dafny's guess is the parameters in order
(`a, lo, hi`); `a` is the same at every call, so `lo` decides, and it grows on the right part.
Placeholders: `R6_sum(a, lo, hi)` sums a range by splitting at the middle.

| Experiment | Verifier |
|---|---|
| off R6 `decreases hi - lo` | ✗ termination `var y := R6_sum(a, m + 1, hi);` |

**R7 · a ghost snapshot `ghost var s0 := a[0..3];` and a lemma call on it** change the **context**.
`old(…)` means the method's start. A snapshot names the array's contents at any later point, so a
lemma can relate "before the call" (`s0`) to "after the call" (`a[0..3]`). A fact about every
element needs the lemma once per element, inside a `forall` statement. Placeholders: `AllPos(s)`
(every element positive), `R3_reverse` as the call.

| Experiment | Verifier |
|---|---|
| probe `assert multiset(a[0..3]) == multiset(s0);` | ✓ known |
| off R7 `R4_member(s0, a[0..3], x);` | ✗ forall postcondition `forall x \| x in a[0..3] ensures x > 0 {` |

**R8 · `assert a[3..5] == old(a[3..5]);` after a call that changed other cells** changes the
**context**. The callee's frame gives each cell (`a[3] == old(a[3])`), but a function of the slice
(its multiset, a predicate on it) needs the two slices to be equal: the assert compares them
element by element. In QS the same step says the right part is still `R0` after sorting the left.
Placeholders: `Rot3(a, 0)` changes only `a[0..3]`.

| Experiment | Verifier |
|---|---|
| probe `assert a[3] == old(a[3]) && a[4] == old(a[4]);` | ✓ known |
| off R8 `assert a[3..5] == old(a[3..5]);` | ✗ postcondition `ensures multiset(a[3..5]) == multiset(old(a[3..5]))` |

**R9 · `assert s[lo..hi] == s[lo..m] + [s[m]] + s[m + 1..hi];`** changes the **context**: a fact
about the parts becomes a fact about the whole range (and back), because the verifier knows how
membership, indexing and multisets distribute over `+`. In QS the target of the equality is a
concatenation of snapshots: say what each part is (`a[lo..p] == L1`, `a[p] == pivot`), then this
equality, then `a[lo..hi] == L1 + [pivot] + R1`. Placeholders: `s: seq<int>`, `lo <= m < hi`.

| Experiment | Verifier |
|---|---|
| off R9 `assert s[lo..hi] == s[lo..m] + [s[m]] + s[m + 1..hi];` | ✗ postcondition `ensures AllPos(s[lo..hi])` |

**W2 · R6 + R2:** recursion on index ranges. Zero `a[lo..hi)` by zeroing the middle cell and
recursing on both sides. Only the second call's frame says that it does not undo the first call.

| Experiment | Verifier |
|---|---|
| off W2 `ensures forall k :: 0 <= k < lo \|\| hi <= k < a.Length ==> a[k] == old(a[k])` | ✗ postcondition `ensures forall k :: lo <= k < hi ==> a[k] == 0` |
| off W2 `decreases hi - lo` | ✗ termination `W2_zero(a, m + 1, hi);` |

**W3 · R7 + R8 + R4:** two range calls in a row keep "all positive" on the first range. Snapshot
the first range after the first call (R7); after the second call that range equals its snapshot
(R8); then each element of the final range is in the original one (R4, once per element).

| Experiment | Verifier |
|---|---|
| off W3 `assert a[0..3] == s1;` | ✗ precondition `R4_member(old(a[0..3]), a[0..3], x);` |
| off W3 `R4_member(old(a[0..3]), a[0..3], x);` | ✗ forall postcondition `forall x \| x in a[0..3] ensures x > 0 {` |

QS repeats W3's pattern twice (once per recursive call), with PermBound in place of R4 and a bound
`<= pivot` / `> pivot` in place of "positive".

## Part 6 · `QuickSort`

Statement: sort the whole array: `Sorted(a[..])` and `multiset(a[..]) == multiset(old(a[..]))`.

**R10 · `assert a[1..a.Length] == a[1..];` and the same inside `old(…)`** change the **context**. A
callee's `ensures` speak of `a[lo..hi]` with `hi = a.Length`; the goal may say `a[1..]` or `a[..]`.
These are different terms until an assert equates them, once in the current heap and once in the
heap at the method's start. Placeholders: `R3_reverse(a, 1, a.Length)` permutes the suffix.

| Experiment | Verifier |
|---|---|
| off R10 `assert a[1..a.Length] == a[1..];` | ✗ postcondition `ensures multiset(a[1..]) == multiset(old(a[1..]))` |
| off R10 `assert old(a[1..a.Length]) == old(a[1..]);` | ✗ postcondition `ensures multiset(a[1..]) == multiset(old(a[1..]))` |

## Traps

- **After sorting the left part recursively, you still need "every element `<=` pivot".** It
  follows from the multiset equality, but only through a lemma (PermBound, built on R4) applied to
  ghost snapshots taken before the call (R7).
- **A range method's contract must promise the outside is unchanged.** Without the frame
  `ensures`, the caller knows nothing about any cell after the call (R2), and the second recursive
  call could have undone the first (W2).
- **A loop that writes `a` forgets `a`.** Partition's loop needs the multiset and frame invariants
  (R3), and the invariant that the pivot cell `a[hi - 1]` still holds `pivot`; without that one,
  both region postconditions fail.
- **Cell facts are not slice facts.** `a[k] == old(a[k])` for every `k` in a range does not give
  `multiset(a[lo..hi]) == …` until `assert a[lo..hi] == …;` (R8, R9).
- **Many slice equalities in one proof are slow.** The verifier proves a method in one batch with one
  resource limit, and QS's slice equalities exceed it together. `assert {:split_here} E;` starts a
  new batch at that assert; the batches before it are proved separately, and their facts are assumed
  after it. With no split QS runs out of resource; with the splits a missing step gives a clear error
  instead. A split changes only the search, never what is proved.
- **A failed `assert` is still assumed afterwards.** Toggling one step can move the error to an
  assert below it (R1), not to the postcondition.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| swap two cells | `a[i], a[j] := a[j], a[i];` | R1 |
| range multiset after shuffling more than two cells | `assert a[lo..hi] == [ … ];` (the slice as a display) | R1 |
| "the outside of the range is unchanged" | `ensures forall k :: 0 <= k < lo \|\| hi <= k < a.Length ==> a[k] == old(a[k])` | R2 |
| "the range is a permutation" | `ensures multiset(a[lo..hi]) == multiset(old(a[lo..hi]))` | R2 |
| keep both through a loop that writes `a` | the same two lines as `invariant`s | R3 |
| membership across a multiset equality | `assert x in multiset(t);` inside `forall x \| x in t ensures x in s { … }` | R4 |
| a pairwise property of `L + [p] + R` | `forall i, j \| 0 <= i < j < \|u\| ensures … { if … { assert u[i] in L; } … }` | R5 |
| recursion on a range `[lo, hi)` | `decreases hi - lo` | R6 |
| name the array's contents before a call | `ghost var s0 := a[lo..hi];`, then a lemma on `s0` and `a[lo..hi]` | R7 |
| a part the last call did not touch equals its snapshot | `assert a[m..hi] == s0;` | R8 |
| a range as parts | `assert a[lo..hi] == a[lo..p] + [a[p]] + a[p + 1..hi];` | R9 |
| rebuild a range from snapshots | each part equals its snapshot (`a[lo..p] == L1`), then R9's equality, then `assert a[lo..hi] == S;` | R9 |
| a proof that runs out of resource on several asserts | `assert {:split_here} E;` starts a new batch with its own limit | Traps |
| `a[0..a.Length]` versus `a[..]` | `assert a[0..a.Length] == a[..];` and `assert old(a[0..a.Length]) == old(a[..]);` | R10 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
