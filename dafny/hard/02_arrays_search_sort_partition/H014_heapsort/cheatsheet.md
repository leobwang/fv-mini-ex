# H014 · Heapsort: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`/`modifies`, loops with
invariants, `for` loops, arrays, slices `a[lo..hi]`, multisets `multiset(s)`, `old(e)`. Also
recursion along parents with an explicit trigger (M011), `opaque` and `reveal` (H007), ghost
snapshots and `assert x in multiset(t);` (H012), the cross invariant of a sorted part (M030), and
`assert a[..a.Length] == a[..];` (M020). **New here:** a two-term trigger, a reveal that stays
inside an `assert … by`, a lemma about an updated snapshot that carries an opaque fact across a
swap, `for … downto`, a lemma that returns a value, the multiset of a prefix that grows by one,
turning a prefix contract into a whole-array multiset, and an early `return` inside a loop.

**Modeling (topic 02):** integers are unbounded `int` (no overflow); the array is `array<int>`.
`Sorted(s)` is the all-pairs form, `s[p] <= s[q]` for every `p < q`, and the sort's spec is
sorted AND a permutation (`multiset(a[..]) == multiset(old(a[..]))`). The algorithm's two
characteristic steps, `BuildHeap` and `PopMax`, are frozen with their own contracts, so a pasted
quicksort inside `HeapSort` still leaves them to be written. A method on a prefix `a[..e]` states
what it does to the prefix, that the prefix is a permutation (`multiset(a[..e])`), and that every
cell from `e` on is unchanged.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H014` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that `return` (or the end, or the loop exit) the context does not imply that `ensures` | the lemma call that turns what you know into the `ensures` (SiftDone, PopTail), placed before that `return` |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | a step before the loop that states it (R2's local reveal) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | the lemma on the snapshot (R3), or a split of the array (R7, M020) |
| a precondition for this call could not be proved (+ related location: the `requires`) | the caller does not know the callee's `requires` there | an invariant that carries it, an `if` that guards the call, or the `ensures` that ties a lemma's result to the array (R5) |
| function precondition could not be proved (+ related location: `requires 0 <= n <= \|s\|`) | `Heap(s, n)` is applied where `n <= \|s\|` is not known, e.g. in an invariant listed before the range invariant | put the range invariant first |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary element | the membership step `assert u[i] in multiset(u[..n]);` (H012) or the lemma call |
| out-parameter 'w', which is subject to definite-assignment rules, might be uninitialized at this return point | the stub of `SwapRoot` never assigns its result | `w := …;` in the body |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| Verification out of resource | the verifier gave up, here because a fact it needed was missing and it searched blindly | the missing equation (`assert a[e..] == b[e..];`); see also Traps |

---

## Part 1 · `BuildHeap`, with `SiftStep` and `SiftDown` (`SiftDone` is given)

Statement: rearrange `a` so that `Heap(a[..], a.Length)` holds: every cell `j > 0` is at most its
parent `Parent(j) = (j - 1) / 2`. The array must stay a permutation. The milestones split the work:
`SiftDown(a, lo, n)` assumes every edge of `a[..n]` whose parent is after `lo` already holds
(`HeapFrom(a[..], lo + 1, n)`) and makes the edges out of `lo` hold too, moving the value at `lo`
down. `HeapExcept(s, lo, k, n)` is its loop invariant: heap order except below the exception `k`,
and the parent of `k` dominates `k`'s children. Its two facts are `SiftStep` (a milestone) and
`SiftDone` (given, proved: its body shows the pattern for `SiftStep`).
`SiftDown` is W1 on a tree; `BuildHeap` calls it for every cell that has a child, from the back.

### Triggers with two terms

**R1 · `{:trigger t[Up(j)], t[j]}`** (a two-term trigger) changes the **context**: the fact for
the edge `(Up(j), j)` is used only at a `j` for which both `t[Up(j)]` and `t[j]` already occur
in the proof. A one-term trigger `t[j]` would also match `t[Up(j)]`, then `t[Up(Up(j))]`, and so
on: a matching loop. Dafny does not warn about it once a trigger is written, but it costs (see
Traps). The exercise's `Heap`, `HeapFrom` and the first quantifier of `HeapExcept` use the
two-term trigger. `HeapExcept`'s second quantifier has the one-term trigger `s[j]`: its other term
`s[Parent(k)]` does not depend on `j`, so an instance creates no new `j`-term and nothing chains.
Mentioning a cell is then sometimes a step: here the middle cell of a two-edge path. In the
exercise the recursive call `RootMax(s, n, Parent(i))` mentions `s[Parent(i)]` through its `ensures`.
Placeholders: `Up(j) = (j - 1) / 3` (a ternary tree), `MinTree(t, m)` (no cell smaller than its
parent), `j` with a grandparent.

| Experiment | Verifier |
|---|---|
| probe `assert t[Up(j)] <= t[j];` | ✓ known |
| off R1 `var mid := t[Up(j)];` | ✗ postcondition `ensures t[Up(Up(j))] <= t[j]` |

The probe mentions both terms of the edge at `j` itself, so it fires.

### A reveal that stays local

**R2 · `assert P by { reveal F(); }`** changes the **context**: `P` is known after the statement,
and `F`'s body only inside the block. A plain `reveal F();` makes the body known on every path
after it, loops included. In `SiftDown` that is the cost opacity avoids (Traps). The first line of
`SiftDown` uses it to turn the `requires` into the loop invariant at `k = lo`. Placeholders:
`FirstMin(t)` (opaque: `t[0]` is the smallest), `t` with three or more elements.

| Experiment | Verifier |
|---|---|
| off R2 `assert t[0] <= t[1] by { reveal FirstMin(); }` | ✗ postcondition `ensures t[0] <= t[1]` |
| probe `assert t[0] <= t[2];` | ✗ unknown |

The probe needs `FirstMin`'s body at another index: after the block it is no longer known.

### Carrying an opaque fact across a swap

**R3 · `ghost var t := b[..];` before a swap, and a lemma about `t[i := t[j]][j := t[i]]` after
it,** change the **context**. The verifier sees by itself that `b[..]` is now the updated
snapshot (the probe), so the lemma's conclusion about the updated sequence is a conclusion about
`b[..]`. The opaque predicate is never opened in the method, only in the lemma (`SwapKeeps`, whose
body is `reveal FirstMin();`). `SiftStep(s, lo, k, c, n)` is this lemma in the exercise.
Placeholders: `b: array<int>`, cells `i, j > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert b[..] == t[i := t[j]][j := t[i]];` | ✓ known |
| off R3 `SwapKeeps(t, i, j);` | ✗ postcondition `ensures FirstMin(b[..])` |

### Worked combination: one sift-down on a line

**W1 · R2 + R3 + an early `return`:** `b[1..]` is descending; sink `b[0]` to its place by swapping
it with its right neighbour while it is smaller. The invariant `DescExcept(b[..], k, n)` (opaque)
says the prefix is descending except that `b[k]` may be too small. The method starts with R2's
local reveal and swaps with R3's snapshot and `SinkStep`. It leaves the loop two ways. At the
`return` inside the loop every `ensures` is a goal and the invariant is not checked, so `SinkDone`
(invariant + "`k` is not smaller than its neighbour" gives the `ensures`) comes right before the
`return`. It comes again after the loop, where `k` is the last cell.

| Experiment | Verifier |
|---|---|
| off W1 `assert DescExcept(b[..], 0, b.Length) by { reveal DescExcept(); }` | ✗ invariant on entry `invariant DescExcept(b[..], k, b.Length)` |
| off W1 `invariant DescExcept(b[..], k, b.Length)` | ✗ precondition `SinkDone(b[..], k, b.Length);` · ✗ precondition `SinkStep(t, k, b.Length);` · ✗ precondition `SinkDone(b[..], b.Length - 1, b.Length);` |
| off W1 `SinkDone(b[..], k, b.Length);` | ✗ postcondition `return;` |
| off W1 `SinkStep(t, k, b.Length);` | ✗ invariant maintained `invariant DescExcept(b[..], k, b.Length)` |
| off W1 `SinkDone(b[..], b.Length - 1, b.Length);` | ✗ postcondition `while k + 1 < b.Length` |

`SiftDown` is W1 on a tree: the neighbour `k + 1` becomes the larger child `c` of `k`, the guard
`k + 1 < n` becomes `2 * k + 1 < n` ("`k` has a child"), `SinkStep`/`SinkDone` become
`SiftStep`/`SiftDone`. The step arithmetic: `c` is `2k + 1` or `2k + 2`, so `k < c < n`, and Dafny's
guessed measure `n - (2 * k + 1)` drops by at least `2(k + 1)` when `k := c`.

### Building from the back

**R4 · `for i := hi downto lo`** changes the **goal list**. `i` runs from `hi - 1` down to `lo`
and is already decreased in the body, so there `lo <= i < hi`. The invariant `J(i)` is proved at
`i = hi` on entry. At the start of the body `J(i + 1)` is known (the pass before left it there),
the body must end with `J(i)`, and after the loop `J(lo)` holds. `BuildHeap` counts down from
`a.Length / 2` with `J(i) = HeapFrom(a[..], i, a.Length)`. That holds on entry with nothing to
prove, because a cell `i` has a child exactly when `2i + 1 < a.Length`, that is
`i < a.Length / 2`. Placeholders: `b: array<int>`, the rule `b[k] == 2 * k`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall k :: i <= k < b.Length ==> b[k] == 2 * k` | ✗ postcondition `ensures forall k :: 0 <= k < b.Length ==> b[k] == 2 * k` |
| probe `assert 0 <= i < b.Length;` | ✓ known |
| probe `assert forall k :: i + 1 <= k < b.Length ==> b[k] == 2 * k;` | ✓ known |

Around the call `SiftDown(a, i, a.Length)` the multiset invariant also needs
`assert a[..a.Length] == a[..];` before and after the call (M020): `SiftDown` speaks of `a[..n]`,
the invariant of `a[..]`.

## Part 2 · `PopMax`, with `RootMax`, `SwapRoot` and `PopTail`

Statement: `a[..e]` is a heap (`1 <= e`). Move the root `a[0]`, the largest of `a[..e]`, to
position `e - 1`, and leave `a[..e - 1]` a heap. The new `a[e - 1]` is the old root, it is `>=`
every cell of `a[..e]`, `a[..e]` is a permutation of what it was, and the cells from `e` on are
unchanged. The milestones: `RootMax` (the root is the largest, by recursion along the parents as
in M011), `SwapRoot` (what the swap of `0` and `e - 1` does, on a snapshot), and `PopTail` (from
the prefix `e - 1` that `SiftDown` permuted to the prefix `e`).

### A lemma that returns a value

**R5 · `lemma L(..) returns (u: T)`, called as `ghost var u := L(..);`,** changes the
**context**: `L`'s `ensures` about `u` become known, with `u` naming the value `L` built. Of `u`
the caller knows nothing else, not even its length. The `ensures u == …` is what ties `u` to the
array (the probe shows the verifier then equates them by itself). In the exercise,
`SwapRoot(s, e)` returns `w` with `ensures w == s[0 := s[e - 1]][e - 1 := s[0]]`. `HeapFrom(w, 1, e - 1)`
then becomes `SiftDown`'s `requires`, and `w` is the "before" side for `PopTail`.
Placeholders: `SwapFirst(t, j)` swaps a smallest cell `j` to the front; `b: array<int>`.

| Experiment | Verifier |
|---|---|
| off R5 `ensures u == t[0 := t[j]][j := t[0]]` | ✗ postcondition `ensures FirstMin(b[..])` |
| probe `assert b[..] == u;` | ✓ known |

The step is a line of `SwapFirst`'s contract, so the error appears in its caller `R5_returns`.

### The multiset of a prefix that grows by one

**R6 · `assert u[..n + 1] == u[..n] + [u[n]];`** changes the **context**. The multiset of a
concatenation is the sum of the multisets, but only for a `+` that is written down. The assert
writes the longer prefix as the shorter one plus its last cell. `PopTail` does it for both `u`
(the array after `SiftDown`) and `w` (after the swap). Then `SiftDown`'s fact about `a[..e - 1]` and
the unchanged cell `e - 1` give the fact about `a[..e]`. Placeholders: `u: seq<int>`, `n < |u|`.

| Experiment | Verifier |
|---|---|
| off R6 `assert u[..n + 1] == u[..n] + [u[n]];` | ✗ postcondition `ensures multiset(u[..n + 1]) == multiset(u[..n]) + multiset{u[n]}` |

The bound half of `PopTail` is H012's membership argument. `u[i]` with `i < n` is in
`multiset(u[..n])` once the assert says so, hence in `w[..n]`, where every cell is `<= w[n]`.

## Part 3 · `HeapSort`

Statement: sort `a` (all pairs ordered) and keep it a permutation. One `BuildHeap`, then
`PopMax(a, e)` for `e = a.Length` down to `2`: the heap shrinks from the right and the sorted part
`a[e..]` grows to the left.

### From a prefix contract to the whole array

**R7 · three asserts after a call with a prefix contract** change the **context**. Assert that the
array is split at `e` (`b[..] == b[..e] + b[e..]`), that the snapshot `t` from before the call is
split the same way, and that the two tails are equal. Together they turn "the prefix is a
permutation and the rest is unchanged" into "the whole array is a permutation". Placeholders:
`Front2(b, e)` swaps the first two cells and promises only `multiset(b[..e])` and a frame.

| Experiment | Verifier |
|---|---|
| off R7 `assert b[..] == b[..e] + b[e..];` | ✗ postcondition `ensures multiset(b[..]) == multiset(old(b[..]))` |
| off R7 `assert t == t[..e] + t[e..];` | ✗ postcondition `ensures multiset(b[..]) == multiset(old(b[..]))` |
| off R7 `assert b[e..] == t[e..];` | ✗ postcondition `ensures multiset(b[..]) == multiset(old(b[..]))` |

In `HeapSort` the same three asserts follow `PopMax(a, e)`. Without the third one the method runs
out of resource instead of failing on the invariant.

### Worked combination: an extraction loop

**W2 · R7 + the cross invariant (M030):** build a descending array from the back. `e` counts
down; each pass, `MinToEnd(b, e)` moves a smallest cell of `b[..e]`, the old `b[m]`, to
`e - 1`. The invariants are: `e` in range, the done part `b[e..]` is descending, everything before
`e` is `>=` everything from `e` on, and the multiset. The new cell `e - 1` fits the done part
because it is the old `b[m]`, and the old cross invariant at `p = m` puts it above every later
cell. It fits the rest because it is the smallest of the prefix.

| Experiment | Verifier |
|---|---|
| off W2 `invariant Desc(b[e..])` | ✗ postcondition `ensures Desc(b[..])` |
| off W2 `invariant forall p, q :: 0 <= p < e <= q < b.Length ==> b[p] >= b[q]` | ✗ postcondition `ensures Desc(b[..])` · ✗ invariant maintained `invariant Desc(b[e..])` |
| probe `assert multiset(b[..]) == multiset(t);` | ✗ unknown |

The probe sits right after the call, before R7's asserts: the whole-array multiset is not known
yet. `HeapSort` is W2 with a max-heap in front of the done part: `MinToEnd` becomes `PopMax`,
`Desc` becomes `Sorted`, and one more invariant, `Heap(a[..], e)`, which `PopMax`'s `ensures`
hand back at `e - 1`. `PopMax`'s `a[e - 1] == old(a[0])` plays the role of `b[e - 1] == old(b[m])`.

## Traps

- **One-term triggers make the proof fragile.** With `{:trigger s[j]}` in `Heap` instead of the
  two-term trigger, the reference solution still verifies with Dafny's default random seed. Over 20
  random seeds (`dafny measure-complexity --mutations 20`), `HeapSort`'s median cost rises from
  0.26M to 4.0M resource units, and 2 seeds run past 50M. With the one-term trigger also in
  `HeapFrom` and in `HeapExcept`'s first quantifier, `PopMax` (1 seed, 15.4M) and `SiftDown`
  (2 seeds, up to 13.4M) also pass the learner limit of 10M. The two terms are in the
  frozen spec for that reason. Write them in your own heap quantifiers too.
- **Keep `HeapExcept` opaque.** With its body visible (no `opaque`, no reveals), the reference
  solution still verifies with Dafny's default random seed: `SiftDown` costs about 5.4M resource
  units there, against 1.2M opaque, so `./check` can pass. Over 20 random seeds its median cost
  is 15.0M, above the learner limit of 10M, and 3 seeds run past 50M. Opaque, the median is about
  0.9M and every seed passes.
- **Reveal locally.** A plain `reveal HeapExcept();` as `SiftDown`'s first line, instead of R2's
  `assert … by { reveal HeapExcept(); }`, leaks the body into the loop. It still verifies with the
  default seed, but over 10 seeds `SiftDown`'s median cost triples (3.2M against 1.0M), and 1 seed
  needs 10.7M, past the learner limit.
- **`e == 1` is a special case.** `SwapRoot` requires `1 < e`. Without the `if e > 1`: "a
  precondition for this call could not be proved" at `SwapRoot`. For `e == 1` the swap of `a[0]`
  with itself already meets every `ensures`.
- **A lemma's result is what its `ensures` say.** Without `SwapRoot`'s `ensures w == …`, `w` has
  no known length: six errors follow, among them "index out of range" and "function precondition
  could not be proved" in `SwapRoot`'s other `ensures`, and failed preconditions at `PopTail`.
- **Order of `HeapSort`'s invariants.** `Heap(a[..], e)` requires `e <= |a[..]|`, so
  `0 <= e <= a.Length` must come first: listed after it, "function precondition could not be
  proved" on `Heap(a[..], e)`. Missing altogether: also "lower bound out of range" on
  `Sorted(a[e..])`.
- **Out of resource can mean a missing equation.** In `HeapSort`, dropping `assert a[e..] == b[e..];`
  gives "Verification out of resource (HeapSort)", not an error on the multiset invariant. Look for
  the missing fact before splitting the proof.
- **Pasting another sort into `HeapSort` is legal but leaves the work.** `HeapSort`'s spec alone
  cannot tell a heapsort from a quicksort. `BuildHeap` and `PopMax` have their own frozen contracts
  and must be implemented either way.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a heap edge fact at `j` | mention both `s[Parent(j)]` and `s[j]` (two-term trigger) | R1 |
| the opaque predicate at the loop's start | `assert P(a[..], …) by { reveal P(); }` | R2 |
| keep an opaque fact across a swap | `ghost var s := a[..];` swap, then `Step(s, …)` about `s[k := s[c]][c := s[k]]` | R3 |
| sift-down loop | `while 2 * k + 1 < n` with `HeapExcept(a[..], lo, k, n)`, the multiset of `a[..n]`, the frame | W1 |
| leave a loop early | the lemma that gives the `ensures`, then `return;` (again after the loop) | W1 |
| larger child | `c := 2 * k + 1; if c + 1 < n && a[c + 1] > a[c] { c := c + 1; }` | W1 |
| build from the back | `for i := a.Length / 2 downto 0` with `HeapFrom(a[..], i, a.Length)` | R4 |
| a call speaks of `a[..n]`, you of `a[..]` | `assert a[..a.Length] == a[..];` before and after | M020 |
| root is the largest | `RootMax(s, n, Parent(i))` for `i > 0`, in a `forall` statement | M011 |
| name a constructed sequence | `lemma L(..) returns (w: seq<int>) ensures w == …`; `ghost var w := L(..);` | R5 |
| multiset of `u[..n + 1]` | `assert u[..n + 1] == u[..n] + [u[n]];` | R6 |
| a bound survives a permutation | `forall i … { assert u[i] in multiset(u[..n]); }` | H012 |
| prefix permutation → whole array | split `a[..]` and the snapshot at `e`, equate the tails | R7 |
| extraction loop | range first, heap, sorted back, cross `p < e <= q`, multiset | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
