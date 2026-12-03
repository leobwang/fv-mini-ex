# H039 · Maximum subarray: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` and `while` loops with invariants,
arrays, sequences, recursive functions with `decreases`. **New here:** optimality invariants (a bound
over everything seen), witness invariants, multiple assignment, invariants over every range ending at
`i` and over every pair, and Kadane's two-layer invariant built from them.

Words used below. A **slice** `a[lo..hi)` is the elements at indices `lo, …, hi - 1`; it is empty when
`lo == hi`, with sum 0. `Sum(s, lo, hi)` is the sum of `s[lo..hi)`; it peels off the LAST element,
`Sum(s, lo, hi) = Sum(s, lo, hi - 1) + s[hi - 1]`. A **witness** is the index (or indices) where a
claimed best value is attained. **Kadane's algorithm** finds the best slice in one pass by keeping the
best slice ending at the current index next to the best slice seen so far.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H039` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that carries the missing fact out of the loop (R1, R2) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a stronger invariant elsewhere (the layer-1 bound for the pairs invariant), or an update the body forgot (the witness index) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values: the empty slice, `0, 0, 0` |
| assertion might not hold | the asserted fact is not known there | the invariant or step that would supply it |
| index out of range | `a[i]` with `i` not known to be in `0 .. a.Length - 1` | a bound such as `0 <= w < a.Length` in the invariant |
| function precondition could not be proved | a call such as `Sum(a[..], w, i)` whose `requires` (`0 <= w <= i <= \|s\|`) is not known at that point | state the range first, in the same conjunction: `0 <= w <= i && … Sum(a[..], w, i) …` |
| out-parameter 'lo', which is subject to definite-assignment rules, might be uninitialized at this return point | the method returns without assigning that out-parameter (the stub's first errors, one per index) | assign every out-parameter before the loop: the start values |

---

## Part 1 · `MaxSubarray`

Statement: return `best` and indices `lo <= hi` with `best == Sum(a[..], lo, hi)`, such that no slice
of `a` has a larger sum. The empty slice is allowed, so `best >= 0`.

### Bounds and witnesses

**R1 · an optimality invariant `forall k :: 0 <= k < i ==> f(k) <= m`** changes the **goal list**:
the loop must keep "`m` bounds everything seen so far". At `i = 0` it is vacuous; one pass adds the
single new element `k = i`. After the loop, at `i = n`, it is the "nothing is larger" postcondition.
In the exercise both layers have a bound of this kind (over starts in R4, over pairs in R5).
Placeholders: `a: array<int>` nonempty, the running maximum `m`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant forall k :: 0 <= k < i ==> a[k] <= m` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] <= m` |
| probe `assert forall k :: 0 <= k < i + 1 ==> a[k] <= m;` | ✓ known |

The probe sits at the end of the body: after one pass the bound holds for `i + 1`, which is what
"maintained" means.

**R2 · a witness invariant `0 <= w < n && m == f(w)`** changes the **goal list**: the loop must keep
"the value `m` is attained at a valid index `w`". A bound alone (R1) is satisfied by a huge `m`; the
witness pins `m` down. Every time `m` changes, `w` must change with it. The exercise has two
witnesses: `curLo` for `cur` and `lo, hi` for `best`. Placeholders: `a: array<int>` nonempty, the
value `m` and its index `w`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant 0 <= w < a.Length && m == a[w]` | ✗ postcondition `w < a.Length` · ✗ postcondition `m == a[w]` |
| probe `assert w <= i;` | ✗ unknown |

The probe fails because the invariant says only `w < a.Length`: whatever an invariant does not state,
the verifier forgets at the top of every pass.

**R3 · a multiple assignment `x, y := e1, e2;`** changes the **context**: all right-hand sides are
evaluated first, with the OLD values, then assigned together. Use it to update a value and its
witness indices in one line (`best, lo, hi := …`). Two single assignments in a row are not the same
thing when a right-hand side mentions a variable assigned earlier. Placeholders: `x0 y0: int`.

| Experiment | Verifier |
|---|---|
| off R3 `x, y := y, x;` | ✗ postcondition `ensures x == y0 && y == x0` |
| probe `x := y; y := x;` | ✗ postcondition `ensures x == y0 && y == x0` |

The probe adds the sequential version after the swap: `y := x` then reads the NEW `x`.

### Every slice ending at `i`

**R4 · `invariant forall p :: 0 <= p <= i ==> F(s, p, i) <= c`** changes the **goal list**: `c`
bounds every range that ENDS at `i`. To keep it, the verifier needs `F(s, p, i + 1)` for every start
`p <= i + 1`. For a function that peels off the last element of the range (`Cnt` in the guide, `Sum`
in the exercise) it unfolds `F(s, p, i + 1)` to `F(s, p, i)` and `s[i]` by itself, for all `p` at once,
and `F(s, i + 1, i + 1)` (the empty range) to its base case. No lemma call is needed. Placeholders:
`s: seq<int>`, `Cnt(t, lo, hi)` = the number of positive elements of `t[lo..hi)`, the counter `c`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall p :: 0 <= p <= i ==> Cnt(s, p, i) <= c` | ✗ postcondition `ensures forall p :: 0 <= p <= \|s\| ==> Cnt(s, p, \|s\|) <= c` |
| probe `assert forall p :: 0 <= p <= i ==> Cnt(s, p, i + 1) == Cnt(s, p, i) + (if s[i] > 0 then 1 else 0);` | ✓ known |
| probe `assert Cnt(s, i + 1, i + 1) == 0;` | ✓ known |
| probe `assert c == Cnt(s, 0, i);` | ✗ unknown |

The first two probes are the two cases of "a range ending at `i + 1`": a range ending at `i` extended
by `s[i]`, or the empty range. The third shows that `c` is only known to be a bound: the invariant
says nothing more.

### Every pair so far

**R5 · an invariant over pairs `forall p, q :: 0 <= p <= q < i ==> G(p, q)`** changes the **goal
list**. One pass adds the pairs whose second index is the new one (`q = i`); the old pairs stay covered
by the invariant. So the body must establish `G(p, i)` for every `p <= i`, usually from an old pair
plus a fact the body just checked. In the exercise, the new pairs are the slices ending at `i + 1`,
covered by the layer-1 bound (R4). Placeholders: `a: array<int>`, the flag `ok` ("sorted so far").

| Experiment | Verifier |
|---|---|
| off R5 `invariant ok ==> forall p, q :: 0 <= p <= q < i ==> a[p] <= a[q]` | ✗ postcondition `ensures ok ==> forall p, q :: 0 <= p <= q < a.Length ==> a[p] <= a[q]` |
| probe `assert ok ==> forall p :: 0 <= p <= i ==> a[p] <= a[i];` | ✓ known |

The probe is exactly the set of new pairs `(p, i)`: once it is known, the invariant holds for `i + 1`.

### Worked combinations

**W1 · R2 + R4:** the longest run of positives ENDING at the current index, by its start `st`. Witness:
`s[st..i)` is all positive (`AllPos`). Bound: every all-positive range ending at `i` starts at `st` or
later. Body: a non-positive `s[i]` ends every run, so the run restarts empty at `i + 1`. This is the
shape of the exercise's layer 1.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall p :: 0 <= p <= i && AllPos(s, p, i) ==> st <= p` | ✗ postcondition `ensures forall p :: 0 <= p <= \|s\| && AllPos(s, p, \|s\|) ==> st <= p` |
| off W1 `st := i + 1;` | ✗ invariant maintained `invariant 0 <= st <= i && AllPos(s, st, i)` |

Without the restart, the witness `s[st..i + 1)` would contain the non-positive `s[i]`.

**W2 · R1 + R2 + R5 + R3:** the best profit `a[q] - a[p]` over pairs `p <= q` (buy, then sell), in one
pass with two layers. Layer 1, the best buy for a sale at the current index: `a[mi]` is the lowest
price so far (witness `mi`, R2; bound over every `p < i`, R1). Layer 2, the best pair so far: witness
`(bp, bq)` (R2) and a bound over every pair (R5). The body updates layer 1 first, then compares the
new pair `(mi, i)` with the best and copies the value and both indices in one multiple assignment
(R3).

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall p :: 0 <= p < i ==> a[mi] <= a[p]` | ✗ invariant maintained `invariant forall p, q :: 0 <= p <= q < i ==> a[q] - a[p] <= best` |
| off W2 `invariant forall p, q :: 0 <= p <= q < i ==> a[q] - a[p] <= best` | ✗ postcondition `ensures forall p, q :: 0 <= p <= q < a.Length ==> a[q] - a[p] <= best` |
| off W2 `best, bp, bq := a[i] - a[mi], mi, i;` | ✗ invariant maintained `invariant forall p, q :: 0 <= p <= q < i ==> a[q] - a[p] <= best` |

The first row is the key one: without the layer-1 bound, the layer-2 invariant is true but cannot be
shown to be kept, because nothing bounds the new pairs `(p, i)`. The exercise behaves the same way.

## Traps

- **The layer-1 bound is easy to leave out.** With only the two witnesses and the pairs bound, the
  pairs invariant is "not maintained", even though every invariant you wrote is true: nothing bounds
  the new pairs that end at the new index. A one-index bound over every range ending at `i`, of R4's
  shape `forall p :: … ==> F(…, p, i) <= x`, covers them (W2's first row).
- **A reset moves the witness too.** Resetting a value alone (`x := 0;`) leaves its witness index `w`
  behind, and the witness invariant `x == F(…, w, i)` is "not maintained". Reset the value and its
  witness together, in one multiple assignment (R3), as W1 restarts its run at `i + 1`.
- **Range ends are exclusive.** A range that includes index `i` ends at `i + 1`. Copying a range that
  ends at the current index into another witness with end `i` instead of `i + 1` makes that witness
  invariant "not maintained".
- **A function with a `requires` needs its range in the invariant.** `Sum` requires
  `0 <= lo <= hi <= |s|`, so an invariant that mentions `Sum(a[..], w, i)` must state `0 <= w <= i`
  before it, in the same conjunction. Without it: "function precondition could not be proved". The
  range is not optional here: the empty range at `i` (`w == i`) is allowed, so write `<=`, not `<`.
- **Unfold at the end, not the front.** `Sum` peels off the last element, so the verifier unfolds
  `Sum(s, p, i + 1)` by itself (R4). The front version, `Sum(s, p, q) == s[p] + Sum(s, p + 1, q)`, is
  not automatic: as a lemma with an empty body it fails, and needs an induction. Kadane extends slices
  at the end, so it never needs it.
- **The milestone `ExtendAll` needs no proof:** its `ensures` is R4's unfolding, which the verifier
  does by itself, so the empty body verifies.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, usually a missing invariant.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "m bounds everything seen so far" | `invariant forall k :: 0 <= k < i ==> f(k) <= m` | R1 |
| "m is attained at a valid index" | `invariant 0 <= w < n && m == f(w)`; change `w` whenever `m` changes | R2 |
| update a value and its witness together | `m, w := e, k;` (every right-hand side reads the old values) | R3 |
| restart a layer at the empty range | reset the value and its start index in one line: `x, w := x0, i + 1;` | R3 |
| "c bounds every range ending at i" | `invariant forall p :: 0 <= p <= i ==> F(s, p, i) <= c` | R4 |
| unfold a last-element range function at `i + 1` | nothing: the verifier does it, for every `p` | R4 |
| "m bounds every pair so far" | `invariant forall p, q :: 0 <= p <= q < i ==> G(p, q) <= m` | R5 |
| keep a pairs invariant | a one-index bound that covers the new pairs `(p, i)` | R5, W2 |
| two layers (best ending here, best so far) | a witness and a bound for each, layer 1 updated first | W1, W2 |
| a call to a function with a `requires` inside an invariant | its range first: `0 <= w <= i && … F(s, w, i) …` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
