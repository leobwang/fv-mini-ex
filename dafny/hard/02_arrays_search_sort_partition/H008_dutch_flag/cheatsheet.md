# H008 · Dutch national flag: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, arrays,
`modifies`, `old`, sequences and slices `s[..k]`. **New here:** enumeration datatypes and case
splits on them, parallel assignment (swaps), the multiset (permutation) invariant, and a loop
invariant made of zones with ordered boundaries.

A **multiset** is a collection where order does not matter but multiplicity does:
`multiset([1, 2, 1]) == multiset([2, 1, 1])`, and both differ from `multiset([1, 2])`. "The result
is a permutation of the input" is written `multiset(a[..]) == multiset(old(a[..]))`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H008` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that carries the missing fact through the loop |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | fix the body (which boundary moves), or strengthen another invariant |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values of the boundaries |
| index out of range | `a[i]` with `i` not known to be in `0 .. a.Length - 1` | the ordering invariant on the boundaries (R4) |
| decreases expression might not decrease | some pass does not shrink the measure (here: the unknown zone) | move a boundary in every case |
| cannot prove termination; try supplying a decreases clause for the loop | no `decreases` line, and the measure Dafny guessed from the guard does not shrink in some pass | move a boundary in every case (adding a `decreases` line only changes the message) |
| when left-hand sides … refer to the same location, they must be assigned the same value | a parallel assignment may write one cell twice with different values | write a swap: both sides then get the same value |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `DutchFlag`

Statement: rearrange an array of colors in one pass so that all `Red`s come first, then all
`White`s, then all `Blue`s; return the boundaries `r` (end of the Reds) and `w` (end of the
Whites); the result must be a permutation of the input.

### The colors

**R1 · a datatype and a case split on it** changes the **context** of each branch.
`datatype Light = Green | Yellow | Off` is an enumeration: every `Light` is exactly one of the three.
In `match e case K => …` the branch for `K` knows `e == K`, which can also be written with the
discriminator `e.K?`. The same holds for `if e == Green { … } else if e == Yellow { … } else { … }`:
the enumeration is exhaustive, so the last branch knows `e == Off`. Placeholders:
`v: array<Light>`, an index `i` in range, `modifies v`.

| Experiment | Verifier |
|---|---|
| probe `assert v[i] != Green && v[i] != Yellow ==> v[i] == Off;` | ✓ known |
| probe `assert v[i].Green?;` | ✓ known |
| off R1 `v[i] := Off;` | ✗ postcondition `ensures v[i] != Yellow` |
| probe `assert v[i] == Off;` | ✓ known |

### Moving elements

**R2 · a parallel assignment `x, y, z := e1, e2, e3`** changes the **context** all at once: every
right-hand side is evaluated *before* anything is written. So a swap `v[i], v[j] := v[j], v[i]`, or
the rotation below, needs no temporary variable. Cells that are not written keep their values.
Placeholders: `v: array<int>` with at least 3 cells, `modifies v`.

| Experiment | Verifier |
|---|---|
| off R2 `v[0], v[1], v[2] := v[1], v[2], v[0];` | ✗ postcondition `ensures v[0] == old(v[1]) && v[1] == old(v[2]) && v[2] == old(v[0])` |
| probe `assert v[2] == old(v[0]);` | ✓ known |
| probe `assert v.Length == 3 \|\| v[3] == old(v[3]);` | ✓ known |

The two probes after the step: the rotated cells have their new values, and cell 3 (if there is
one) is untouched.

### The permutation invariant

**R3 · `invariant multiset(v[..]) == multiset(old(v[..]))`** changes the **goal list**: the loop must
keep the array a permutation of its contents when the method started. The verifier sees by itself
that one swap leaves the multiset of the array unchanged, so a loop that only swaps keeps this
invariant with no extra step. Without the invariant it forgets the fact at the loop. A plain write
`v[i - 1] := v[i]` duplicates one value and loses another, so it is not a permutation step.
Placeholders: `v: array<int>`, nonempty; the loop moves `v[0]` to the end by adjacent swaps.

| Experiment | Verifier |
|---|---|
| off R3 `invariant multiset(v[..]) == multiset(old(v[..]))` | ✗ postcondition `ensures multiset(v[..]) == multiset(old(v[..]))` |
| probe `assert multiset(v[..]) == multiset(old(v[..]));` | ✓ known |
| probe `v[i - 1] := v[i];` | ✗ invariant maintained `invariant multiset(v[..]) == multiset(old(v[..]))` |

### Zones

**R4 · zones with ordered boundaries.** Boundaries `lo <= hi` split the array into a finished left
zone `[0, lo)`, an unknown middle `[lo, hi)` and a finished right zone `[hi, v.Length)`. The
invariants change the **goal list**: one *ordering* invariant `0 <= lo <= hi <= v.Length`, and one
`forall` per finished zone. Without the ordering invariant, every `v[k]` in the zone invariants (and
`v[lo]`, `v[hi]` in the body) may be out of range. The unknown zone needs no invariant. After the
loop, the ordering invariant and the negated guard give `lo == hi`: the unknown zone is empty, and
the zone invariants cover the whole array. The exercise has the same picture with three finished
zones. Placeholders: `v: array<int>`; positive entries become `1` on the left, the others `2` on the
right.

| Experiment | Verifier |
|---|---|
| off R4 `invariant 0 <= lo <= hi <= v.Length` | ✗ index `invariant forall k :: 0 <= k < lo ==> v[k] == 1` · ✗ index `invariant forall k :: hi <= k < v.Length ==> v[k] == 2` · ✗ index `if v[lo] > 0 {` · ✗ index `v[hi] := 2;` |
| off R4 `invariant forall k :: 0 <= k < lo ==> v[k] == 1` | ✗ postcondition `ensures forall k :: 0 <= k < v.Length ==> v[k] == 1 \|\| v[k] == 2` |
| off R4 `invariant forall k :: hi <= k < v.Length ==> v[k] == 2` | ✗ postcondition `ensures forall k :: 0 <= k < v.Length ==> v[k] == 1 \|\| v[k] == 2` |
| probe `assert lo == hi;` | ✓ known |

### Worked combination

**W1 · R4 + R2 + R3:** reverse an array in place. Two boundaries `i`, `j` close in from both ends,
with `i + j == v.Length`. The finished zones `[0, i)` and `[j, v.Length)` hold their reversed
values; the middle `[i, j)` is untouched, and saying so is an invariant too. Each pass swaps the two
ends of the middle with one parallel assignment (R2), so the multiset invariant (R3) is kept by
itself. The loop stops when at most one element is left in the middle; it is its own mirror image.

| Experiment | Verifier |
|---|---|
| off W1 `invariant 0 <= i <= j <= v.Length && i + j == v.Length` | ✗ index `invariant forall k :: 0 <= k < i ==>` · ✗ index `invariant forall k :: j <= k < v.Length ==>` · ✗ index `invariant forall k :: i <= k < j ==>` |
| off W1 `invariant forall k :: 0 <= k < i ==> v[k] == old(v[v.Length - 1 - k])` | ✗ postcondition `ensures forall k :: 0 <= k < v.Length ==> v[k] == old(v[v.Length - 1 - k])` |
| off W1 `invariant forall k :: j <= k < v.Length ==> v[k] == old(v[v.Length - 1 - k])` | ✗ postcondition `ensures forall k :: 0 <= k < v.Length ==> v[k] == old(v[v.Length - 1 - k])` |
| off W1 `invariant forall k :: i <= k < j ==> v[k] == old(v[k])` | ✗ postcondition `ensures forall k :: 0 <= k < v.Length ==> v[k] == old(v[v.Length - 1 - k])` · ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> v[k] == old(v[v.Length - 1 - k])` · ✗ invariant maintained `invariant forall k :: j <= k < v.Length ==> v[k] == old(v[v.Length - 1 - k])` |
| off W1 `invariant multiset(v[..]) == multiset(old(v[..]))` | ✗ postcondition `ensures multiset(v[..]) == multiset(old(v[..]))` |
| probe `assert j - i <= 1;` | ✓ known |

The fourth row is the lesson of W1: the unknown middle is not described by a finished-zone
invariant, but the swap reads its two ends, so the verifier must know they still hold their old
values. In the exercise the unknown zone's *contents* never matter (any color is fine there), so
it needs no invariant at all.

## Traps

- **Blue: do not advance `w`.** After swapping `a[w]` with the last unknown element, the element now
  at `w` has not been looked at. Advancing `w` anyway (`w := w + 1;` after the swap) gives "this
  invariant could not be proved to be maintained by the loop" on the boundary invariant and on the
  White invariant.
- **Red: advance `w` as well as `r`.** Advancing only `r` leaves the unknown zone the same size.
  With `decreases b - w` written, Dafny reports "decreases expression might not decrease" at the
  `while`; without that line it reports "cannot prove termination; try supplying a decreases clause
  for the loop" there. Same bug, either message.
- **A swap at the same index is fine.** `a[r], a[w] := a[w], a[r]` with `r == w` writes the same
  value twice, which Dafny allows. A parallel assignment that writes two *different* values to cells
  that may coincide (`v[i], v[j] := 1, 2`) fails with "when left-hand sides v[j] and v[i] refer to the
  same location, they must be assigned the same value".
- **`decreases b - w` is optional.** Dafny guesses this measure from the guard `w < b`; the solution
  also verifies without the line. Write it anyway if it helps you see why the loop ends.
- **The milestones are optional.** `invariant Zones(a[..], r, w, b)` can replace the four boundary
  and zone invariants, and calls `Swap(a, r, w)` can replace the parallel assignments (once `Swap`
  is proved); both versions verify. `ghost` means `Zones` exists only for the proof: it may be used
  in invariants and asserts but not in compiled code. Since `a[..]` is the array's contents as a
  sequence (`a[..][i] == a[i]`, `|a[..]| == a.Length`), a predicate over `a[..]` says the same as
  the four array invariants.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an enumeration | `datatype Light = Green \| Yellow \| Off` | R1 |
| branch on the value | `match e case Green => … case Yellow => … case Off => …` | R1 |
| test one constructor | `e == Green` or `e.Green?` | R1 |
| the last branch knows the last constructor | `if e == Green { … } else if e == Yellow { … } else { /* e == Off */ }` | R1 |
| swap two cells | `v[i], v[j] := v[j], v[i];` | R2 |
| "still a permutation of the input" | `invariant multiset(v[..]) == multiset(old(v[..]))` | R3 |
| keep zone indices in range | `invariant 0 <= lo <= hi <= v.Length` | R4 |
| a finished zone | `invariant forall k :: lo <= k < hi ==> v[k] == X` | R4 |
| loop until the unknown zone is empty | `while lo < hi` (Dafny guesses `decreases hi - lo`) | R4 |
| bundle the zone invariants | a `ghost predicate Zones(s, …)` over `a[..]`, then `invariant Zones(a[..], …)` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
