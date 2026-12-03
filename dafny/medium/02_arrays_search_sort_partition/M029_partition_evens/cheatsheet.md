# M029 · Partition evens first: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, arrays,
`modifies`, `old`, sequences and slices `s[..k]`. **New here:** swapping two array cells with a
parallel assignment, the multiset ("still a permutation") invariant, a zone whose two ends both
move, and `%` on negative numbers.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M029` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that carries the missing fact through the loop |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | fix the body (a missing or sequential swap), or a stronger invariant |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values, or the invariant at `i = 0` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| index out of range | `a[k]` with `k` not known to be in `0 .. a.Length - 1` | a bound invariant such as `0 <= k <= i` |

---

## Part 1 · `PartitionEvens`

Statement: rearrange `a` in place (a permutation of its old contents) so that all even elements
come first, and return the boundary `k`: evens on `[0, k)`, odds on `[k, a.Length)`.

### Swapping two cells

**R1 · `v[i], v[j] := v[j], v[i]`** changes the **context** all at once: both right-hand sides are
read *before* anything is written, so a swap needs no temporary. Cells that are not written keep
their values. `i == j` is allowed (both sides write the same value), and then the swap changes
nothing. That is the exercise's case `k == i`. Placeholders: `v: array<int>`, indices `i j` in
range, `modifies v`.

| Experiment | Verifier |
|---|---|
| off R1 `v[i], v[j] := v[j], v[i];` | ✗ postcondition `ensures v[i] == old(v[j]) && v[j] == old(v[i])` |
| probe `assert v[i] == old(v[i]);` | ✗ unknown |
| probe `assert i == j ==> v[i] == old(v[i]);` | ✓ known |
| probe `assert forall p :: 0 <= p < v.Length && p != i && p != j ==> v[p] == old(v[p]);` | ✓ known |

The first probe fails because it holds only when `i == j` (or the two values were equal); the
second says exactly that.

### Keeping a permutation

**R2 · `invariant multiset(v[..]) == multiset(old(v[..]))`** changes the **goal list**: every pass
must keep the array a permutation of its starting contents. `multiset(s)` counts how often each
value occurs in `s`, ignoring the order. The verifier sees by itself that a swap leaves the multiset
unchanged, so the invariant needs no extra step in the body. Without the invariant it forgets the
permutation fact at the loop. A plain write is not a swap and breaks it. Placeholders:
`v: array<int>` nonempty, `modifies v`, a loop that swaps `v[0]` with each `v[i]`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant multiset(v[..]) == multiset(old(v[..]))` | ✗ postcondition `ensures multiset(v[..]) == multiset(old(v[..]))` |
| probe `assert multiset(v[..]) == multiset(old(v[..]));` | ✓ known |
| probe `v[0] := v[i];` | ✗ invariant maintained `invariant multiset(v[..]) == multiset(old(v[..]))` |

### Zones

**R3 · a zone whose both ends move** changes the **goal list** through its invariants. In the guide,
`s` marks the start of the trailing run of multiples of 3 in the scanned part `[0, i)`. Three
invariants: the boundaries are in order (`0 <= s <= i`; without it, `v[s - 1]` may be out of range),
one `forall` for the zone `[s, i)`, and one for the element just before it. When the scan meets a
non-multiple, `s` jumps to `i + 1` and the zone `[i + 1, i + 1)` is empty, so the `forall` holds
trivially. Both ends of the exercise's odd zone `[k, i)` move too, but differently: `i` grows every
pass, and on an even element `k` grows by one while the swap moves the zone's first odd element to
its new end `i`. The guide's predicate `M3(x)` is `x % 3 == 0`. Dafny's `x % m` (for `m > 0`)
is always in `0 .. m - 1`, also for negative `x`. Placeholders: `v: array<int>`, the boundary `s`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant 0 <= s <= i` | ✗ postcondition `ensures 0 <= s <= v.Length` · ✗ index `invariant s == 0 \|\| !M3(v[s - 1])` |
| off R3 `invariant forall p :: s <= p < i ==> M3(v[p])` | ✗ postcondition `ensures forall p :: s <= p < v.Length ==> M3(v[p])` |
| off R3 `invariant s == 0 \|\| !M3(v[s - 1])` | ✗ postcondition `ensures s == 0 \|\| !M3(v[s - 1])` |
| probe `assert forall p :: s <= p < i + 1 ==> M3(v[p]);` | ✓ known |
| probe `assert (-7) % 3 == 2;` | ✓ known |
| probe `assert M3(-6) && !M3(-7);` | ✓ known |

The first probe is the zone invariant for the next pass, already known at the end of the body: the
verifier checks both cases (`s` jumped, or `v[i]` joined the zone) by itself.

### Worked combinations

**W1 · R3 + R2 + R1:** one bubble pass moves the maximum to the end. The zone `[0, i]` holds
elements at most `v[i]` (an R3-style `forall`). When `v[i] > v[i + 1]`, one swap (R1) carries the
larger value forward and keeps the zone true for `i + 1`. The multiset invariant (R2) needs no help.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall p :: 0 <= p <= i ==> v[p] <= v[i]` | ✗ postcondition `ensures forall p :: 0 <= p < v.Length ==> v[p] <= v[v.Length - 1]` |
| off W1 `invariant multiset(v[..]) == multiset(old(v[..]))` | ✗ postcondition `ensures multiset(v[..]) == multiset(old(v[..]))` |
| off W1 `v[i], v[i + 1] := v[i + 1], v[i];` | ✗ invariant maintained `invariant forall p :: 0 <= p <= i ==> v[p] <= v[i]` |
| probe `assert v[i] <= v[i + 1];` | ✓ known |

The exercise combines the same three: two zone invariants like R3's, the multiset invariant of R2,
and the swap of R1 when the scan meets an even element.

## Traps

- **Swap with one parallel assignment.** `a[k] := a[i]; a[i] := a[k];` copies `a[i]` into both
  cells. In the exercise it fails with "this invariant could not be proved to be maintained by the
  loop" on the odd-zone invariant.
- **`k == i` is fine.** When no odd element has been seen yet, `a[k], a[i] := a[i], a[k]` swaps a
  cell with itself, which changes nothing (R1). No special case is needed.
- **`%` on negative numbers.** Dafny's `%` is never negative for a positive divisor:
  `-7 % 3 == 2`, `-3 % 2 == 1`. So `x % 2 != 0` means `x % 2 == 1` for every int, and the spec's
  parity tests are right for negative elements too.
- **An odd element needs no code.** The odd zone `[k, i)` grows by itself when `i` advances.
- **The bound invariant `0 <= k <= i` is easy to forget.** Without it the verifier does not know
  `a[k]` is in range ("index out of range") or that `k <= a.Length` at the end.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| swap two cells | `a[i], a[j] := a[j], a[i];` | R1 |
| "still a permutation" through a loop | `invariant multiset(a[..]) == multiset(old(a[..]))` | R2 |
| a finished zone `[lo, hi)` | `invariant forall p :: lo <= p < hi ==> P(a[p])` | R3 |
| the boundaries in range | `invariant 0 <= k <= i` | R3 |
| x is even / odd (any sign) | `x % 2 == 0` / `x % 2 != 0` | R3 |
| a zone kept across a swap | the swap (R1) plus the zone `forall` (R3) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
