# M030 · Selection sort: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`/`modifies`, `old(e)`, `for` and `while`
loops with invariants, arrays `a` with `a.Length` and `a[i]`, the slices `a[..]` (all of `a`'s
elements as a sequence), `a[..i]` (the first `i`) and `a[i..]` (from `i` on), and bounded `forall`
in specs. From earlier problems: the
argmin scan (E080, whose contract `MinIndex` reuses), a call as one step of a proof (E079), and the
multiset invariant kept by a one-line swap (M029). **New here:** calling a contract-specified
helper inside a loop, the cross-partition invariant that makes a sorted prefix final, and how one
swap with the extreme of the rest moves that invariant one place on.

**Modeling (topic 02):** integers are unbounded `int` (no overflow); arrays are `array<int>`.
`Sorted(s)` is the all-pairs form, `s[p] <= s[q]` for every pair of positions `p < q`. A sort's
spec states both halves, sorted AND a permutation (`multiset(a[..]) == multiset(old(a[..]))`):
sorted alone is met by overwriting `a` with zeros, a permutation alone by doing nothing.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M030` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end (after the loop: the invariants at `i = a.Length`) does not imply that `ensures` | an invariant that carries the missing fact out of the loop |
| … + related location: this proposition could not be proved (inside `Sorted`) | the failing goal is a `Sorted(…)`; the marked `forall` in its body is the part that failed | depends on the main error. On a **postcondition** (`ensures Sorted(a[..])`): the sorted-prefix invariant `Sorted(a[..i])` is missing. On an **invariant maintained** error (`Sorted(a[..i])`): the cross invariant is missing (R2) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a missing invariant it depends on (the cross fact for the sorted prefix), or the missing step (the swap) |
| index out of range | `a[m]` with `m` not known to be in `0 .. a.Length - 1`, inside an invariant too | a range invariant on `m`, written before every invariant that reads `a[m]` (E080) |
| lower bound must not exceed upper bound | `for i := x to y` where `x <= y` is not known before the loop | loop to `a.Length`, not `a.Length - 1` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `MinIndex`

Statement: for `0 <= lo < a.Length`, return a position `m` in `lo .. a.Length - 1` of a smallest
element of the suffix `a[lo], …, a[a.Length - 1]`. This is E080's exercise, with the same contract
text; its entries are in E080's cheatsheet (R1 the scan from `lo + 1`, R2 the range invariant on
`m`, R3 the "best so far" invariant). The guide's helper `MinBefore` is a different scan (over a
prefix, from the right, with a `while` loop); it is the guide's own helper, not an entry.

## Part 2 · `SelectionSort`

Statement: sort `a` in place: afterwards `Sorted(a[..])`, and `a` holds the same elements as
before. The method is selection sort: at each position `i`, from the left, find a smallest
element of the rest with `MinIndex` and swap it into position `i`.

### The helper call

**R1 · a call `m := MinBefore(b, hi);`** changes the **context**: `MinBefore`'s `ensures` at
`(b, hi)` become known, and nothing from its body. `MinBefore` has no `modifies` clause, so the call
cannot change `b`: every fact about `b`'s elements survives it, and inside a loop every invariant
about `b` still holds after the call. The step is a line of `MinBefore`'s contract, so its errors
appear in the callers. Placeholders: `b: array<int>`, `hi` with `0 < hi <= b.Length`;
`MinBefore(b, hi)` is a position of a smallest element of the prefix `b[0], …, b[hi - 1]`; `low` is
the value found.

| Experiment | Verifier |
|---|---|
| off R1 `ensures forall k :: 0 <= k < hi ==> b[best] <= b[k]` | ✗ postcondition `ensures forall k :: 0 <= k < hi ==> low <= b[k]` · ✗ invariant maintained `invariant forall p, q :: 0 <= p < i <= q < b.Length ==> b[p] >= b[q]` |
| probe `assert 0 <= m < hi;` | ✓ known |
| probe `assert m == hi - 1;` | ✗ unknown |
| probe `assert b[..] == old(b[..]);` | ✓ known |

The second probe fails although `MinBefore`'s body starts with `best := hi - 1`: callers see only
the contract. The second error of the off row is in `W1_bottom_k`, the loop that calls `MinBefore`.

### The ordered done part and the cross invariant

**R2 · the cross fact** `forall p, q :: 0 <= p < i <= q < |s| ==> s[p] >= s[q]` ("everything
before `i` is `>=` everything from `i` on") changes the **context**: it makes the ordered part
`s[i..]` final. In the guide the done part sits at the END and grows to the left: to grow it by one,
to `s[i - 1..]`, element `i - 1` must fit before every later element. The part's own order says
nothing about `s[i - 1]`; the cross fact at `p = i - 1` does, and the verifier then gets
`Desc(s[i - 1..])` with no step. The cross fact says nothing about pairs inside the rest `s[..i]`.
Placeholders: `s: seq<int>`, `i: nat` with `0 < i <= |s|`; `Desc(s)` is "descending, all pairs".

| Experiment | Verifier |
|---|---|
| off R2 `requires forall p, q :: 0 <= p < i <= q < \|s\| ==> s[p] >= s[q]` | ✗ postcondition `ensures Desc(s[i - 1..])` |
| probe `assert forall q :: i <= q < \|s\| ==> s[i - 1] >= s[q];` | ✓ known |
| probe `assert forall p :: 0 <= p < i - 1 ==> s[p] >= s[i - 1];` | ✗ unknown |

The failing probe is why the cross fact must be *kept* by the loop, with R3: after the done part
grows to `s[i - 1..]`, the next element `s[i - 2]` must again be bounded against everything after
it. In the exercise the done part is a PREFIX `a[..i]` that grows to the right, so the row of the
cross fact that does the work is `q = i`: it bounds the next element `a[i]` against everything
before it.

### Moving the cross invariant on: swap in the extreme

**R3 · "`b[m]` is the extreme of the rest"** `forall k :: 0 <= k < i ==> b[m] <= b[k]`
changes the **context**: with it, the swap `b[i - 1], b[m] := b[m], b[i - 1]` moves the cross fact
from `i` to `i - 1`. The swap (with `m < i`) only trades places inside the rest `b[..i]`, so the old
cross pairs with `q >= i` survive by themselves. The new pairs, `q = i - 1`: "everything before the
new `b[i - 1]` is `>=` it", are exactly the extreme fact. Before the swap, `b[i - 1]` is just some
element of the rest. Placeholders: `b: array<int>`, positions `m < i`.

| Experiment | Verifier |
|---|---|
| off R3 `requires forall k :: 0 <= k < i ==> b[m] <= b[k]` | ✗ postcondition `ensures forall p, q :: 0 <= p < i - 1 <= q < b.Length ==> b[p] >= b[q]` |
| probe `assert forall p :: 0 <= p < i ==> b[p] >= b[i - 1];` | ✗ unknown |
| probe `assert forall p, q :: 0 <= p < i - 1 < q < b.Length ==> b[p] >= b[q];` | ✓ known |
| probe `assert forall p :: 0 <= p < i - 1 ==> b[p] >= b[i - 1];` | ✓ known |

The first probe sits before the swap, the other two after it. In the exercise the extreme fact is
`MinIndex`'s second `ensures` at `lo = i` (the rest is the suffix), known after the call (R1), and
the swap puts it at position `i`, not `i - 1`.

### Worked combinations

**W1 · R1 + R2 + R3:** put the `k` smallest elements at the END of `b`, in descending order (a
partial selection sort that fills from the right). A `while` loop counts `i` down from `b.Length`
to `b.Length - k`; `MinBefore` finds a smallest element of the rest `b[..i]` (R1), one parallel
swap puts it at position `i - 1` (R3), and `i` moves down. Invariants: `i`'s range (a `while` loop
needs it, unmarked), the done part `b[i..]` is in order (R2 makes it grow), the cross fact (R3
keeps it), and the permutation (M029's multiset invariant).

| Experiment | Verifier |
|---|---|
| off W1 `invariant Desc(b[i..])` | ✗ postcondition `ensures Desc(b[b.Length - k..])` |
| off W1 `invariant forall p, q :: 0 <= p < i <= q < b.Length ==> b[p] >= b[q]` | ✗ postcondition `ensures forall p, q :: 0 <= p < b.Length - k <= q < b.Length ==> b[p] >= b[q]` · ✗ invariant maintained `invariant Desc(b[i..])` |
| off W1 `invariant multiset(b[..]) == multiset(old(b[..]))` | ✗ postcondition `ensures multiset(b[..]) == multiset(old(b[..]))` |
| probe `assert Desc(b[i..]);` | ✓ known |
| probe `assert Desc(b[i - 1..]);` | ✓ known |

The first probe sits right after the `MinBefore` call: the invariant survives it (R1). The second
sits after the swap: the done part has already grown, with no step (R2). Without the cross
invariant the ordered part is not even maintained: it is the second row's invariant error, with the
related location inside `Desc`.

The exercise is **W1 turned around**, with all of the array done: the done part is the PREFIX
`a[..i]`, growing to the right in a `for i := 0 to a.Length` loop (no range invariant needed);
the order is ascending (`Sorted`, `<=`); the helper is `MinIndex(a, i)` over the suffix `a[i..]`;
and the swap puts its result at position `i`. Work out from R2 and R3 which side of `i` each part
of the cross invariant is on. At the end the cross fact is empty (`i = a.Length`), so the
exercise's `ensures` are only `Sorted(a[..])` and the multiset; the cross fact is still needed as
an invariant.

## Traps

- **The sorted prefix alone is not an invariant.** Without the cross invariant, `Sorted(a[..i])`
  fails with "this invariant could not be proved to be maintained by the loop", and the related
  location is the `forall` inside `Sorted`. The prefix is in order, but nothing says the next
  element fits after it (R2).
- **Swap in ONE parallel assignment.** `a[i] := a[m]; a[m] := a[i];` copies `a[m]` twice; only
  the multiset invariant fails ("maintained"). `a[i], a[m] := a[m], a[i];` reads both cells
  first, keeps the multiset with no step, and is fine when `m == i`.
- **`for i := 0 to a.Length`, not `a.Length - 1`.** The last position needs no pass, but
  `a.Length - 1` is `-1` for an empty array: "lower bound must not exceed upper bound", on the
  loop. Looping to `a.Length` is also what makes `Sorted(a[..i])` at the end the first `ensures`.
- **`MinIndex`: the range invariant first.** `lo <= m < j` must come before the invariant that
  reads `a[m]`, or that one fails with "index out of range" (E080).
- **`m :| lo <= m < a.Length && forall k :: …` does not implement `MinIndex`.** Dafny cannot show
  such an `m` exists ("cannot establish the existence of LHS values that satisfy the such-that
  predicate"); that existence is what the scan proves.
- **Any correct sort meets `SelectionSort`'s `ensures`.** The spec cannot tell selection sort from
  another sort; `MinIndex` must still be proved, and the exercise is the selection loop above.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a helper's result | `var m := MinBefore(b, i);`: only its `ensures` are known after it | R1 |
| invariants survive a call | the callee has no `modifies` (or does not modify what they mention) | R1 |
| a sorted part that only grows | `invariant Desc(b[i..])` (the done part, in order) plus the cross invariant | R2 |
| the cross invariant | `invariant forall p, q :: 0 <= p < i <= q < b.Length ==> b[p] >= b[q]` (everything before `i` against everything from `i` on; the order's comparison) | R2, R3 |
| move the cross invariant's boundary one place | swap the extreme of the rest into the boundary position (W1: `i - 1`, then `i := i - 1`) | R3 |
| swap two cells, keep the multiset | `b[i - 1], b[m] := b[m], b[i - 1];` (one parallel assignment) | R3, W1 |
| a sort's permutation half | `invariant multiset(b[..]) == multiset(old(b[..]))` | W1 |
| a loop over every position, empty array included | `for i := 0 to a.Length` (a `while` loop would also need `invariant 0 <= i <= a.Length`) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
