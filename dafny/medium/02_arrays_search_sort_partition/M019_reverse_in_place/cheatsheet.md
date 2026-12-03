# M019 · Reverse in place: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `modifies`, `while` and `for` loops with
invariants, arrays, quantifiers. **New here:** the simultaneous assignment (swap), `old(a[k])`
inside loop invariants with zone invariants, and two indices that meet in the middle.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M019` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that supplies the missing fact (a done zone, R2) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | often a missing untouched-zone invariant: the body does not know the cell it reads still holds its old value (R2) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values, or the invariant at `i = 0` |
| index out of range | `a[e]` with `e` not known to be in `0 .. a.Length - 1` | a bound invariant such as `0 <= i <= n / 2` (R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Reverse`

Statement: change `a` in place so that each `a[i]` ends up holding the value that its mirror
`a[a.Length - 1 - i]` had at the start. `old(e)` is the value of `e` when the method started.

### Swapping two elements

**R1 · `a[i], a[j] := a[j], a[i];`** changes the **context**. A simultaneous assignment reads both
right-hand sides before it writes either element, so afterwards `a[i]` holds the old `a[j]` and
`a[j]` the old `a[i]`, and every other element keeps its value. No temporary variable is needed.
When `i == j` both sides write the same value, which Dafny allows. Placeholders: `a: array<int>`,
indices `i j` in range, `modifies a`.

| Experiment | Verifier |
|---|---|
| off R1 `a[i], a[j] := a[j], a[i];` | ✗ postcondition `ensures a[i] == old(a[j])` |
| probe `assert forall k :: 0 <= k < a.Length && k != i && k != j ==> a[k] == old(a[k]);` | ✓ known |

### Zones: `old` in loop invariants

**R2 · `old(a[k])` inside a loop invariant** changes the **goal list**: the invariant compares the
array now with the array at the start of the method. A loop that writes `a` forgets everything about
`a` except its invariants, so it needs one invariant per **zone**:

- the **done** zone: `forall k :: 0 <= k < i ==> a[k] == F(old(a[k]))`, the final values;
- the **untouched** zone: `forall k :: i <= k < a.Length ==> a[k] == old(a[k])`, still the start values.

The untouched zone is what tells the body that the cell it is about to read, `a[i]`, still holds
its old value; without it the done zone cannot be kept. Placeholders: `a: array<int>`, the rule
`F(x) = 2 * x`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall k :: 0 <= k < i ==> a[k] == 2 * old(a[k])` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == 2 * old(a[k])` |
| off R2 `invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> a[k] == 2 * old(a[k])` |
| probe `assert a[i] == old(a[i]);` | ✓ known |
| probe `assert a[i] == 2 * old(a[i]);` | ✗ unknown |

The first probe holds only because of the untouched zone; the second fails because entry `i` is not
done yet when the body starts.

### Two indices meeting in the middle

**R3 · `while i < n / 2` with `invariant 0 <= i <= n / 2`** changes the **context** after the
loop. The left index is `i`, the right index its mirror `n - 1 - i`. After the loop, the bound and
the negated guard give `i == n / 2`; that is the bound's main job. Its other job is inside
invariants that quantify over `k < i`: there it keeps an index such as `n - 1 - k` in range. It does
**not** put the body's indices in range: the guard `i < n / 2` already gives `i < n - 1 - i < n`,
and Dafny infers `0 <= i` by itself for a counter that starts at 0 and only grows (the first probe
below holds even without the bound). Placeholders: `a: array<int>`, `n == a.Length`, a counter `c`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant 0 <= i <= n / 2` | ✗ postcondition `ensures c <= a.Length / 2` |
| probe `assert i < n - 1 - i < n;` | ✓ known |
| probe `assert i == n / 2;` | ✓ known |

### Worked combinations

**W1 · R1 + R2:** swap two arrays `a` and `b` element by element (`requires a != b`). Each pass
swaps `a[i]` with `b[i]` in one simultaneous assignment (R1). Done zone: the first `i` positions are
swapped; untouched zone: the rest still hold their start values, for both arrays (R2).

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall k :: 0 <= k < i ==> a[k] == old(b[k]) && b[k] == old(a[k])` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == old(b[k]) && b[k] == old(a[k])` |
| off W1 `invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k]) && b[k] == old(b[k])` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> a[k] == old(b[k]) && b[k] == old(a[k])` |

**W2 · R2 + R3:** set both ends of `a` to 0, moving inward, and leave the middle element alone.
Three zones: the left part `[0, i)` and the right part `[n - i, n)` are done, the middle
`[i, n - i)` is untouched. After the loop `i == n / 2` (R3), so the middle is the single element
`a[n / 2]` when `n` is odd and empty when `n` is even.

| Experiment | Verifier |
|---|---|
| off W2 `invariant 0 <= i <= n / 2` | ✗ postcondition `ensures a.Length % 2 == 1 ==> a[a.Length / 2] == old(a[a.Length / 2])` · ✗ index `invariant forall k :: 0 <= k < i ==> a[k] == 0` · ✗ index `invariant forall k :: n - i <= k < n ==> a[k] == 0` |
| off W2 `invariant forall k :: 0 <= k < i ==> a[k] == 0` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length / 2 ==> a[k] == 0` |
| off W2 `invariant forall k :: n - i <= k < n ==> a[k] == 0` | ✗ postcondition `ensures forall k :: a.Length - a.Length / 2 <= k < a.Length ==> a[k] == 0` |
| off W2 `invariant forall k :: i <= k < n - i ==> a[k] == old(a[k])` | ✗ postcondition `ensures a.Length % 2 == 1 ==> a[a.Length / 2] == old(a[a.Length / 2])` |
| probe `assert n - 1 - i == n - (i + 1);` | ✓ known |

The probe says that the right index `n - 1 - i` is exactly the cell that grows the right zone from
`[n - i, n)` to `[n - (i + 1), n)`. The exercise combines W2's loop and zones with W1's swaps; there
the two outer zones are described together, through the mirror index.

## Traps

- **The middle zone is what makes the swap step work.** Without an invariant saying the middle
  `[i, n - i)` is unchanged, the body does not know that `a[i]` and `a[n - 1 - i]` still hold their
  start values, and the done-zone invariant is "not maintained".
- **Describe both outer zones.** Recording only the left half (`a[k] == old(a[n - 1 - k])` for
  `k < i`) loses the right half, which the swaps also finished: the postcondition fails.
- **A `while` loop needs its bound as an invariant.** Without `0 <= i <= n / 2`, `n - 1 - k` is not
  known to be an index, and every array access in the done-zone invariant is "index out of range"
  (four errors, all on that invariant).
- **Odd length:** the middle element `a[n / 2]` is never swapped; it is its own mirror, so the
  postcondition holds there because the middle zone leaves it unchanged.
- **Mirrored indices into the same array can leave a quantifier without a trigger.**
  `forall k :: 0 <= k < i ==> a[k] == 0 && a[n - 1 - k] == 0` gets the warning "Could not find a
  trigger for this quantifier" (an error under the checker) and then is not maintained: Dafny will
  not pick `a[k]` as the trigger when it also appears as `a[n - 1 - k]`. Pair `a[k]` with `old(…)` as
  the exercise does, or describe the right zone by its own index range, as W2 does.
- **Copying is not in place.** `var s := a[..];` followed by an aggregate `forall` statement that
  writes `a[i] := s[a.Length - 1 - i]` also verifies, because the spec cannot state "O(1) extra
  space". It misses the point of the exercise: use swaps.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| swap two elements, no temporary | `a[i], a[j] := a[j], a[i];` | R1 |
| the value a cell had at the start | `old(a[k])`, also inside invariants | R2 |
| "the scanned part has its final values" | `invariant forall k :: 0 <= k < i ==> a[k] == F(old(…))` | R2 |
| "the rest is unchanged" | `invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])` | R2 |
| left index and its mirror | `while i < n / 2 invariant 0 <= i <= n / 2`, right index `n - 1 - i` | R3 |
| three zones: done, untouched, done | one invariant per zone; the middle is `[i, n - i)` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
