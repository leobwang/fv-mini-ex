# H009 · Insertion sort: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`/`modifies`, `old`, `for` and `while` loops
with invariants, arrays and slices `a[..i]`. **New here:** calling a helper method that has its own
contract, `multiset` for "a permutation of", the simultaneous swap, and a `while` guard that
short-circuits.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors a broken alternative gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H009` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that carries the fact to the end of the loop (R2, W1, W2) |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | at the call, the caller does not know the callee's `requires` | an invariant that holds the fact at the call (W1: `invariant forall k :: 0 <= k < i ==> b[k] <= b[0]` carries `W1_PullMax`'s `requires`) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | the missing work in the body (the call, the swap), or a stronger invariant |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values (`j := i`), or the invariant at the start |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| index out of range | `a[k]` with `k` not known to be in `0 .. a.Length - 1` | a bound in the invariant, or test `j > 0` *before* reading `a[j - 1]` (R4) |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny's guessed measure is not shown to shrink | usually a sign the guard is wrong; else `decreases e` |

---

## Part 1 · `InsertionSort`

Statement: sort `a` in place. Afterwards `Sorted(a[..])` (every earlier element is `<=` every later
one) and `multiset(a[..]) == multiset(old(a[..]))` (the same elements as at the start, each as
often). The milestones split the work: `InsertOne(a, i)` inserts `a[i]` into the sorted prefix
`a[..i]`, and `SortedExcept(s, hi, j)` is "`s` is sorted on positions `0` to `hi` inclusive (the
slice `s[..hi + 1]`) except at position `j`, and `s[j]` is `<=` everything to its right up to `hi`".

### Splitting the work into a helper method

**R1 · a method call `M(a, k);`** changes the **context**. The caller never sees `M`'s body. `M`'s
`requires` at the call become a goal, its `ensures` become known, and because `M` has `modifies a`,
every other fact about `a`'s elements is forgotten. A helper method is a sealed box: whatever the
caller needs afterwards must be in its `ensures`. Placeholders: `a: array<int>` with at least two
elements, the helper `R1_SetZero(a, k)` that writes `a[k] := 0`.

| Experiment | Verifier |
|---|---|
| off R1 `ensures a[k] == 0` | ✗ postcondition `ensures a[0] == 0` |
| probe `assert a[0] == 0;` | ✓ known |
| probe `assert a[1] == old(a[1]);` | ✗ unknown |

The second probe is the point: the helper never touches `a[1]`, but its contract does not say so.

### The permutation fact

**R2 · `multiset(b[..]) == multiset(old(b[..]))`** says that `b` is a permutation of its old
contents. As a loop invariant `J` it changes the **goal list**: the verifier proves `J` at entry,
proves that one pass of the body keeps `J`, and proves the code after the loop from `J`. A swap of
two elements keeps it with no help; overwriting one element does not. Without the invariant the loop
forgets it, even though every pass only swaps. Placeholders: `b: array<int>`, nonempty; the loop
swaps `b[k]` and `b[k + 1]` for `k = 0 … b.Length - 2`, which rotates `b` left by one.

| Experiment | Verifier |
|---|---|
| off R2 `invariant multiset(b[..]) == multiset(old(b[..]))` | ✗ postcondition `ensures multiset(b[..]) == multiset(old(b[..]))` |
| probe `assert multiset(b[..]) == multiset(old(b[..]));` | ✓ known |
| probe `b[k] := b[k + 1];` | ✗ invariant maintained `invariant multiset(b[..]) == multiset(old(b[..]))` |

### Swapping two elements

**R3 · `a[p], a[q] := a[q], a[p];`** changes the **context**: both right-hand sides are read first,
with the old values, then both elements are written. So it swaps. Two separate assignments are not a
swap: the second reads the element the first one wrote. Placeholders: `a: array<int>`, indices
`p q` in bounds (`p != q` in the sequential version).

| Experiment | Verifier |
|---|---|
| off R3 `a[p], a[q] := a[q], a[p];` | ✗ postcondition `ensures a[p] == old(a[q]) && a[q] == old(a[p])` |
| probe `assert a[q] == old(a[p]);` | ✗ unknown |

The probe sits in `R3_sequential`, after `a[p] := a[q]; a[q] := a[p];`.

### The inner loop's guard

**R4 · `while j > 0 && a[j - 1] > x`** changes the **context** twice. `&&` short-circuits, so
`a[j - 1]` is read only when `j > 0`, and the index is safe. After the loop the negated guard,
`j == 0 || a[j - 1] <= x`, is known. Facts about `j` itself come from an invariant: the bound
`0 <= j <= a.Length` is the step. Placeholders: `a: array<int>`, a value `x`; `j` walks down from
`a.Length` while the element to its left is bigger than `x`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant 0 <= j <= a.Length` | ✗ postcondition `ensures 0 <= j <= a.Length` |
| probe `assert j == 0 \|\| a[j - 1] <= x;` | ✓ known |
| probe `var bad := a[j - 1] > x && j > 0;` | ✗ index `var bad := a[j - 1] > x && j > 0;` |

The first probe is the negated guard. The second is the guard in the wrong order: with `j == 0`
after the loop, `a[j - 1]` is read before `j > 0` is tested.

### Worked combinations

**W1 · R1 + R2:** an outer loop whose body is one call to a helper with its own contract. The
helper's `requires` is the loop's property at `i`, its `ensures` the same property at `i + 1` plus
the permutation fact, and the loop's invariants are exactly those two facts. Here
`W1_PullMax(b, i)` swaps `b[i]` into `b[0]` when it is bigger, so afterwards `b[0]` is the largest
of `b[..i + 1]`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall k :: 0 <= k < i ==> b[k] <= b[0]` | ✗ postcondition `ensures forall k :: 0 <= k < b.Length ==> b[k] <= b[0]` · ✗ precondition `W1_PullMax(b, i);` |
| off W1 `invariant multiset(b[..]) == multiset(old(b[..]))` | ✗ postcondition `ensures multiset(b[..]) == multiset(old(b[..]))` |
| off W1 `W1_PullMax(b, i);` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> b[k] <= b[0]` |

Without the first invariant the call's `requires` is not known: the helper needs the property at
`i`, and only the invariant carries it from one pass to the next.

**W2 · R2 + R3:** an invariant about a **moving** position. One bubble pass carries the largest
element rightwards. The invariant says that the element at the moving position `i` is `>=`
everything to its left; a conditional swap keeps it, and keeps the permutation fact.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall k :: 0 <= k <= i ==> b[k] <= b[i]` | ✗ postcondition `ensures forall k :: 0 <= k < b.Length ==> b[k] <= b[b.Length - 1]` |
| off W2 `invariant multiset(b[..]) == multiset(old(b[..]))` | ✗ postcondition `ensures multiset(b[..]) == multiset(old(b[..]))` |
| off W2 `b[i], b[i + 1] := b[i + 1], b[i];` | ✗ invariant maintained `invariant forall k :: 0 <= k <= i ==> b[k] <= b[i]` |
| probe `assert forall k :: 0 <= k <= i + 1 ==> b[k] <= b[i + 1];` | ✓ known |

The exercise combines the two: `InsertionSort` is W1's outer loop around `InsertOne`, and
`InsertOne`'s invariant `SortedExcept(a[..], i, j)` is W2's idea for a position `j` that moves left.

## Traps

- **Any correct sort meets the `ensures`.** The spec cannot tell insertion sort from another
  in-place sort. Follow the milestones: they are the insertion step and its invariant.
- **The guard order matters.** `while j > 0 && a[j - 1] > a[j]` is safe; `while a[j - 1] > a[j] &&
  j > 0` gives "index out of range" four times on the `while` line (twice at `a[j - 1]`, twice at
  `a[j]`) and "function precondition could not be proved" on the `SortedExcept` invariant (measured
  on the solution).
- **The caller knows only the helper's `ensures`** (R1). If `InsertOne` promised only
  `Sorted(a[..i + 1])`, the outer permutation invariant would be "not maintained": the call forgets
  everything else about `a`.
- **Swaps keep the permutation fact, but loops forget it.** Both loops need the `multiset`
  invariant; without it the method's `multiset` postcondition fails (R2).
- **Some milestone steps are free in Dafny 4.11.** `ExceptToSorted` verifies with an empty body, and
  `InsertOne` verifies without calling it (the solution keeps the call only to mark where the step
  happens). On paper the lemma's only real case is `q == j`: `s[p] <= s[j - 1] <= s[j]`. The real
  work is the invariants, the call and the swap.
- **`SortedExcept` has a `requires`** (`0 <= j <= hi < |s|`), so every use must be in range. In
  `InsertOne` this costs nothing and gives the bound on `j` for free: Dafny checks that `requires`
  wherever it checks the invariant, and then assumes it, so `0 <= j <= i` is known in the loop body
  and after the loop with no bound invariant of its own.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| hand part of the work to a helper | `method H(a: array<int>, i: int) requires P(i) modifies a ensures P(i + 1) ensures …` | R1 |
| what the caller knows after `H(a, i);` | `H`'s `ensures`, nothing else about `a` | R1 |
| "a is a permutation of its input" | `multiset(a[..]) == multiset(old(a[..]))`, as an invariant of every loop | R2 |
| swap two elements | `a[p], a[q] := a[q], a[p];` | R3 |
| read `a[j - 1]` in a guard safely | `while j > 0 && a[j - 1] > x` (test `j > 0` first) | R4 |
| what holds after `while G` | the invariants and `!G`, e.g. `j == 0 \|\| a[j - 1] <= x` | R4 |
| a loop that calls the helper once per pass | `for i := 0 to a.Length invariant P(i) invariant multiset(…) == … { H(a, i); }` | W1 |
| an invariant about a moving position | `forall k :: 0 <= k <= i ==> b[k] <= b[i]` (insertion sort: `SortedExcept(a[..], i, j)`) | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
