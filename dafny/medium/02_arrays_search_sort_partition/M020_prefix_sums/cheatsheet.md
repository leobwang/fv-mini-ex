# M020 · Prefix sums: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, arrays,
sequences and slices `s[..k]`. **New here:** allocating an array (`new`), `for` loops, sequence
extensionality, writing array elements, aliasing, and ghost spec functions.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M020` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant or `assert` that supplies the missing fact |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a step in the body (R3), or a stronger invariant |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values, or the invariant at `i = 0` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| index out of range | `a[i]` with `i` not known to be in `0 .. a.Length - 1` | a bound in the invariant or `requires` |

---

## Part 1 · `PrefixSums`

Statement: allocate a fresh array `p` of the same length as `a`, with `p[i]` equal to the sum of the
first `i` elements of `a`, so `p[0] = 0`. `Sum` is a `ghost function`: it exists only for the
verifier, so specs, invariants and asserts may use it and compiled code may not. The values written
into `p` must be computed by code, in one pass: a running total, like W1's `c` for the ghost `Count`.

### Allocating the result

**R1 · `b := new int[n]`** changes the **context**: afterwards the verifier knows `b.Length == n`,
`fresh(b)` (b did not exist when the method started), and so `b != a` for every array `a` the method
was given. A method may write the elements of an array it allocated without a `modifies` clause.
Placeholders: `a: array<int>`, `n: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert b.Length == n;` | ✓ known |
| probe `assert b != a;` | ✓ known |

### The loop

**R2 · `for i := lo to hi` with `invariant J`** changes the **goal list**. The verifier knows
`lo <= i < hi` inside the body by itself. It proves `J` at `i = lo`, proves that one pass of the body
keeps `J` (from `i` to `i + 1`), and proves the code after the loop from `J` at `i = hi`. Without
`J` it forgets everything the loop changed. `i` exists only inside the loop. Placeholders: `n: nat`,
the counter `c`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant c == i` | ✗ postcondition `ensures c == n` |
| probe `assert 0 <= i < n;` | ✓ known |

**R3 · `assert s[..k + 1][..k] == s[..k];`** changes the **context**. A recursive function on
sequences (`Count` in the guide, `Sum` in the exercise) peels off the last element, so unfolding
`Count(s[..k + 1])` needs "`s[..k + 1]` without its last element is `s[..k]`". The verifier does not
see that by itself. The assert makes it compare the two sequences element by element
(extensionality). After it, `Count(s[..k + 1])` unfolds to `Count(s[..k])` plus the last element's
contribution. Placeholders: `s: seq<int>`, `k: nat` with `k < |s|`.

| Experiment | Verifier |
|---|---|
| off R3 `assert s[..k + 1][..k] == s[..k];` | ✗ postcondition `ensures Count(s[..k + 1]) == Count(s[..k]) + (if s[k] % 2 == 0 then 1 else 0)` |

### Writing the result array

**R4 · `b[j] := v`** changes the **context**: `b[j] == v`, and every other element of `b` keeps its
value. So a loop that fills `b` keeps the invariant "every entry already written is right",
`forall k :: 0 <= k < i ==> b[k] == F(k)`. It holds at `i = 0` (nothing written) and writing entry
`i` keeps it. This invariant is usually the postcondition with the bound (`n`, `a.Length`)
replaced by `i`. Placeholders: `b: array<int>`, the rule `F(k) = 3 * k`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall k :: 0 <= k < i ==> b[k] == 3 * k` | ✗ postcondition `ensures forall k :: 0 <= k < n ==> b[k] == 3 * k` |
| probe `assert b[i] == 3 * i;` | ✓ known |

**R5 · aliasing (`requires a != b`)** changes the **context**. Writing `b` leaves another array `a`
unchanged only when the verifier knows they are different arrays. For two parameters you say so in
`requires`. For an array from `new`, the verifier knows it already (R1). The same goes for facts
that mention `a`'s elements through a slice: `acc == Sum(a[..i])` survives writing `p[i]` because
`p` is fresh. Placeholders:
`a b: array<int>`, both nonempty, `modifies b`.

| Experiment | Verifier |
|---|---|
| off R5 `requires a != b` | ✗ postcondition `ensures a[0] == old(a[0])` |

### Worked combinations

**W1 · R2 + R3:** count the even elements of `a` with a running count `c`. Invariant: `c` counts the
scanned part. Body: unfold `Count` one element (R3). After the loop the scanned part is
`a[..a.Length]`, and one more extensionality step makes that `a[..]`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant c == Count(a[..i])` | ✗ postcondition `ensures c == Count(a[..])` |
| off W1 `assert a[..i + 1][..i] == a[..i];` | ✗ invariant maintained `invariant c == Count(a[..i])` |
| probe `assert c == Count(a[..a.Length]);` | ✓ known |
| probe `assert c == Count(a[..]);` | ✗ unknown |
| off W1 `assert a[..a.Length] == a[..];` | ✗ postcondition `ensures c == Count(a[..])` |

The two probes after the loop are the point of W1: the verifier knows the invariant at
`i = a.Length`, but `a[..a.Length]` and `a[..]` are different text to it until the R3-style step.

**W2 · R1 + R4 + R5:** a fresh array `b` with `b[k] == a[k] + 1`. `b` is fresh, so writing it never
changes `a`, and the invariant about `a`'s elements needs no help.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall k :: 0 <= k < i ==> b[k] == a[k] + 1` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> b[k] == a[k] + 1` |
| probe `assert a[i] == old(a[i]);` | ✓ known |

The exercise combines the two: a running total like W1's `c`, and an output array like W2's `b`.

## Traps

- **`Sum` is ghost.** `p[i] := Sum(a[..i]);` is rejected before verification ("a call to a ghost
  function is allowed only in specification contexts"), and so is the one-line initializer
  `p := new int[a.Length](i reads a requires 0 <= i <= a.Length => Sum(a[..i]));`. Write `acc`;
  `Sum` belongs in the invariants.
- **Recomputing every sum skips the exercise.** A compiled copy of `Sum` declared before the method
  (with `ensures S(s) == Sum(s)`, or plus an empty lemma proving the two equal) makes the one-line
  initializer verify again with `S` for `Sum`. So does a recursive helper method with
  `ensures r == Sum(s)` and `p[i] := SumM(a[..i]);` in a loop. These are correct but quadratic,
  and need no running total and no R3 step. The spec cannot require one pass: write the loop with
  `acc`.
- **Order in the body.** `p[0]` must be `0`, so write entry `i` *before* adding `a[i]` to the total.
  The other order fails with "this invariant could not be proved to be maintained by the loop" on
  the written-entries invariant.
- **The verifier does not unfold `Sum(a[..i + 1])` by itself** (R3). Without the step, the total's
  invariant is "not maintained", even though it is true.
- **`for i := 0 to n` runs `i = 0 … n - 1`.** After the loop `i` is gone. Facts about the end are
  the invariants at `i = n`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a new array of length n | `p := new int[n];` | R1 |
| a loop over `0 .. n - 1` | `for i := 0 to n invariant … { … }` | R2 |
| a running total | `var acc := 0;` before the loop, `invariant acc == F(a[..i])` | R2 |
| unfold a last-element recursive function one step | `assert s[..k + 1][..k] == s[..k];`, first in the loop body | R3 |
| "every entry written so far is right" | `invariant forall k :: 0 <= k < i ==> p[k] == …` | R4 |
| writing one array cannot change another | fresh from `new` (R1), or `requires a != b` | R5 |
| turn `a[..a.Length]` into `a[..]` | `assert a[..a.Length] == a[..];` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
