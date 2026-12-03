# M026 · Two-sum on a sorted array: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, arrays,
`forall` in specifications. **New here:** returning several out-parameters at once, two pointers
moving inward, an elimination invariant ("everything outside the window is ruled out"), and using
a sortedness `requires` to rule out a whole row of pairs.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M026` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that `return` (or the end), what the verifier knows does not imply that `ensures` | the invariant that carries the missing fact out of the loop (R3), or other return values (R1) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | a fact the move relies on (sortedness, R4), or move the other pointer |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values, or the invariant at the start |
| index out of range | `a[lo]` or `a[hi]` with the index not known to be in `0 .. a.Length - 1` | a bounds invariant on the pointers (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `TwoSum`

Statement: `a` is sorted (`a[p] <= a[q]` whenever `p < q`). Return `found` and indices `i < j` with
`a[i] + a[j] == target` when such a pair exists; return `found == false` only when no pair `p < q`
has that sum.

### Returning the answer

**R1 · `return e1, e2;`** changes the **goal list**. It assigns the out-parameters in the order
they are declared (`found := e1`, `k := e2`) and leaves the method at once, so every postcondition
must hold right there, with those values. Inside a loop it also ends the loop: a pass that returns
need not keep the invariant. Placeholders: `b: array<int>`, out-parameters `found: bool`, `k: int`.

| Experiment | Verifier |
|---|---|
| probe `return true, i + 1;` | ✗ postcondition `ensures found ==> 0 <= k < b.Length && b[k] < 0` |
| off R1 `return true, i;` | ✗ invariant maintained `invariant forall x :: 0 <= x < i ==> b[x] >= 0` |

Without the `return`, the pass that finds `b[i] < 0` goes on to `i + 1`, and the invariant "no
negative before `i`" is false there.

### Two pointers

**R2 · two pointers in `while lo < hi`** changes the **goal list**: every access `b[lo]`, `b[hi]`
is a goal "index in bounds", and after the loop the verifier knows only the invariants and
`lo >= hi`. The bounds invariant keeps both pointers inside the array; with `lo <= hi` as well,
the loop ends with `lo == hi`. `lo <= hi` holds at the start only because `b` is nonempty (for an
empty array `hi` starts at `-1`; see Traps). Dafny works out `0 <= lo` by itself for a counter that starts at 0
and only goes up, and guesses `decreases hi - lo`; neither needs a step. Placeholders:
`b: array<int>`, nonempty.

| Experiment | Verifier |
|---|---|
| off R2 `invariant hi < b.Length` | ✗ postcondition `ensures 0 <= m < b.Length` · ✗ index `if b[lo] <= b[hi] { lo := lo + 1; } else { hi := hi - 1; }` |
| off R2 `invariant lo <= hi` | ✗ postcondition `ensures 0 <= m < b.Length` |
| probe `assert 0 <= lo < hi < b.Length;` | ✓ known |
| probe `assert lo == hi;` | ✓ known |

### The pair invariant

**R3 · an elimination invariant `forall x :: … && (x < lo || x > hi) ==> Done(x)`** changes the
**goal list**. It says "every index outside the window `[lo, hi]` is already dealt with". Each
move of a pointer drops one index out of the window, so the body must show that index is done.
When the loop ends the window is (at most) one index, and "outside" covers everything else. In the
guide, `Done(x)` is "`b[x]` is at most one of the two ends", which gives the maximum. In the
exercise the same shape runs over **pairs** `p < q`: a pair is ruled out once `p` or `q` lies
outside the window. Placeholders: `b: array<int>`, nonempty.

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall x :: 0 <= x < b.Length && (x < lo \|\| x > hi) ==> b[x] <= b[lo] \|\| b[x] <= b[hi]` | ✗ postcondition `ensures forall x :: 0 <= x < b.Length ==> b[x] <= b[m]` |
| probe `assert forall x :: 0 <= x < b.Length && x != lo ==> b[x] <= b[lo];` | ✓ known |

The probe is what the invariant gives at the exit, where `lo == hi`: every other index is outside
the window.

### Why a pointer may move

**R4 · a sortedness `requires`** (a `forall` over pairs `x < y`) changes the **context**: the
verifier may use `c[x] <= c[y]` for any two indices it sees. That rules out a whole row at once: if
`v < c[j]`, then `v` differs from `c[j]` and from every later element, since those are `>= c[j]`.
The pair `x < y` is strict; `y == j` is covered by `v < c[j]` itself. In the exercise: if
`a[lo] + a[hi] < target`, no partner `q <= hi` works for `lo`, since `a[q] <= a[hi]`; the partners
`q > hi` are ruled out already. Placeholders: `c: array<int>`, `v: int`, `j` an index of `c`.

| Experiment | Verifier |
|---|---|
| off R4 `requires forall x, y :: 0 <= x < y < c.Length ==> c[x] <= c[y]` | ✗ postcondition `ensures forall y :: j <= y < c.Length ==> v != c[y]` |
| probe `assert forall y :: j < y < c.Length ==> c[j] <= c[y];` | ✓ known |

### Worked combination

**W1 · R2 + R3 + R4 + R1:** a common element of two sorted arrays `b` and `c`, one pointer in
each (`i` in `b`, `j` in `c`, both moving forward). Invariant: every pair `(x, y)` with `x < i` or
`y < j` is ruled out (R3 over pairs). Body: equal, return all three outputs (R1); `b[i] < c[j]`,
the row of `i` is ruled out by `c`'s sortedness (R4), so `i` moves; otherwise the same for `j`,
using `b`'s sortedness. After the loop one pointer is at its end, so every pair is ruled out.

| Experiment | Verifier |
|---|---|
| off W1 `requires forall x, y :: 0 <= x < y < b.Length ==> b[x] <= b[y]` | ✗ invariant maintained `invariant forall x, y :: 0 <= x < b.Length && 0 <= y < c.Length && (x < i \|\| y < j) ==> b[x] != c[y]` |
| off W1 `requires forall x, y :: 0 <= x < y < c.Length ==> c[x] <= c[y]` | ✗ invariant maintained `invariant forall x, y :: 0 <= x < b.Length && 0 <= y < c.Length && (x < i \|\| y < j) ==> b[x] != c[y]` |
| off W1 `invariant forall x, y :: 0 <= x < b.Length && 0 <= y < c.Length && (x < i \|\| y < j) ==> b[x] != c[y]` | ✗ postcondition `ensures !found ==> forall x, y :: 0 <= x < b.Length && 0 <= y < c.Length ==> b[x] != c[y]` |
| probe `assert forall y :: 0 <= y < c.Length ==> b[i] != c[y];` | ✓ known |
| probe `assert i == b.Length \|\| j == c.Length;` | ✓ known |

The first probe is the R4 argument inside the loop: just before `i` moves, the whole row of `i` is
known to be ruled out. The exercise is W1 on one array, with the pointers at both ends moving
toward each other and a sum in place of equality.

## Traps

- **`:|` is banned (the problem's `BANNED:` line).** Dafny compiles a bounded `exists`, so
  `found := exists p, q :: …` is legal code, and `i, j :| …` could then pick a pair with no loop.
  `./check` rejects any `:|` outside the spec: the indices have to come from the two pointers.
- **Which pointer moves.** Sum too small: move `lo` up (the smallest element cannot reach
  `target` with anything in the window). Sum too large: move `hi` down. The other way round fails
  with "this invariant could not be proved to be maintained by the loop" on the pair invariant.
- **The pair invariant must name both sides.** With only `p < lo ==> …`, the pairs dropped by
  moving `hi` are not covered: the invariant is not maintained, and the `!found` postcondition
  fails.
- **The `a.Length < 2` guard and the bounds invariant go together.** Without the guard,
  `a.Length == 0` starts the loop with `lo = 0`, `hi = -1`. Then `invariant … && lo <= hi` (R2's
  form) fails with "this loop invariant could not be proved on entry"; `lo <= hi + 1`, or no
  relation between `lo` and `hi`, verifies with or without the guard.
- **After the loop, `lo >= hi`, not `lo == hi`.** The pair invariant needs only that: `p < q` and
  `p >= lo` give `q > hi`.
- **`return` with several values assigns them in declaration order**, so `return true, lo, hi`
  sets `found`, `i`, `j`. A wrong value fails the postcondition at that `return`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the fact the verifier is missing.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| return several out-parameters | `return true, lo, hi;` (declaration order) | R1 |
| two pointers moving inward | `var lo, hi := 0, a.Length - 1; while lo < hi invariant … { … }` | R2 |
| keep both pointers in bounds | `invariant 0 <= lo && hi < a.Length` | R2 |
| "everything outside the window is done" | `invariant forall x :: … && (x < lo \|\| x > hi) ==> Done(x)` | R3 |
| the same for pairs | `forall p, q :: 0 <= p < q < a.Length && (p or q outside the window) ==> …` | R3, W1 |
| why a pointer may move | sortedness: every later element is `>=`, every earlier `<=` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
