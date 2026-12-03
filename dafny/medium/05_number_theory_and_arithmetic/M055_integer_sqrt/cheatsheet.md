# M055 · Integer square root: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, `nat` and
`int`. **New here:** a loop whose exit condition is half of the postcondition, a guard that is a
product, and the termination measure Dafny guesses from a guard. **Stretch:** bisection (W1).

floor(sqrt(n)) is the largest natural number r with r * r <= n; equivalently
r * r <= n < (r + 1) * (r + 1).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M055` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows after the loop does not imply that `ensures` | an invariant that carries the missing half through the loop (R1) |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny found no measure that shrinks on every pass | write the guard as a comparison, or add `decreases e` (R2) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values, or add the `requires` it needs (W1) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | a stronger invariant, or a step in the body |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `ISqrt`

Statement: return the largest `r` with `r * r <= n`, stated as
`r * r <= n` (r is small enough) and `n < (r + 1) * (r + 1)` (r + 1 is too big).

### The loop and its exit

**R1 · `while G invariant J`** changes the **goal list**: `J` before the first pass, `J` kept by
one pass (assuming `J` and `G`), and the code after the loop from `J` and **not** `G`. `G` may be
any boolean expression, a product included. So a postcondition of the form
`lower <= n < upper` splits in two: the invariant gives one half, the false guard the other.
Without `J`, the verifier forgets what the loop body changes about `p` (it keeps only simple
facts such as `p`'s type and bounds it infers by itself), so the relation `p <= n` is lost, and the
false guard is all it has afterwards. Placeholders: `n: nat` with `n >= 1`, `p`
the largest power of two with `p <= n < 2 * p`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant p <= n` | ✗ postcondition `ensures p <= n < 2 * p` |
| probe `assert 2 * p <= n;` | ✓ known |
| probe `assert !(2 * p <= n);` | ✗ unknown |
| probe `assert n < 2 * p;` | ✓ known |

Inside the body the guard is known (first probe) and its negation is not (second probe: it is in
fact false there); after the loop the negation is known (third probe).

### Termination

**R2 · `decreases e`** on a loop changes the **goal list**: every pass must make `e` smaller, and
`e` must not go below 0 while the loop runs. For a guard that is a comparison, `A <= B` or
`A < B`, Dafny guesses `e = B - A` by itself: for R1's guard `2 * p <= n` it guesses `n - 2 * p`,
and for the exercise's guard it guesses `n - (r + 1) * (r + 1)`. For a guard in any other form, such
as a negation `!(n < 2 * p)`, it guesses nothing, and you write `e` yourself. Placeholders: as R1.

| Experiment | Verifier |
|---|---|
| off R2 `decreases n - p` | ✗ termination `while !(n < 2 * p)` |
| probe `assert p >= 1;` | ✓ known |
| probe `assert n - 2 * p < n - p;` | ✓ known |

The second probe is the termination goal of one pass: the measure after `p := 2 * p` is below the
measure before. It needs `p >= 1` (with `p = 0` both sides are `n`), and no invariant states that.
Dafny infers simple bounds of loop variables by itself: from `p := 1` and `p := 2 * p` it knows
`p >= 1` at every pass (first probe). Do not rely on this for anything beyond such bounds; a fact
like `p <= n` must be an invariant (R1).

### Worked combination (the stretch)

**W1 · R1 + R2:** the quotient `q = floor(n / d)` (for `d >= 1`) by **bisection**, in O(log n)
passes. A window `lo < hi` holds the answer: `d * lo <= n` (lo is small enough) and `n < d * hi`
(hi is too big). It starts as `[0, n + 1)`; `n < d * (n + 1)` needs `d >= 1`. While the window
has more than one candidate (`lo + 1 < hi`), test the midpoint and keep the half that still holds
the answer. Dafny's guess for the guard `lo + 1 < hi` is `hi - (lo + 1)`, which shrinks (R2).
After the loop `lo + 1 >= hi` and `lo < hi`, so `hi == lo + 1` and `lo` is the answer (R1).
`lo` and `hi` are declared `nat`, so `q := lo` meets `q`'s type. The midpoint may fall on
either side of the answer (`d * mid <= n` is unknown); the `if` tests it and keeps the right half.

| Experiment | Verifier |
|---|---|
| off W1 `requires d >= 1` | ✗ invariant on entry `invariant n < d * hi` |
| probe `assert n < d * hi;` | ✓ known |
| off W1 `invariant d * lo <= n` | ✗ postcondition `ensures d * q <= n < d * (q + 1)` |
| off W1 `invariant n < d * hi` | ✗ postcondition `ensures d * q <= n < d * (q + 1)` |
| probe `assert lo < mid < hi;` | ✓ known |
| probe `assert d * mid <= n;` | ✗ unknown |
| probe `assert hi == lo + 1;` | ✓ known |

The exercise's stretch is W1 with squares in place of multiples of `d`: the window invariants
compare `lo * lo` and `hi * hi` with `n`.

## Traps

- **Each half of the postcondition has its own source.** The false guard gives the upper half
  only after the loop; the lower half must be an invariant. Without the invariant: "a postcondition
  could not be proved on this return path" (R1).
- **Write the guard as a comparison.** `while !(n < (r + 1) * (r + 1))` means the same, but Dafny
  then guesses no measure: "cannot prove termination; try supplying a decreases clause for the
  loop" (R2). `decreases n - r * r` repairs it.
- **Step to the NEXT square.** A guard on `(r + 1) * (r + 1)` keeps `r * r <= n` true at every
  step, so the loop exits exactly at the answer. A guard on `r * r <= n` overshoots by one and needs
  a correction after the loop.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop whose exit gives half of the postcondition | `while G invariant J { … }`: after it, `J && !G` | R1 |
| the half the guard cannot give | `invariant` with the loop's variables | R1 |
| a guard that is a product | `while (x + 1) * (x + 1) <= n` (any boolean expression) | R1 |
| termination for a comparison guard `A <= B` | nothing: Dafny guesses `decreases B - A` | R2 |
| termination for any other guard | `decreases e` (e shrinks every pass, stays >= 0) | R2 |
| an O(log n) search for the largest x with P(x) | window `lo < hi`, `P(lo)`, `!P(hi)`, `mid := (lo + hi) / 2` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
