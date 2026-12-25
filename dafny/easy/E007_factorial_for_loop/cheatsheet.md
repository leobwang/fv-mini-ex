# E007 · Factorial by for-loop: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `ensures`, `while` loops with `invariant`, and recursive
functions such as `Fact(n) = n * Fact(n - 1)` with `Fact(0) = 1`, or the guide's
`Pow2(k) = 2 * Pow2(k - 1)` with `Pow2(0) = 1`. **New here:** the `for` loop
(`for i := lo to hi`), its bounds, and an invariant that follows a recursive function.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E007` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows after the loop does not imply that `ensures` | an invariant that, at `i = hi`, gives the `ensures` |
| this loop invariant could not be proved on entry | the invariant is false at `i = lo`, before the first pass | fix the start value, or the invariant at `i = lo` |
| this invariant could not be proved to be maintained by the loop | invariant at `i`, then one pass of the body, do not give the invariant at `i + 1` | fix the body, or the invariant's argument (off by one?) |
| lower bound must not exceed upper bound | `for i := lo to hi` needs `lo <= hi`, and the verifier cannot show it | choose bounds with `lo <= hi` always (e.g. `n + 1` rather than `n` when `n` may be 0) |
| LHS of assignment must denote a mutable variable | the body assigns the loop index `i` | use a separate variable, or a `while` loop |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `ComputeFact`

Statement: return `f` equal to `Fact(n) = 1 · 2 · … · n` (and `Fact(0) = 1`), computed with a `for`
loop.

### The loop and its bounds

**R1 · `for i := lo to hi` with `invariant J`** changes the **goal list**. `i` takes
`lo, lo + 1, …, hi - 1`: `hi` is excluded. The verifier knows `lo <= i < hi` in the body and
`lo <= i <= hi` at the loop head by itself. It proves `J` at `i = lo`, proves that one pass keeps `J`
(from `i` to `i + 1`), and proves the code after the loop from `J` at `i = hi`. Compared with a
`while` loop you write no counter update, no bound invariant and no `decreases`; the body cannot
assign `i`, and `i` exists only inside the loop. `for i := hi downto lo` runs the other way
(`hi - 1` down to `lo`; see E044). With `lo = 1`, the number of passes already done at the loop head
is `i - 1`. Placeholders: `n: nat`, the counter `c`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant c == i - 1` | ✗ postcondition `ensures c == n` |
| probe `invariant c == i` | ✗ invariant on entry `invariant c == i` |
| probe `invariant i <= n + 1` | ✓ known |
| probe `assert 1 <= i <= n;` | ✓ known |

`invariant c == i` is false at `i = 1`, where `c` is still `0`. The bound `i <= n + 1` at the loop
head is known without being written: that is the bound invariant a `while` loop needs and a `for`
loop supplies.

### An invariant that follows a recursive function

**R2 · `invariant p == Pow2(i)`** changes the **goal list** as R1 does, with a recursive function in
`J`. One pass must turn `p == Pow2(i)` into `2 * p == Pow2(i + 1)`. The verifier unfolds
`Pow2(i + 1)` to `2 * Pow2(i)` by itself (`i + 1` is not `0`), so the body needs no extra step. The
start value must make `J` true at `i = lo`: `p := 1`, since `Pow2(0)` is `1`. Placeholders:
`n: nat`, `Pow2(k) = 2 * Pow2(k - 1)` with `Pow2(0) = 1`.

| Experiment | Verifier |
|---|---|
| probe `p := 0;` | ✗ invariant on entry `invariant p == Pow2(i)` |
| off R2 `invariant p == Pow2(i)` | ✗ postcondition `ensures p == Pow2(n)` |
| probe `assert Pow2(i + 1) == 2 * Pow2(i);` | ✓ known |

The exercise combines the two: R1's loop with `lo = 1` (so "done" is shifted by one, as in
`c == i - 1`), and R2's invariant that follows the recursive function, with `Fact` for `Pow2`.

## Traps

- **`Fact` is ghost** (for the specification only). `f := Fact(n);` is rejected before verification:
  "a call to a ghost function is allowed only in specification contexts". The `ensures` and the
  invariants may use it.
- **`hi` is excluded.** `for i := 1 to n` stops at `n - 1`. It also fails with "lower bound must not
  exceed upper bound" when `n` may be `0`.
- **Start value.** The product of no numbers is `1`: `f := 0` gives "this loop invariant could not be
  proved on entry".
- **Off by one in the invariant.** With `lo = 1`, `f == Fact(i)` claims one factor too many at the
  loop head: "this invariant could not be proved to be maintained by the loop".
- **The body cannot assign `i`** ("LHS of assignment must denote a mutable variable"), and after the
  loop `i` is gone. Facts about the end are the invariants at `i = hi`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop over `lo … hi - 1` | `for i := lo to hi invariant … { … }` | R1 |
| a loop over `1 … n` | `for i := 1 to n + 1` | R1 |
| a loop downward over `hi - 1 … lo` | `for i := hi downto lo { … }` (E044) | |
| what was done before pass `i` | an invariant in terms of `i` (`i - 1` when `lo = 1`) | R1 |
| a loop that builds a recursive function's value | `invariant p == F(i)`; `F` unfolds one level by itself | R2 |
| the right start value | the value of `F` at the first index (`Pow2(0) = 1`) | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
