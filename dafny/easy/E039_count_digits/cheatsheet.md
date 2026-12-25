# E039 · Count digits: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, `nat`,
recursive functions. **New here:** integer division `/` and remainder `%` as "drop the last digit"
and "the last digit", and the "done + remaining = total" invariant for a spec function that
recurses on the remaining input.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E039` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows after the loop (invariant + negated guard) does not imply that `ensures` | an invariant that links the loop's variables to the spec function |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values, or the constant in the invariant |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | update every variable the invariant mentions, or fix the guard |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny's guessed measure does not shrink on every pass | make progress in the body (`m := m / 10;`), or write `decreases e` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `CountDigits`

Statement: return `d`, the number of decimal digits of `n` (`0` has one digit), computed by a loop,
and prove it equals the recursive `NumDigits(n)`.

### Dropping a digit

**R1 · `m := m / 10;`** on a `nat` changes the **context**: afterwards `m` is the old `m` divided
by 10 and rounded **down**, so its last decimal digit is dropped; `m % 10` is that digit. For
`m >= 10` the verifier knows `m / 10 < m`, so a loop that divides on every pass ends: Dafny guesses
the termination measure from the guard, and no `decreases` is needed. Without the division the
loop makes no progress. Placeholders: `n: nat`, the result `m`, the guard `m >= 10`.

| Experiment | Verifier |
|---|---|
| probe `assert m / 10 < m;` | ✓ known |
| probe `assert 10 * (m / 10) + m % 10 == m;` | ✓ known |
| probe `assert (m / 10) * 10 == m;` | ✗ unknown |
| off R1 `m := m / 10;` | ✗ termination `while m >= 10` |

The third probe fails because `/` rounds down: `(m / 10) * 10` loses the last digit `m % 10`.

### The loop invariant

**R2 · `invariant done + F(m) == F(n)`** ("work done so far + work left = total") changes the
**goal list**. It is the usual invariant when the spec function `F` recurses on the **remaining**
input `m` (here `Tri` on `m - 1`; in the exercise `NumDigits` on `m / 10`): one pass moves one unit
of work from `F(m)` into the accumulator. In the body the verifier unfolds `F(m)` one level by
itself. After the loop the negated guard makes `F(m)` the base case, and the invariant becomes the
postcondition. Placeholders: `n: nat`, the accumulator `s`, `Tri(n) = n + (n - 1) + … + 1`, the
remaining input `m: nat` counting down from `n`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant s + Tri(m) == Tri(n)` | ✗ postcondition `ensures s == Tri(n)` |
| probe `assert Tri(m) == m + Tri(m - 1);` | ✓ known |
| probe `assert Tri(m) == 0;` | ✓ known |

The first probe, at the start of the body, is the one-level unfolding the verifier does by itself.
The second, after the loop, is the base case: there `m == 0`.

### Worked combinations

**W1 · R1 + R2:** sum the decimal digits of `n`. Each pass adds the last digit `m % 10` to `s` and
drops it from `m` (R1). The invariant: the digits added so far plus the digit sum of what is left
is the digit sum of `n` (R2). The loop stops at `m == 0`, where `DigitSum(m)` is `0`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant s + DigitSum(m) == DigitSum(n)` | ✗ postcondition `ensures s == DigitSum(n)` |
| probe `assert DigitSum(m) == 0;` | ✓ known |

The exercise has the same shape as W1 with two changes: each pass counts a digit instead of adding
it, and the loop stops at `m < 10`, where the base case `NumDigits(m)` is `1`, not `0`. Choose the
start value of `d` and the constant in the invariant to match.

## Traps

- **`NumDigits` is ghost** (for the specification only). `d := NumDigits(n);` is rejected before
  verification: "a call to a ghost function is allowed only in specification contexts". The
  `ensures` and the invariants may use it.
- **The base case is 1, not 0.** `NumDigits(m)` is `1` for every `m < 10`, including `0`. With the
  guard `m >= 10` the loop stops while one digit is left. An invariant with the wrong constant, or a
  wrong start value of `d`, gives "this loop invariant could not be proved on entry".
- **The guard must match the base case.** `while m > 0` runs one pass too many for `NumDigits`:
  `NumDigits(m / 10)` is still `1` for `m < 10`, and the invariant is "not maintained".
- **Update both variables.** Without `d := d + 1;` the invariant is "not maintained"; without
  `m := m / 10;` Dafny "cannot prove termination".
- **`/` rounds down** for `m >= 0` (R1): `m / 10` drops the last digit, it is not a real division.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| drop the last decimal digit | `m := m / 10;` (rounds down) | R1 |
| the last decimal digit | `m % 10` | R1 |
| a loop that ends by dividing | `while m >= 10 { …; m := m / 10; }` (no `decreases` needed) | R1 |
| invariant for a spec that recurses on the remaining input | `invariant done + F(m) == F(n) + c` | R2 |
| the constant `c` | make the invariant true at the start (`m == n`) | R2 |
| what holds after the loop | invariant + negated guard: `F(m)` is the base case | R2, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
