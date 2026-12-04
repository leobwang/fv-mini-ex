# E090 · C-style truncated division: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `if`, several out-parameters and the
simultaneous assignment `q, r := e1, e2;` (E022). **New here:** Dafny's Euclidean `/` and `%`
and how they differ from C's truncating ones, shifting a quotient–remainder pair by one divisor,
and a conditional fix-up with an `if` that has no `else`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E090` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on some path through the method, what the verifier knows at the end does not imply that `ensures` | find the inputs on that path where it is false, and fix the result there (R3) |
| out-parameter 'r', which is subject to definite-assignment rules, might be uninitialized at this return point | some path reaches the end without assigning `r` | assign every out-parameter on every path (one simultaneous assignment at the start) |
| assertion might not hold | the asserted fact is not known there (or is false) | the step that would supply it |
| possible division by zero | the divisor of a `/` or `%` is not known to be nonzero | a `requires m > 0` (R1) |

---

## Part 1 · `CDivMod`

Statement: for `m > 0`, return the quotient `q` and remainder `r` of `a` divided by `m` as C, Java
and Rust compute them. The quotient is rounded toward zero (truncated), so the remainder
`r == a - q * m` takes the sign of `a`: the third and fourth `ensures` say `r >= 0` when `a >= 0`
and `r <= 0` when `a < 0`, and `-m < r < m` bounds its size. Together the four `ensures` fix `q`
and `r` uniquely. Dafny's own `a / m` rounds down instead, and `a % m` is never negative.

| `a`, `m` | Dafny `a / m`, `a % m` (Euclidean) | C `a / m`, `a % m` (truncated) |
|---|---|---|
| `7, 3` | `2, 1` | `2, 1` |
| `-7, 3` | `-3, 2` | `-2, -1` |
| `-6, 3` | `-2, 0` | `-2, 0` |

### Dafny's division

**R1 · `x / d` and `x % d` with `d > 0`** change the **context**. Dafny's division is Euclidean:
with no step, and for a symbolic `d > 0`, the verifier knows `x == (x / d) * d + x % d` and
`0 <= x % d < d`, also for negative `x`. So `x / d` rounds down (toward minus infinity), not toward
zero, and the literal facts `-7 / 3 == -3` and `-7 % 3 == 2` are known. `d != 0` is all that `/`
and `%` need to be defined; the range `0 .. d - 1` needs `d > 0` (for `d < 0` the range is
`0 .. -d - 1`). Placeholders: `x: int`, the divisor `d: int` (`m` in the exercise).

| Experiment | Verifier |
|---|---|
| off R1 `requires d > 0` | ✗ postcondition `ensures 0 <= x % d < d` |
| probe `assert -7 / 3 == -3;` | ✓ known |
| probe `assert -7 % 3 == 2;` | ✓ known |
| probe `assert -7 / 3 == -2;` | ✗ unknown |
| probe `assert -7 % 3 == -1;` | ✗ unknown |
| probe `assert x == (x / d) * d + x % d;` | ✓ known |

The two failing probes are C's answers: they are false in Dafny.

### Moving the remainder to another range

**R2 · `q, r := q - 1, r + d;`** (shifting the pair by one `d`) changes the **context**: `q` and `r`
change together, and `x == q * d + r` still holds afterwards. The verifier does the arithmetic,
`(q - 1) * d + (r + d) == q * d + r`, by itself, with no step. The shift the other way,
`q, r := q + 1, r - d;`, works the same. Each shift moves the remainder's range by `d`: here from
`0 .. d - 1` to `d .. 2d - 1`. Placeholders: `x: int`, `d: int` with `d > 0`.

| Experiment | Verifier |
|---|---|
| off R2 `q, r := q - 1, r + d;` | ✗ postcondition `ensures d <= r < 2 * d` |
| probe `assert x == q * d + r;` | ✓ known |
| probe `assert r == x % d;` | ✗ unknown |

### Fixing up only some inputs

**R3 · `if c { … }` with no `else`** changes the **context**: `c` is known inside the block, `!c` on
the path that skips it, and every `ensures` is checked on both paths. After the `if`, only what
holds on both paths is known. A conditional shift (R2 inside the `if`) changes the result only for
the inputs where the guard holds, so the guard must be true exactly where the shift is needed and
false where the unshifted result is already right. Here the target is the balanced range
`-d < 2 * r <= d`: only a remainder above `d / 2` is shifted down. Placeholders: `x: int`,
`d: int` with `d > 0`.

| Experiment | Verifier |
|---|---|
| off R3 `if 2 * r > d { q, r := q + 1, r - d; }` | ✗ postcondition `ensures -d < 2 * r <= d` |
| probe `assert 2 * r > d;` | ✗ unknown |
| probe `assert r == x - q * d;` | ✓ known |
| probe `if 2 * r == d { q, r := q + 1, r - d; }` | ✗ postcondition `ensures -d < 2 * r <= d` |

The first probe fails after the `if`: the guard is known only inside the block, and the path that
skipped it knows the opposite. The equation (second probe) holds on both paths, so it is known.
The last probe shifts a remainder that is already in range (`2 * r == d`, possible for even `d`):
the shift pushes it out, to `2 * r == -d`. A guard that is true on too many inputs breaks the
`ensures` just as a missing shift does.

The exercise combines the three: start from Dafny's pair (R1), and shift it (R2) under a guard
(R3) that holds exactly where Dafny's remainder has the wrong sign for C.

## Traps

- **Dafny's `%` is not C's.** `-7 % 3 == 2` in Dafny, `-1` in C, Java and Rust. Code ported from
  those languages changes meaning for a negative left operand; Dafny's `/` rounds down, theirs
  toward zero. For a positive left operand they agree.
- **Do not shift when the remainder is already 0.** For `a = -6`, `m = 3` Dafny gives `r == 0`,
  which is also C's answer. Shifting it gives `r == -3`, and `ensures -m < r < m` fails. The guard
  needs `r != 0` (or `r > 0`) as well as `a < 0`.
- **A positive divisor in every `requires`.** With only `m != 0`, `a % m` is defined but its range
  is `0 .. |m| - 1`, so a bound `r < m` fails for negative `m` (R1). This topic always requires
  `m > 0`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Here, though, the postcondition errors are real: try a negative `a` with a nonzero and a
  zero Dafny remainder.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| quotient and remainder, rounding down | `q, r := x / m, x % m;` with `requires m > 0` | R1 |
| what Dafny knows about them | `x == (x / m) * m + x % m` and `0 <= x % m < m`, no step | R1 |
| move the remainder up by `m` | `q, r := q - 1, r + m;` (the equation is kept) | R2 |
| move the remainder down by `m` | `q, r := q + 1, r - m;` (the equation is kept) | R2 |
| change the result for some inputs only | `if c { q, r := q + 1, r - m; }`, `c` true exactly there | R3 |
| truncate toward zero (C, Java, Rust) | Dafny's pair, shifted down when `x < 0` and `r != 0` | R1–R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
