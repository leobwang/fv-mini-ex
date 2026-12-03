# E036 · Mean of two: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny methods with `ensures`, `int` arithmetic, assignments, and a `function` whose
body is one expression. **New here:** the type `real` and its literals, `/` on reals, converting
`int` to `real` with `as real`, and rounding a `real` down to an `int` with `.Floor`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E036` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures`. A chained `a <= b < c` is two goals and can give this error twice | fix the value assigned (or returned) |
| type of right argument to / (int) must agree with the result type (real) | an `int` literal such as `2` inside a `real` expression; this is a type error, so nothing is verified | write the literal with a decimal point: `2.0` (R1) |
| RHS (of type int) not assignable to LHS (of type real), or incorrect argument type … (expected real, found int) | an `int` where a `real` is needed | `n as real` (R2) |
| RHS (of type real) not assignable to LHS (of type int) | a `real` where an `int` is needed | `.Floor` (R3) |
| possible division by zero | `x / d` with `d != 0.0` not known there | a `requires d != 0.0`, or an `if` that checks it (R1) |
| the real-based number must be an integer (if you want truncation, apply .Floor to the real-based number) | `r as int` with `r` not known to be a whole number. Dafny says truncation, but `.Floor` rounds down: `(-2.5).Floor == -3` | `.Floor` (R3) |
| Verification out of resource (FloorMean) | the verifier gave up on that method within its budget; this is not a proof that something is false. On FloorMean, `… as int` makes it try to prove that the mean is a whole number, which is false for odd `x + y` | `.Floor` instead of `as int` (R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Mean`

Statement: a function `Mean(a, b)` on reals whose result lies as far above `a` as `b` lies above
it: `Mean(a, b) - a == b - Mean(a, b)`.

### Real numbers and division

**R1 · `x / d` on reals** changes the **goal**: `d != 0.0` must be known there, or the error is
"possible division by zero". After `r := x / 4.0;` it changes the **context**: the verifier knows
`r == x / 4.0`, and linear facts such as `r * 4.0 == x` follow by themselves. A real literal needs a
decimal point: `4.0`, `0.5`, `0.0`. `4` is an `int`, and Dafny never mixes the two: `x / 4` is the
type error "type of right argument to / (int) must agree with the result type (real)". Reals are
exact mathematical numbers, not floats: `0.1 + 0.2 == 0.3` holds, and `1.0 / 3.0 * 3.0 == 1.0`.
Placeholders: `x: real`, `d: real`, the result `r` (starts as `x`), `ensures 4.0 * r == x`.

| Experiment | Verifier |
|---|---|
| probe `assert 0.1 + 0.2 == 0.3;` | ✓ known |
| probe `assert 1.0 / 3.0 * 3.0 == 1.0;` | ✓ known |
| probe `r := x / d;` | ✗ unknown: "possible division by zero" |
| off R1 `r := x / 4.0;` | ✗ postcondition `ensures 4.0 * r == x` |
| probe `assert r * 4.0 == x;` | ✓ known |

The probe `r := x / d;` fails with "possible division by zero": nothing says `d != 0.0`. Dividing by
a nonzero literal, as in the step, needs nothing.

## Part 2 · `FloorMean`

Statement: given ints `x` and `y`, return the int `f` with `f <= Mean(x, y) < f + 1`, the mean
rounded down. The `ensures` compares in `real`, so `f` and `x`, `y` appear there as `… as real`.

### From int to real

**R2 · `n as real`** changes the **context**: the verifier knows it is the same number as `n`, and
that `as real` agrees with `+` and with comparisons (`(n + 1) as real == n as real + 1.0`). Without
it, `r := n;` is the type error "RHS (of type int) not assignable to LHS (of type real)", and passing
an `int` to a `real` parameter is "incorrect argument type … (expected real, found int)". Convert
**before** dividing: `(n / 2) as real` divides as ints first (`7 / 2 == 3`) and then converts, so it
is not `n as real / 2.0`. Placeholders: `n: int`, the result `r: real` (starts as `0.0`),
`ensures n as real < r < n as real + 1.0`.

| Experiment | Verifier |
|---|---|
| probe `assert (7 / 2) as real == 3.0;` | ✓ known |
| probe `assert (n / 2) as real == n as real / 2.0;` | ✗ unknown |
| probe `assert (n + 1) as real == n as real + 1.0;` | ✓ known |
| off R2 `r := n as real + 0.5;` | ✗ postcondition `ensures n as real < r < n as real + 1.0` |

Without the step the error appears twice on the same `ensures`, once for each `<`.

### From real back to int

**R3 · `r.Floor`** changes the **context**: for every real `r` the verifier knows
`r.Floor as real <= r < r.Floor as real + 1.0`, so `r.Floor` is the largest `int` that is `<= r`;
this is exactly the shape of FloorMean's `ensures`. It rounds **down**, also for negatives:
`(-2.5).Floor == -3`. The other way back, `r as int`, changes the **goal**: "`r` is a whole number"
must be proved ("the real-based number must be an integer"), and `c := r;` is the type error "RHS
(of type real) not assignable to LHS (of type int)". The guide uses Floor to compute the ceiling:
round `-r` down, then negate. Placeholders: `r: real`, the result `c: int` (starts as `0`),
`ensures r <= c as real < r + 1.0`.

| Experiment | Verifier |
|---|---|
| probe `assert (-2.5).Floor == -3;` | ✓ known |
| probe `assert (-2.5).Floor == -2;` | ✗ unknown |
| probe `assert r.Floor as real <= r < r.Floor as real + 1.0;` | ✓ known |
| probe `c := r as int;` | ✗ unknown: "the real-based number must be an integer" |
| off R3 `c := -((-r).Floor);` | ✗ postcondition `ensures r <= c as real < r + 1.0` |

The probe `c := r as int;` fails with "the real-based number must be an integer": `r` may be `2.5`.
Without the step the postcondition error appears twice, once for each comparison.

### Worked combinations

**W1 · R2 + R1 + R3:** a third of an int, rounded down. The guide's own function
`Third(t: real): real` is `t / 3.0`. The order matters: convert the int with `as real` (R2), apply
the function on reals (it divides by `3.0`, R1), and only then round down with `.Floor` (R3).
Placeholders: `n: int`, `var t := Third(n as real);`, the result `q: int` (starts as `0`),
`ensures q as real <= Third(n as real) < q as real + 1.0`.

| Experiment | Verifier |
|---|---|
| probe `assert t * 3.0 == n as real;` | ✓ known |
| probe `assert Third((n / 3) as real) == t;` | ✗ unknown |
| off W1 `q := t.Floor;` | ✗ postcondition `ensures q as real <= Third(n as real) < q as real + 1.0` · ✗ postcondition `ensures q as real <= Third(n as real) < q as real + 1.0` |
| probe `assert q == n / 3;` | ✓ known |

Dividing as ints first loses the remainder, so `Third((n / 3) as real)` is not `t`. Without the step
the postcondition error appears twice, once for each comparison. After it, the verifier also knows
that the result agrees with int division by the positive constant 3.

FloorMean has the same shape: convert both ints (R2), call `Mean` (R1), round the result down (R3).

## Traps

- **`2` is an `int`, `2.0` is a `real`.** Dafny does not convert literals: `(a + b) / 2` is a type
  error, and a type error stops the verifier from checking anything in the file.
- **Convert first, then divide.** `((x + y) / 2) as real` divides as ints; `(x + y) as real / 2.0`
  (or `Mean(x as real, y as real)`) divides as reals.
- **`as int` is not rounding.** On a real it demands a proof that the real is a whole number. On
  FloorMean the verifier tries and runs out of resources. Use `.Floor`.
- **`.Floor` rounds down, not toward zero:** `(-2.5).Floor == -3`. That is what the `ensures` asks for.
- **Int division also rounds down here.** `f := (x + y) / 2;` verifies too: Dafny's `/` on ints
  rounds down when the divisor is positive. The exercise asks for the route through `Mean` and reals.
- **A chained comparison is two goals.** `a <= b < c` means `a <= b && b < c`, and each half can fail
  on its own (two errors on one line).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a real constant | `2.0`, `0.5`, `0.0` (always a decimal point) | R1 |
| divide reals | `x / 2.0` (the divisor must be known nonzero) | R1 |
| an int as a real | `n as real` | R2 |
| a real rounded down to an int | `r.Floor` | R3 |
| what Floor guarantees | `r.Floor as real <= r < r.Floor as real + 1.0` | R3 |
| the ceiling of a real | `-((-r).Floor)` | R3 |
| an int through a real function, rounded down | `F(n as real).Floor` (convert first, round last) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
