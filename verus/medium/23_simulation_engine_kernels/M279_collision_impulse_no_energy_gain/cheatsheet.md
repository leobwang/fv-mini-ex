# M279 · Collision impulse never creates energy: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is the function or functions **rn_…** there
(**Wn**: **wn_…**). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `i64`, `spec fn`, `proof fn`, `assert`,
arithmetic in spec code on `int`. **New here:** products of variables with `by (nonlinear_arith)`;
`i128` intermediates; division by a variable and the lemmas of `vstd::arithmetic::div_mod`; cancelling
a factor; proving a long identity in stages; a lemma called in one case only.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M279` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow | an exec `+`, `-` or `*` may leave its type's range | bound the product (R1), or multiply in `i128` (R2) |
| requires not satisfied | a fact listed after `by (nonlinear_arith) requires` is not known at that point | prove that fact on a line before (W1) |
| assertion failed, on a `by (nonlinear_arith)` assert | the assert does not follow from its own `requires`, or the solver did not find the proof | add the missing fact to `requires` (R1), or take a smaller step (R5) |
| Resource limit (rlimit) exceeded, or no message for minutes | the solver gave up, or is still multiplying out | stop the run and split the step (R5) |
| precondition not satisfied, at a lemma call | a `requires` of the called lemma is not known at the call | for a div_mod lemma: the divisor is not known to be positive (R1); or the call belongs in an `if` (R8) |
| precondition not satisfied, at an exec `/` | the divisor is not known to be nonzero (for signed types the case `MIN / -1` must be excluded too) | bound the divisor: `0 < …` (R1) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | add the step that links the clause to the known facts |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` parts only |

In the trees Verus writes a parameter `x` as `old(x)`, `e as i128` as `clip(i128, e)`, unnamed values as
`tmp%`, and literals in decimal.

---

## Part 1 · `impulse_bounds`

Statement: when the bodies approach (`d = m2 * p1 - m1 * p2 > 0`), the impulse
`J = ((ed + en) * d) / (ed * (m1 + m2))` satisfies `0 <= J` and `(m1 + m2) * J <= 2 * d`. `/` rounds
down. The bound says that J is at most the impulse of a perfect bounce (`en == ed`).

The guide's object is a sensor reading `x` with a gain `g / h`, where `0 <= g <= h`. `scaled(x, g, h)` is
`(g * x) / h`, rounded down.

### Products of two variables

**R1 · `assert(F) by (nonlinear_arith) requires A;`** changes the **context**: `F` is known afterwards.
The verifier's default solver does not multiply bounds. It does know that a product of two factors
`>= 0` is `>= 0`, but not that a product of two positive factors is positive. This assert calls a solver
that reasons about products, and it sees **only `A`**: neither the function's `requires` nor earlier
asserts. Placeholders: `n: i64` in `0 ..= 1000`, `x: i64` in `-5000 ..= 5000`.

| Experiment | Verifier |
|---|---|
| probe `assert(-5_000_000 <= n * x <= 5_000_000);` | ✗ unknown |
| probe `assert(-5_000_000 <= n * x <= 5_000_000) by (nonlinear_arith);` | ✗ unknown |
| off R1 `assert(-5_000_000 <= n * x <= 5_000_000) by (nonlinear_arith) requires 0 <= n <= 1000, -5000 <= x <= 5000;` | ✗ overflow `n * x` · ✘ `n * x < 9223372036854775808` |

### Dividing by a variable

**R3 · `lemma_fundamental_div_mod(n, q);`** changes the **context**: `n == q * (n / q) + n % q`. For a
divisor written as a number the verifier knows this by itself. For a variable `q > 0` it knows
`0 <= n % q < q`, but nothing links the quotient back to `n`. With the lemma, `q * (n / q) <= n`
follows. The lemma requires `q != 0`. Placeholders: `n q: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(0 <= n % q);` | ✓ known |
| off R3 `lemma_fundamental_div_mod(n, q);` | ✗ postcondition `q * (n / q) <= n` |

**R4 · cancelling a positive factor** changes the **context**: from `c * a <= c * b` and `c >= 1` to
`a <= b`. To the default solver `c * a` and `c * b` are two unrelated numbers. Placeholders:
`a b c: int`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(a <= b) by (nonlinear_arith) requires c * a <= c * b, c >= 1;` | ✗ postcondition `a <= b` |

### Worked combination

**W1 · R1 + R3 + R4:** a gain of at most 1 does not make a positive reading larger. The chain is
`h * q <= g * x <= h * x`, with `q` the quotient, and then `h` cancels. Placeholders: `x > 0`,
`0 <= g <= h`, `h >= 1`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(0 <= g * x <= h * x) by (nonlinear_arith) requires 0 <= g <= h, x > 0;` | ✗ assertion `assert(h * q <= h * x);` |
| off W1 `lemma_fundamental_div_mod(g * x, h);` | ✗ assertion `assert(h * q <= h * x);` |
| off W1 `assert(q <= x) by (nonlinear_arith) requires h * q <= h * x, h >= 1;` | ✗ postcondition `scaled(x, g, h) <= x` |

The guide states `h * q <= h * x` on a line of its own, so the error points there. Without that line it is
"requires not satisfied", in the assert that cancels `h`. In the exercise the divisor is itself a product,
`ed * (m1 + m2)`. So it needs an assert that it is positive (R1), and only one of its two factors cancels.

---

## Part 2 · `small_impulse_no_gain`

Statement: for any `j >= 0` with `(m1 + m2) * j <= 2 * d`, moving `j` from `p1` to `p2` does not increase
`ke2 = p1^2 * m2 + p2^2 * m1`. The change is `j * ((m1 + m2) * j - 2 * d)`, a factor `>= 0` times a
factor `<= 0`. The rounding of J plays no role here: only the bound counts.

### Long identities

**R5 · splitting an identity** changes the **goal list**: several small goals instead of a large one. The
nonlinear solver multiplies out by trial, so the work grows fast with the number of terms, and the time
becomes unpredictable. Measured on the identity of this entry: in one step it passes in `guide.rs` after 20
to 45 seconds, but in a file of its own it was still running after nine minutes. In two steps it takes under
a second. The exercise's identity is larger and does not pass in one step (see Traps). Afterwards the verifier puts them together by itself, as long
as the same subterm is written in the same way. Placeholders: a base with the sides `a b: int` that both
grow by `h`, and two heights `c d`.

| Experiment | Verifier |
|---|---|
| probe `assert((a + h) * (b + h) == a * b + h * (a + b + h));` | ✗ unknown |
| off R5 `assert((a + h) * (b + h) == a * b + h * (a + b + h)) by (nonlinear_arith);` | ✗ postcondition `(a + h) * (b + h) * (c + d) == a * b * c + a * b * d + h * ((a + b + h) * (c + d))` |
| off R5 `assert((a * b + h * (a + b + h)) * (c + d) == a * b * c + a * b * d + h * ((a + b + h) * (c + d))) by (nonlinear_arith);` | ✗ postcondition `(a + h) * (b + h) * (c + d) == a * b * c + a * b * d + h * ((a + b + h) * (c + d))` |

### The sign of a product

**R6 · a factor `>= 0` times a factor `<= 0`** changes the **context**: the product is `<= 0`. State it in
the form in which the products already appear. Here that is `h * a - h * b`, and not `h * (a - b)`,
because the default solver does not multiply out. Placeholders: `h >= 0`, `a <= b`.

| Experiment | Verifier |
|---|---|
| probe `assert(h * (a - b) <= 0);` | ✗ unknown |
| off R6 `assert(h * a - h * b <= 0) by (nonlinear_arith) requires h >= 0, a <= b;` | ✗ postcondition `h * a - h * b <= 0` |

### Worked combination

**W2 · R5 + R6:** a spring of stiffness `k`, stretched by `x`, has the energy `x * x * k` (times 2).
Relaxed by `h`, with `h <= 2 * x`, it has no more than before. First the identity "new == old + `h * (…)`",
then the sign of `h * (…)`. Placeholders: `x h k: int`, `k >= 0`, `0 <= h <= 2 * x`.

| Experiment | Verifier |
|---|---|
| off W2 `assert((x - h) * (x - h) * k == x * x * k + h * (k * (h - 2 * x))) by (nonlinear_arith);` | ✗ postcondition `stretch(x - h, k) <= stretch(x, k)` |
| probe `assert(stretch(x - h, k) - stretch(x, k) == h * (k * (h - 2 * x)));` | ✓ known |
| off W2 `assert(h * (k * (h - 2 * x)) <= 0) by (nonlinear_arith) requires 0 <= h <= 2 * x, k >= 0;` | ✗ postcondition `stretch(x - h, k) <= stretch(x, k)` |

The exercise has two squares, and one of them grows. So neither `j * (…)` has a sign of its own: only
their sum does.

---

## Part 3 · `equal_masses_swap`

Statement: with `m1 == m2 == m`, `en == ed` and `p1 > p2`, the impulse is exactly `p1 - p2`, so the bodies
exchange their momenta. This is the case in which the division has no remainder.

**R7 · `lemma_div_multiples_vanish(x, q);`** changes the **context**: `(q * x) / q == x`. It requires
`q > 0`. The numerator must be `q * x` with exactly this `q`. When it is written in another order, state the
regrouping first, by `nonlinear_arith`. Placeholders: `x a b: int`, `q = a * b`.

| Experiment | Verifier |
|---|---|
| off R7 `assert((a * x) * b == (a * b) * x) by (nonlinear_arith);` | ✗ postcondition `((a * x) * b) / (a * b) == x` |
| off R7 `lemma_div_multiples_vanish(x, a * b);` | ✗ postcondition `((a * x) * b) / (a * b) == x` |

---

## Part 4 · `resolve`

Statement: return the momenta `(p1 - J, p2 + J)`, computed in machine integers. The `ensures` clauses also
state the three physical facts: the same total momentum, no more kinetic energy, and the exchange for equal
masses with `en == ed`. With momenta up to `2^31`, and masses and `ed` up to `2^16`, `d` stays within
`2^48`, but the numerator can reach `2^65`.

### Products that do not fit in i64

**R2 · `a as i128 * b as i128`** changes the **goal**: the product must fit in `i128`, not in `i64`. A bound
from R1 is still needed; it may just be larger. Cast the factors, not the product. Exec `/` on signed
integers rounds toward zero, while spec `/` rounds down. The two agree when the numerator is `>= 0` and the
divisor is positive. Placeholders: `a b: i64` in `0 ..= 2^40`, a divisor `c >= 1`; in the second function
`n c: i128`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(0 <= a * b <= 0x100_0000_0000 * 0x100_0000_0000) by (nonlinear_arith) requires 0 <= a <= 0x100_0000_0000, 0 <= b <= 0x100_0000_0000;` | ✗ overflow `(a as i128 * b as i128) / c as i128` · ✘ `clip(i128, a) * clip(i128, b) < 170141183460469231731687303715884105728` |
| probe `let bad = a * b;` | ✗ overflow `let bad = a * b;` · ✘ `a * b < 9223372036854775808` |
| off R2 `n >= 0,` | ✗ postcondition `q == n as int / c as int` |

### A lemma for one case

**R8 · a lemma call inside `if c { … }`** changes the **context**: at the call, `c` is known, so a `requires`
that holds only in this case can be proved. After the block the verifier knows the lemma's `ensures` whenever
`c` holds. That is what a clause `c ==> …` needs. Placeholders: `x q: i64` with `q >= 0`; the case is
`q > 0`.

| Experiment | Verifier |
|---|---|
| probe `proof { lemma_div_multiples_vanish(x as int, q as int); }` | ✗ precondition `lemma_div_multiples_vanish(x as int, q as int);` |
| off R8 `lemma_div_multiples_vanish(x as int, q as int);` | ✗ postcondition `q > 0 ==> (q * x) / (q as int) == x` |

### Worked combination

**W3 · R1 + R2 + W1 in exec code:** subtract the scaled reading from `x`. The early return leaves `x > 0` for
the rest, which the lemma requires. The lemma then says `q <= x`, so the cast `q as i64` keeps the value and
the subtraction fits. Placeholders: `x: i64` within `±2^40`, `0 <= g <= h <= 2^40`, `h >= 1`.

| Experiment | Verifier |
|---|---|
| off W3 `assert(0 <= g * x <= 0x100_0000_0000 * 0x100_0000_0000) by (nonlinear_arith) requires 0 <= g <= 0x100_0000_0000, 0 < x <= 0x100_0000_0000;` | ✗ overflow `let q = (g as i128 * x as i128) / h as i128;` · ✘ `clip(i128, g) * clip(i128, x) < 170141183460469231731687303715884105728` |
| probe `assert(q <= x);` | ✗ unknown |
| off W3 `proof { w1_gain(x as int, g as int, h as int); }` | ✗ overflow `x - q as i64` · ✗ postcondition `x > 0 ==> r == x - scaled(x as int, g as int, h as int)` |

In the exercise the lemma bounds `(m1 + m2) * j` and not `j` itself, so one more small step leads to a bound
on `j`.

## Traps

- **A `by (nonlinear_arith)` assert sees only its own `requires`** (R1). Even `m1 >= 1` must be listed there.
- **`x > 0` and `y > 0` do not give `x * y > 0`** by default, although `>= 0` does work. The div_mod lemmas
  need a divisor that is known to be positive.
- **Names in a `nonlinear_arith` assert.** After `let d = closing(…);` the assert does not know what `d`
  stands for. Write `m2 * p1 - m1 * p2`, or add `d == m2 * p1 - m1 * p2` to its `requires`. The same holds
  for `let q = ed * s;` in `impulse_bounds`: without `q == ed * s` in the `requires`, even `q > 0` fails. A
  name is fine when the assert does not need its definition, such as `d` in a step that uses only `d > 0`.
- **The whole energy inequality at once** makes Verus run for a minute or two and then give up. The whole
  *identity* "change == `j * ((m1 + m2) * j - 2 * d)`" at once is worse: it ran for more than ten minutes
  with no message. If a save takes longer than a few seconds, stop it and split the step (R5).
- **One big assert does work for two of the lemmas.** `impulse_bounds` and `equal_masses_swap` each also
  close with a single `nonlinear_arith` assert that has the quotient written out in it. That is a valid
  solution, but it does not show why the bound holds, and the same attempt fails on
  `small_impulse_no_gain`. Do the stages at least once.
- **`(k * d) as i128` still multiplies in `i64`.** Cast the factors: `k as i128 * d as i128` (R2).
- **`equal_masses_swap` before the early return.** Its `ensures` is also what rules out `d <= 0` for equal
  masses with `p1 > p2`.
- **Exec `/` is the spec's `/` here only because `d > 0`** (R2). With a negative numerator exec code rounds
  toward zero.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a range for a product of variables | `assert(lo <= n * x <= hi) by (nonlinear_arith) requires 0 <= n <= N, -X <= x <= X;` | R1 |
| a positive product | `assert(a * b > 0) by (nonlinear_arith) requires a > 0, b > 0;` | R1 |
| a product too large for `i64` | `a as i128 * b as i128`, with a bound | R2 |
| exec `/` equal to spec `/` | numerator `>= 0`, divisor `> 0` | R2 |
| `q * (n / q) <= n` | `lemma_fundamental_div_mod(n, q);` | R3 |
| cancel `c` in `c * a <= c * b` | `assert(a <= b) by (nonlinear_arith) requires c * a <= c * b, c >= 1;` | R4 |
| a long identity | one `nonlinear_arith` assert per factor or per square | R5 |
| "it does not grow" | new == old + `h * (…)`, then `h * (…) <= 0` | R6, W2 |
| `(q * x) / q == x` | `lemma_div_multiples_vanish(x, q);` | R7 |
| a lemma that applies in one case only | `proof { if c { lemma(…); } }` | R8 |
| an `i64` argument for a lemma on `int` | `x as int` | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
