# M142 · RV32M DIV and REM corner cases: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `spec fn`, `u8`/`u32`,
`int`, `if`/`else` in exec and proof code, a `proof { }` block inside an exec fn, and a tuple result
`-> (r: (A, B))`, read as `r.0` and `r.1` in the `ensures` and built as `(x, y)` (also in an early
`return (x, y);`). From E111: an `assert(F) by (bit_vector) requires A;` sees only its own
`requires`; `by (nonlinear_arith)` works the same way. **New here:** `wrapping_sub` from zero as
two's-complement negation, and as the magnitude of a negative register; exec unsigned `/` and `%`
(the zero-divisor goal, and their value as int division); the division identity
`lemma_fundamental_div_mod`; moving a minus sign through a product with `nonlinear_arith`, one
sign case at a time.

**The model (this topic's convention).** A register is a `u32`. Its signed meaning comes only from
`signed(x)`: `x` if `x < 2^31`, else `x - 2^32` (two's complement: bit 31 is the sign). Results are
written back with `wrap(x)`, `x` mod `2^32` as a `u32`. RV32M's DIV (RISC-V Unprivileged ISA
20191213, chapter 7) divides two signed registers **rounding toward zero**, and REM is the matching
remainder, `x - y * tdiv(x, y)`, which has the sign of the dividend: `-7 DIV 2 = -3` and
`-7 REM 2 = -1`. The spec's `tdiv` gets that rounding by dividing magnitudes, `mag(x) / mag(y)`,
and putting the sign back. RISC-V never traps on division. Its table fixes the two rows that have
no ordinary answer: division by zero gives DIV = all ones (-1) and REM = the dividend, and the
one signed overflow, `-2^31 / -1` (whose true quotient `2^31` is not an `i32`), gives DIV = the
dividend and REM = 0.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M142` checks that.
To try a step of the exercise, copy `problem.rs` and run `tools/check-file <copy>` on the copy.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one clause of a tuple result) | at that return, what the ordinary solver knows does not give that clause; the other clause may be fine | the missing fact: the division identity (R3) or a sign fact (R4) |
| possible division by zero | the divisor of an exec unsigned `/` or `%` is not known to be nonzero | an early return for the zero divisor before the division (R2) |
| possible arithmetic underflow/overflow (tree `0 <= 0 - x ✘`) | an exec `0 - x` on an unsigned type | `0u8.wrapping_sub(x)` (R1) |
| assertion failed (on an `assert … by (nonlinear_arith)`) | `nonlinear_arith` could not prove the fact from its own `requires` | give it the case's values as `requires` (R4) |
| requires not satisfied | a `requires` of an `assert … by (nonlinear_arith)` is not known where the assert stands: often the wrong sign for this case | check which case the branch is in |
| precondition not satisfied, tree `x.div_req(y)` | an exec `/` or `%` on a signed type (`i32`), whose operands are not known to avoid a zero divisor and `MIN / -1` | divide unsigned magnitudes instead (R1, R2) |

In the ✔/✘ tree `old(x)` is the parameter `x` as it was passed in, and unary `-e` prints as
`0 - e`.

---

## Part 1 · `div_rem`

Statement: for all registers `a` and `b`, return the pair `(DIV, REM)` of RV32M:
`r.0 == div_isa(a, b)` and `r.1 == rem_isa(a, b)`, the table above, with the general case
`wrap(tdiv(signed(a), signed(b)))` and `wrap(signed(a) - signed(b) * tdiv(signed(a), signed(b)))`.

### Negation and magnitude in unsigned words

**R1 · `0u8.wrapping_sub(x)`** changes the **context**: there is no underflow goal, and the result
is known as a number, `(0 - x)` mod `2^8`, which is `wrap8(-s8(x))`, the byte of the negated value.
For a negative byte that is its magnitude `-s8(x)` as an unsigned byte. The same call turns a
magnitude back into the byte of its negative. The most negative byte `0x80` (-128) has magnitude
128: it fits a `u8`, and it would not fit an `i8`. Placeholders: `x: u8`, `s8(x)` its signed value,
`wrap8(e)` = `e` mod 256 as a byte; in a `u32` the call is `0u32.wrapping_sub(x)`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u8 = 0 - x;` | ✗ overflow `let bad: u8 = 0 - x;` · ✘ `0 <= 0 - x` |
| off R1 `m = 0u8.wrapping_sub(x);` | ✗ postcondition `m == wrap8(-s8(x))` · ✗ postcondition `x >= 0x80 ==> m == -s8(x)` · ✘ `m == wrap8(0 - s8(old(x)))` |
| probe `assert(m == 0x100 - x);` | ✗ unknown |
| probe `assert(x == 0x80 ==> m == 0x80);` | ✓ known |

The third probe is false at `x == 0`: the negation of 0 is 0, not 256. The wrap is what makes the
call right for every byte.

### Unsigned division

**R2 · exec `p / d` and `p % d` on unsigned integers** add the goal `d != 0` to the **goal list**
("possible division by zero") and then change the **context**: the results are the int quotient
and remainder, the same `p / d` and `p % d` as in spec code, with no proof text. Spec `/` on `int`
is **Euclidean** division: the remainder `p % d` is never negative. For a positive divisor that is
floor division (`-7 / 2 == -4`); for a negative one it is not (`-7 / -2 == 4`, remainder 1, where
floor and truncation both give 3). On two non-negative numbers all of these agree: that is why a
truncating division can be specified on magnitudes. What the verifier does not know
for a variable divisor is how the quotient and remainder fit together (R3). Placeholders:
`p d: u8`, the pair result `(quotient, remainder)`.

| Experiment | Verifier |
|---|---|
| probe `let bad = (p / d, p % d);` | ✗ unknown: possible division by zero |
| probe `assert(-7int / 2 == -4);` | ✓ known |
| probe `assert(-7int / -2 == 4);` | ✓ known |
| probe `assert(d * (p / d) <= p);` | ✗ unknown |

The first probe sits before the `if d == 0 { return …; }` branch, so `d` may still be 0 there.

### The division identity

**R3 · `lemma_fundamental_div_mod(p, d);`** (with `d != 0` known) changes the **context**:
afterwards `p == d * (p / d) + p % d` is known. For a variable divisor the verifier knows only
bounds on `p / d` and `p % d`, not this link between them. Exec values go in converted,
`p as int`. Placeholders: `p d: u8` with `d != 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(p % d == p - d * (p / d));` | ✗ unknown |
| off R3 `lemma_fundamental_div_mod(p as int, d as int);` | ✗ postcondition `p % d == p - d * (p / d)` |

### Signs through a product

**R4 · `assert(F) by (nonlinear_arith) requires A;`** changes the **context** with a fact about a
product that the ordinary solver does not prove: it does not move a minus sign through a product
of two unknowns, so `(-d) * (-q) == d * q` is unknown to it. `nonlinear_arith` proves `F` from its
own `requires` only: each `A` is first a goal where the assert stands, and the function's
`requires` are not visible inside. So the values that decide the sign go in as `requires`, and
each sign case gets its own fact. Placeholders: `s t d q: int` with `s == -d` and `t == -q`.

| Experiment | Verifier |
|---|---|
| probe `assert((-d) * (-q) == d * q);` | ✗ unknown |
| probe `assert(s * t == d * q) by (nonlinear_arith);` | ✗ unknown |
| off R4 `assert(s * t == d * q) by (nonlinear_arith) requires s == -d, t == -q;` | ✗ postcondition `s * t == d * q` |

The second probe fails although the function's `requires` say exactly what is needed: inside
`nonlinear_arith` they are not known.

### Worked combinations

**W1 · R1 + R2:** print a signed byte in decimal: a sign, then the tens and units digits of its
magnitude. The magnitude comes from a wrapping negation in the negative case (R1), and the digits
are an unsigned quotient and remainder (R2; the divisor 10 is a literal, so there is no zero
branch, and the identity for a literal divisor is known without R3).

| Experiment | Verifier |
|---|---|
| off W1 `m = 0u8.wrapping_sub(x);` | ✗ postcondition `r.1 * 10 + r.2 == if s8(x) < 0 { -s8(x) } else { s8(x) }` · ✘ `r.1 * 10 + r.2 == if s8(old(x)) < 0 { 0 - s8(old(x)) } else { s8(old(x)) }` |

**W2 · R3 + R4:** a runner covers `p >= 0` metres of a track with `d`-metre laps, forward or
backward. The signed distance `s`, the laps `l` and the leftover `r` all take the direction's sign,
and `s == l * d + r`. The identity (R3) gives the forward case. Going backward, one
`nonlinear_arith` fact with the backward value of `l` as its `requires` moves the sign out of the
product (R4). The case split is an `if` in the proof: each branch knows its condition.

| Experiment | Verifier |
|---|---|
| off W2 `lemma_fundamental_div_mod(p, d);` | ✗ postcondition `s == l * d + r` |
| probe `assert(l * d == -(d * (p / d)));` | ✗ unknown |
| off W2 `assert(l * d == -(d * (p / d))) by (nonlinear_arith) requires l == -(p / d);` | ✗ postcondition `s == l * d + r` |

The exercise uses W1's shape twice (magnitudes in, signs back out) on `u32` with a variable
divisor, and W2's shape for the remainder, with more sign cases.

## Traps

- **The `i32` route does not verify by itself.** `a as i32` for `a >= 2^31` is unknown outside
  bit_vector, so `(a as i32) / (b as i32)` fails with "precondition not satisfied" (`div_req`: the
  divisor must be nonzero and not `MIN / -1`). Divide the unsigned magnitudes instead (R1, R2).
- **`0 - x` on a `u32` underflows.** Negate with `0u32.wrapping_sub(x)` (R1); its value is
  `wrap(-x)`, which is exactly how the spec writes a negative result.
- **The remainder takes the sign of the dividend**, not the sign of the quotient: `-7 REM 2 = -1`
  and `7 REM -2 = 1`.
- **Keep both special rows.** The zero divisor must be handled before any division. Without the
  overflow row the general path computes the same word, but the DIV clause then fails: the
  verifier does not see it. An `if` on that case with an empty body is enough: it is the case
  split, not the early return, that the solver needs.
- **The DIV clause needs no proof text.** Once the code is right, only the REM clause fails, and
  it fails until both the identity (R3) and every needed sign fact (R4) are there.
- **`nonlinear_arith` sees only its own `requires`** (R4). Give each sign case its own fact, with
  that case's values. A wrong sign in a `requires` shows up as "requires not satisfied".
- **Give a case's values as named terms.** In W2 the values are parameters fixed by `requires`.
  Written instead as `let l = if back { -(p / d) } else { p / d };` after the
  `lemma_fundamental_div_mod(p, d)` call, even the forward fact `if !back { assert(l * d == d * (p / d)); }`
  fails ("assertion failed"), and so does W2's `s == l * d + r`. The same `let` without the
  identity call, or with a plain variable in place of `p / d`, verifies: the trouble is the
  quotient term inside an `if` inside a product, next to the identity's facts about it.
- **Spec `/` is Euclidean, RISC-V DIV truncates.** In spec code the remainder is never negative:
  `-7int / 2` is `-4` (floor), and `-7int / -2` is `4` (neither floor nor truncation, which give
  3). `tdiv` divides only magnitudes, where all of them agree.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| negate a byte, or take a negative byte's magnitude | `0u8.wrapping_sub(x)`; value `wrap8(-s8(x))` | R1 |
| unsigned quotient and remainder | `if d == 0 { return …; }` first, then `(p / d, p % d)` | R2 |
| spec `/` vs truncation | spec `/` is Euclidean (`-7int / 2 == -4`, `-7int / -2 == 4`); on non-negative operands all agree | R2 |
| `p == d * (p / d) + p % d` | `lemma_fundamental_div_mod(p as int, d as int);` | R3 |
| a minus sign through a product | `assert(s * t == d * q) by (nonlinear_arith) requires s == -d, t == -q;` | R4 |
| one fact per sign case | `if c { assert(…) by (nonlinear_arith) requires …; }` | W2 |
| signed value of a `u32` (this topic) | `signed(x)`: `x` if `x < 2^31`, else `x - 2^32` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
