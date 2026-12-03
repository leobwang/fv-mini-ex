# M023 · Q15 rounding doubling multiply-high (SQRDMULH): cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `i16`/`i32`, `as int`, `spec fn`,
`proof fn`; E029 and E050 (`assert … by (bit_vector) requires …`); E016 (`assert … by
(nonlinear_arith)`). R2 and R3 recall those two. **New here:** Q15 fixed point; saturation as one
early-returned special case (R1); a product bound that has to be tight (R2); the arithmetic shift
`>>` on a signed integer as floor division, bridged by a bit_vector bracket (R3); regrouping a
product (R4); the narrowing cast back to `i16`, exact once the bracket bounds the value.

**Q15 in one paragraph.** A Q15 number is an `i16` value `a` that stands for `a / 2^15`, so it
covers `[-1, 1)` in steps of `2^-15`. The product of two Q15 numbers has scale `2^30`; doubling it
gives scale `2^31` (Q31). Its high 16 bits are the Q15 result: divide by `2^16`. SQRDMULH rounds
to nearest by adding half of `2^16` (`0x8000`) before the floor division, and saturates: the one
result that does not fit, `-1 * -1 = +1`, becomes `0x7FFF` (`1 - 2^-15`).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree. For a postcondition, fix the clause under `failed this postcondition`, not every ✘ |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed. For a postcondition, fix the clause under `failed this postcondition`, not every ✘ |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M023` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | what the verifier knows at the return does not imply that clause | fix the clause under `failed this postcondition`: usually a missing bracket for `>>` (R3) or a regrouping of a product (R4) |
| possible arithmetic underflow/overflow | an exec `+ - *` or unary `-` may leave its type's range | exclude the input that overflows first (R1), or bound the product with `nonlinear_arith` (R2); a bound that is too loose leaves this error on the next operation |
| assertion failed (on a plain `assert`) | the fact is not known at that point | the step that supplies it: a bracket (R3) or a `nonlinear_arith` step (R2, R4) |
| assertion failed / bitvector assertion not satisfied (on a `by (…)` assert) | the block's `requires` do not imply the assertion: the block sees nothing else | list the missing fact: the excluded input (R2), or what `r` is (`r == t >> 16i32`, R3) |
| requires not satisfied (on a fact in a `by (…)` `requires` list) | that fact is not known at this point | establish it first; for the excluded input, the early return of R1 |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast (`r as i16`) whose value may not fit, so its value is unknown | bound the value before the cast (R3's bracket does it) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | for an overflow, the `✘` range test; for a postcondition, start from the clause under `failed this postcondition` |

How the trees spell things. `old(a)` is the parameter `a` at the start of the function.
`clip(i16, x)` is the widening cast `x as i16`. `0 - x` is `-x`. Literals are decimal: `32768` is
2^15, `65536` is 2^16, `2147483648` is 2^31. A chained comparison `lo <= e <= hi` appears as
`tmp%% <= tmp%%`, one line per half. `✗ overflow` in the rows is this file's short name for
"possible arithmetic underflow/overflow", which covers both directions: `-32768 <= 2 * p ✘` is an
underflow, `2 * p < 32768 ✘` an overflow. A failed postcondition in this exercise prints its
clause with no ✘ at all, since it has one part: that clause is the one to fix.

---

## Part 1 · `sqrdmulh16`

Statement: for Q15 lanes `a, b: i16`, return
`sat16((2 * a * b + 0x8000) / 0x1_0000)`, computed over unbounded `int`. Spec `/` by the positive
literal `0x1_0000` (2^16) is floor division, also for a negative dividend, and `sat16` clamps to
`[-32768, 32767]`. The code works in `i16` and `i32` only (`i64` and `i128` are banned) and must
not overflow for any input.

### One input first

**R1 · `if c { return e; }`** (an early return) changes the **context**: after the `if`, `!c` is
known, so every overflow goal below it is checked with that input excluded. When a single input
has a result that does not fit, give it its answer first and let the general code handle the rest.
Placeholders: `x: i8`, the guide's `clip8(v)` (clamp to `[-128, 127]`), result `clip8(-x)`.
`-x` overflows `i8` for `x == -128` only.

| Experiment | Verifier |
|---|---|
| off R1 `if x == -0x80 { return 0x7F; }` | ✗ overflow `-x` · ✘ `0 - x < 128` |
| probe `assert(x > -0x80);` | ✓ known |

The probe sits after the `if`. In the exercise the excluded pair is `a == b == -0x8000`, and the
fact R1 leaves, `!(a == -0x8000 && b == -0x8000)`, is what R2's `requires` lists.

### A tight product bound

**R2 · `assert(lo <= x * y <= hi) by (nonlinear_arith) requires A;`** changes the **goal**: a bound
on a product of two variables, proved from `A` and the type ranges of `x` and `y` alone. Verus does
not multiply bounds by itself: exec `(x as i16) * (y as i16)` has an overflow goal it cannot prove,
even though two `i8` values always give a product that fits `i16`. The block does not see the
function's `requires` or an earlier `if`: list the excluded input in `A`. Each listed fact is
first a goal at this point ("requires not satisfied" when it is not known). Placeholders: `x y: i8`,
`requires !(x == -0x80 && y == -0x80)`, result `2 * (x * y)` in `i16`.

| Experiment | Verifier |
|---|---|
| probe `assert(x * y <= 0x3F80) by (nonlinear_arith);` | ✗ unknown |
| off R2 `assert(-0x3F80 <= x * y <= 0x3F80) by (nonlinear_arith) requires !(x == -0x80 && y == -0x80);` | ✗ overflow `(x as i16) * (y as i16)` · ✗ overflow `2 * p` · ✘ `-32768 <= 2 * p` · ✘ `2 * p < 32768` |

The probe has no `requires`: for `x == y == -128` the product is `0x4000`, so `0x3F80` does not
follow from the `i8` ranges alone. **Why tight:** `0x3F80` is `128 * 127`, the largest product once
`-128 * -128` is excluded. The loose bound `0x4000` (`128 * 128`) is true for every input, but
`2 * 0x4000 = 0x8000` does not fit `i16`, so the doubling still overflows. In the exercise the
same holds one width up: `0x3FFF_8000` (`32768 * 32767`) works, `0x4000_0000` leaves `2 * p`
overflowing `i32`.

### The shift is a floor division

**R3 · `assert(r * K <= t < r * K + K) by (bit_vector) requires r == t >> s;`** (with `K = 2^s`)
changes the **context**. An arithmetic shift right `t >> s` on a signed integer is
`floor(t / 2^s)`, but Verus knows nothing about `>>` outside a bit_vector block. The bracket states
it in a form the ordinary solver can use: with it, `r == t / K` (spec `/`, floor) follows by linear
reasoning, and so do bounds on `r`. The bit_vector block sees only its `requires`, so `r == t >> s`
must be listed. The suffix on the shift amount (`8i16`, `16i32`) only makes the width explicit;
the bare `t >> 8` verifies too. Placeholders:
`t: i16`, `r = t >> 8`, result `t / 0x100`.

| Experiment | Verifier |
|---|---|
| probe `assert(r == t / 0x100);` | ✗ unknown |
| probe `assert(r * 0x100 <= t) by (bit_vector);` | ✗ unknown |
| off R3 `assert(r * 0x100 <= t < r * 0x100 + 0x100) by (bit_vector) requires r == t >> 8i16;` | ✗ postcondition `r == t / 0x100` |
| probe `let q = t / 0x100; assert(q == r);` | ✗ unknown |

The first two probes sit before the bracket, the last one after it. The second fails because the
block does not know what `r` is. The last one is the naive body: exec `/` on a signed type
truncates toward zero (`-1 / 256` is `0` in exec code), while spec `/` and `>>` floor (`-1`). So
`q` and `r` differ for every negative `t` that is not a multiple of 256.

### Regrouping a product

**R4 · `assert(3 * x * y == 3 * (x * y)) by (nonlinear_arith);`** changes the **context**.
`3 * x * y` is `(3 * x) * y`: Verus reads a product of a linear term and a variable as an opaque
term, distinct from `3 * (x * y)`, and does not regroup it by itself. Exec code computes the inner
product first (`p = x * y`, then `3 * p`), so a spec written `3 * x * y` needs this identity. No
`requires`: it holds for all `x, y`. Placeholders: `x y z: int`, `z == x * y`.

| Experiment | Verifier |
|---|---|
| probe `assert(3 * x * y == 3 * (x * y));` | ✗ unknown |
| off R4 `assert(3 * x * y == 3 * (x * y)) by (nonlinear_arith);` | ✗ postcondition `3 * x * y == 3 * z` |

### Worked combinations

**W1 · R2 + R3:** the high half of a Q7 product, rounded down: `(x * y) / 0x80` for `x, y: i8`,
with `x == y == -128` excluded by `requires`. No doubling, no rounding constant, no saturation.
The product fits `i16` after R2; the bracket (R3) makes `p >> 7` the floor and bounds it, so the
narrowing cast `r as i8` is exact.

| Experiment | Verifier |
|---|---|
| off W1 `assert(-0x3F80 <= x * y <= 0x3F80) by (nonlinear_arith) requires !(x == -0x80 && y == -0x80);` | ✗ postcondition `r == (x * y) / 0x80` · ✗ overflow `(x as i16) * (y as i16)` |
| probe `assert(-0x80 <= r <= 0x7F);` | ✗ unknown |
| off W1 `assert(r * 0x80 <= p < r * 0x80 + 0x80) by (bit_vector) requires r == p >> 7i16;` | ✗ postcondition `r == (x * y) / 0x80` |

The probe sits before the bracket: without it the range of `r` is unknown, so `r as i8` has an
unknown value (the tree prints the chained comparison as two `tmp%% <= tmp%%` lines, both ✘).

**W2 · R1 + R2 + R4:** the doubled product of two `i8` lanes into `i16`, saturated (ARM SQDMULL on
one 8-bit lane: no high half, no rounding). Only `x == y == -128` saturates (`2 * 128 * 128 =
0x8000`). It gets its answer first (R1), the tight bound makes `2 * p` fit (R2), and the
regrouping links the code's `2 * p` to the spec's `2 * x * y` (R4).

| Experiment | Verifier |
|---|---|
| off W2 `assert(-0x3F80 <= x * y <= 0x3F80) by (nonlinear_arith) requires !(x == -0x80 && y == -0x80);` | ✗ overflow `(x as i16) * (y as i16)` · ✗ overflow `2 * p` · ✘ `clip(i16, x) * clip(i16, y) < 32768` |
| off W2 `assert(2 * x * y == 2 * (x * y)) by (nonlinear_arith);` | ✗ postcondition `r == (if 2 * x * y > 0x7FFF { 0x7FFF } else { 2 * x * y })` |

The exercise is W2's first half followed by W1's second half, one width up (`i16` lanes, `i32`
intermediate), with the rounding constant `0x8000` added before the shift by 16. After the
bracket `r` lies in `[-32767, 32767]`, so `sat16` changes nothing and unfolds by itself.

## Traps

- **The saturating input must go first.** With the doubled product in `i32` (`2 * p`), the pair
  `a == b == -32768` gives `2 * a * b = 2^31`, which overflows `i32` before any clamp could run.
  An early return (R1) excludes it; then every other input fits.
- **The loose bound is not enough.** `|a * b| <= 2^30` is true for all inputs, but then `2 * p` alone
  may be `2^31`: "possible arithmetic underflow/overflow" on `2 * p`. Use `0x3FFF_8000`, with the
  excluded pair in the `requires` (R2).
- **Widen the operands, not the result.** `(a * b) as i32` keeps an `i16` overflow goal; write
  `(a as i32) * (b as i32)`.
- **Exec `/` truncates; `>>` and spec `/` floor.** `t / 0x1_0000` rounds negative values toward
  zero and fails the postcondition (R3's last probe). Use `t >> 16` with the bracket.
- **`>>` means nothing outside bit_vector.** Without the bracket the postcondition fails and the
  cast `r as i16` gets the note "value may be out of range of the target type": its value is
  unknown, not `r % 2^16`.
- **`2 * a * b` is `(2 * a) * b`.** It does not match the code's `2 * (a * b)` until R4's
  regrouping step.
- **`i64` and `i128` are banned**, and so is the `nonlinear` attribute. With a 64-bit
  intermediate the overflow question goes away. The ban matches the type names; a suffixed literal
  such as `0i64` is not caught by the checker, so treat it as banned too.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| answer one input first | `if a == -0x8000 && b == -0x8000 { return 0x7FFF; }` (afterwards its negation is known) | R1 |
| a tight bound on a product | `assert(lo <= a * b <= hi) by (nonlinear_arith) requires !(…);` | R2 |
| what `t >> s` is | `assert(r * K <= t < r * K + K) by (bit_vector) requires r == t >> s;` with `K = 2^s` | R3 |
| floor division of a signed value | `t >> s` plus the R3 bracket (never exec `t / K`) | R3 |
| `2 * a * b` equals the code's `2 * p` | `assert(2 * a * b == 2 * (a * b)) by (nonlinear_arith);` | R4 |
| an exact narrowing cast `r as i16` | bound `r` first (the R3 bracket does it) | W1 |
| widen before multiplying | `(a as i32) * (b as i32)` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
