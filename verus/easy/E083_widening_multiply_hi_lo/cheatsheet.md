# E083 · Widening multiply into high and low words: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: exec `fn` with `requires`/`ensures`, `u32`/`u64`, `assert`. E046
(*Wide product*): widening casts `as u128`, and `assert(F) by (nonlinear_arith)` to bound a product
before it is computed. **New here:** a product bound tight enough to leave room for additions;
splitting a wide value into words with `/` and `%` by a literal power of two; when a narrowing cast
(`as u64` on a `u128`) keeps its value; why `>>` and truncating casts give no usable value.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E083` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow (on a `*`) | the solver cannot show the product stays in range: it does not multiply bounds | bound the product first with `by (nonlinear_arith)` (E046) |
| possible arithmetic underflow/overflow (on a `+` after a bounded `*`) | the bound on the product leaves no room for what is added | a tighter bound: `a * b <= u64::MAX * u64::MAX`, not the type's maximum (R1) |
| postcondition not satisfied (after `>>` or a narrowing cast) | the value of `x >> k`, or of `y as u64` when `y` may not fit, is unknown | split with `/` and `%` by a literal instead (R2) |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast whose operand the verifier cannot show fits; the cast's value is unknown | not an error by itself; use `/` or `%` so the operand provably fits (R2) |

In the ✔/✘ tree, `clip(u64, a)` is `a` cast to `u64` (here it is just `a`), and
`18446744073709551616` is 2^64.

---

## Part 1 · `mul_add_wide`

Statement: for `a, b, c, d: u64`, return a pair of `u64` words `(r.0, r.1)` with
`r.0 * 2^64 + r.1 == a * b + c + d`, the exact integer value. Since `r.1 < 2^64`, the pair is the
unique high/low split of that value. The value is at most
`(2^64 - 1)^2 + 2 (2^64 - 1) = 2^128 - 1`, so it fits in `u128` exactly.

### A bound that leaves room

**R1 · a tight product bound** changes the **goal list**: every exec `+` after the multiplication is
an overflow goal too, so the bound on `a * b` must leave room for what is added. The type's maximum
(E046's bound, `a * b <= u64::MAX` in the guide) covers the `*` only. The largest product of two
`u32` is `u32::MAX * u32::MAX = 2^64 - 2^33 + 1`, which leaves `2^33 - 2`: room for two more `u32`.
The same holds one size up: `u64::MAX * u64::MAX` leaves room for two more `u64`.
Placeholders: `a, b, c: u32`, the result `r: u64` with `r == a * b + c`.

| Experiment | Verifier |
|---|---|
| probe `assert(a * b + c <= u64::MAX);` | ✗ unknown |
| off R1 `assert(a * b <= u32::MAX * u32::MAX) by (nonlinear_arith);` | ✗ overflow `(a as u64) * (b as u64) + (c as u64)` · ✘ `clip(u64, clip(u64, a) * clip(u64, b)) + clip(u64, c) < 18446744073709551616` |

The probe sits after E046's bound and before the R1 step: the type's maximum says nothing about
`a * b + c`. With the step off, only the `+` is reported; the `*` is still covered by E046's bound.

### Splitting into words

**R2 · `/` and `%` by a literal power of two, then a narrowing cast,** change the **context**. For a
literal `K` the verifier knows `x == (x / K) * K + x % K` and `0 <= x % K < K`. A narrowing cast
`y as u16` keeps the value of `y` only when the verifier can show `y` fits in `u16`; otherwise its
value is unknown. Shifts are no better: `x >> 16` has no arithmetic meaning by itself, and `x as u16`
(truncation) has an unknown value. Placeholders: `x: u64` with `x < 2^32`, split into two `u16`
words.

| Experiment | Verifier |
|---|---|
| off R2 `x < 0x1_0000_0000,` | ✗ postcondition `r.0 * 0x1_0000 + r.1 == x` |
| probe `assert(x == x / 0x1_0000 * 0x1_0000 + x % 0x1_0000);` | ✓ known |
| probe `assert((x / 0x1_0000) as u16 == x / 0x1_0000);` | ✓ known |
| probe `assert(x >> 16 == x / 0x1_0000);` | ✗ unknown |
| probe `assert(x as u16 == x % 0x1_0000);` | ✗ unknown |

Without the `requires`, `x / 2^16` may not fit in `u16`, so the high word's cast has an unknown
value (and the postcondition would be false for `x >= 2^32` anyway). In the exercise the value is
a `u128`, so `p / 2^64 < 2^64` holds by its type alone: no `requires` is needed there.

### Worked combination

**W1 · R1 + R2:** the high half of a 32 × 32-bit product, as an x86 `MUL` or RISC-V `MULHU`
gives it on one word. Bound the product (nothing is added, so the bound only has to cover the
`*`), compute it in `u64`, divide by the literal `2^32` and cast down: the quotient fits in `u32`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(a * b <= u32::MAX * u32::MAX) by (nonlinear_arith);` | ✗ overflow `((a as u64) * (b as u64) / 0x1_0000_0000) as u32` · ✘ `clip(u64, a) * clip(u64, b) < 18446744073709551616` |

The exercise does the same one size up, with two additions before the split, so its bound must
be R1's tight one.

## Traps

- **The type's maximum is not a tight bound.** `a * b <= u128::MAX` covers the multiplication but
  leaves the `+ c + d` after it overflowing (R1). Bound by `u64::MAX * u64::MAX`.
- **`>>` and truncating casts have unknown values.** `(p >> 64) as u64` and `p as u64` compile, and
  real code writes them, but the postcondition then fails (R2). Use `/` and `%` by the literal
  `0x1_0000_0000_0000_0000`, or bridge the shift with a `by (bit_vector)` fact first (E050, E051).
- **A narrowing cast is exact only when the value fits.** `(p / 2^64) as u64` fits because `p` is a
  `u128`; `(p % 2^64) as u64` fits because a remainder is below its divisor.
- **Spec arithmetic is on `int`.** In the `ensures`, `r.0 * 0x1_0000_0000_0000_0000 + r.1` never
  overflows, so the spec states the exact value.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| bound a u64 product, room for two more u64 | `assert(a * b <= u64::MAX * u64::MAX) by (nonlinear_arith);` | R1 |
| the tight value | `u64::MAX * u64::MAX = 2^128 - 2^65 + 1`; plus `2 * u64::MAX` is exactly `u128::MAX` | R1 |
| the high word of `p: u128` | `(p / 0x1_0000_0000_0000_0000) as u64` | R2 |
| the low word of `p: u128` | `(p % 0x1_0000_0000_0000_0000) as u64` | R2 |
| what `/` and `%` by a literal `K` give | `x == (x / K) * K + x % K`, `0 <= x % K < K` (automatic) | R2 |
| avoid | `p >> 64`, `p as u64` (unknown values) | R2 |
| the high half of a 32 × 32 product | `((a as u64) * (b as u64) / 0x1_0000_0000) as u32` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
