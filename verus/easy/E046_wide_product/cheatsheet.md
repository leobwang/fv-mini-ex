# E046 · Wide product: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: exec `fn` with `requires`/`ensures`, `u32`/`u64`/`i64`, `assert`. E016
(*Square of a u32*): `assert(F) by (nonlinear_arith) requires A;` bounds a product before it is
computed. **New here:** the 128-bit types `u128` and `i128`, widening casts `as u128` / `as i128`,
and what the nonlinear prover can see about widened values.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E046` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow (on a 128-bit `*`) | the solver cannot show the product stays in the u128/i128 range: it does not multiply bounds | bound the product first with `by (nonlinear_arith)` (R2) |
| possible arithmetic underflow/overflow (on a 64-bit `-` or `*`) | the result may leave the 64-bit range | widen first (R1) |
| assertion failed (on a `by (nonlinear_arith)` assert) | the prover's own `requires` and the variables' types do not imply the bound | restate the narrow bound in `requires`, or state the bound on the 64-bit variables (R2) |

The ✔/✘ tree under an overflow error lists the two ends of the range. `clip(u128, a)` is `a` cast
to `u128` (here it is just `a`); `340282366920938463463374607431768211456` is 2^128 and
`170141183460469231731687303715884105728` is 2^127. A `✘` on the line starting with `-1701…` means
the lower end of the i128 range was not shown.

---

## Part 1 · `mul_wide`

Statement: for `a, b: u64`, return `r: u128` with `r == a * b`, the exact integer product
(at most `(2^64 - 1)^2 < 2^128`).

### 128-bit integers

**R1 · `u128` / `i128` and `x as u128` / `x as i128`** change the **goal**: exec arithmetic on
128-bit integers must stay in range, as for every machine integer. `u128` holds `0 .. 2^128 - 1`;
`i128` holds `-2^127 .. 2^127 - 1`, so it also has a lower end. Casting a `u64` or `i64` up keeps its
value and needs no check. A sum or difference of widened 64-bit values fits by linear reasoning
alone. A product of two fits too, but the solver cannot multiply bounds, so it still reports an
overflow (R2 removes it). An unsigned type stays unsigned after widening: `u128` subtraction can
still go below zero. Placeholders: `a, b: u64`, the result `d: i128` with `d == a - b`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u64 = a - b;` | ✗ overflow `let bad: u64 = a - b;` · ✘ `0 <= a - b` |
| probe `let bad: u128 = (a as u128) - (b as u128);` | ✗ overflow `let bad: u128 = (a as u128) - (b as u128);` · ✘ `0 <= clip(u128, a) - clip(u128, b)` |
| probe `let bad: i128 = (a as i128) * (b as i128);` | ✗ overflow `let bad: i128 = (a as i128) * (b as i128);` · ✘ `clip(i128, a) * clip(i128, b) < 170141183460469231731687303715884105728` |

The guide's own body `(a as i128) - (b as i128)` verifies with no help. In the last probe only the
upper end is marked `✘`: `a` and `b` are `u64`, so the solver knows their product is not negative.

### Bounding a widened product

**R2 · `assert(F) by (nonlinear_arith)` on widened values** changes the **goal**: `F` is proved by
the nonlinear prover, and afterwards `F` is known, which covers the multiplication's overflow
goal. That prover sees **only** its own `requires` and the **type** of each variable in `F`. After
`let x = a as u128;` the type of `x` only says `x < 2^128`, which bounds nothing useful, so the
u64 bound must be restated in `requires`. Stated on the `u64` variable itself, `F` needs no
`requires`: the type of `a` already says `a < 2^64`. Placeholders: `a: u64`, `x = a as u128`, the
square `x * x`.

| Experiment | Verifier |
|---|---|
| probe `assert(x * x <= u128::MAX) by (nonlinear_arith);` | ✗ unknown |
| probe `assert(a * a <= u128::MAX) by (nonlinear_arith);` | ✓ known |
| off R2 `assert(x * x <= u128::MAX) by (nonlinear_arith) requires x <= u64::MAX;` | ✗ overflow `x * x` · ✘ `x * x < 340282366920938463463374607431768211456` |

## Part 2 · `mul_wide_signed`

Statement: for `a, b: i64`, return `r: i128` with `r == a * b`. No new construct: R1 and R2 again,
with the bound on both ends of the i128 range.

### Worked combinations

**W1 · R1 + R2 for a signed result:** `p * q + c` for `p, q, c: i64`, in `i128`. Two exec
operations give two overflow goals, so the bound on `p * q` must leave room for the `+ c`: the i128
range itself is not enough (the product could sit at its top). The product of two `i64` lies
between `i64::MIN * i64::MAX` and `i64::MIN * i64::MIN = 2^126`. The top is `MIN * MIN`, not
`MAX * MAX`, because the i64 range reaches one further below zero than above it.

| Experiment | Verifier |
|---|---|
| probe `assert(p * q <= i64::MAX * i64::MAX) by (nonlinear_arith);` | ✗ unknown |
| off W1 `assert(i64::MIN * i64::MAX <= p * q <= i64::MIN * i64::MIN) by (nonlinear_arith);` | ✗ overflow `(p as i128) * (q as i128) + (c as i128)` · ✘ `-170141183460469231731687303715884105728 <= clip(i128, clip(i128, p) * clip(i128, q)) + clip(i128, c)` · ✘ `clip(i128, clip(i128, p) * clip(i128, q)) + clip(i128, c) < 170141183460469231731687303715884105728` |

The exercise has one multiplication and nothing added, so the i128 range itself is a strong
enough bound there; what it needs from W1 is the two-sided form `lo <= a * b <= hi`.

## Traps

- **The solver does not multiply bounds.** `(a as u128) * (b as u128)` fails with an overflow
  error even though the product always fits (R1). One `by (nonlinear_arith)` assert fixes it (R2).
- **The nonlinear prover forgets the narrow range of a widened copy** (R2). An assert on
  `x = a as u128` needs `requires x <= u64::MAX`; the same assert on `a` needs nothing.
- **i128 has a lower end.** For the signed product bound both sides; an upper bound alone leaves
  the overflow error, with the line starting `-1701…` marked `✘`.
- **Not forced by the checker:** writing the bound on the `u64`/`i64` arguments (no `requires`)
  or on widened copies (with `requires`) both verify; either is fine.
- **Widening does not make a type signed.** `u128` subtraction can still underflow (R1); a
  difference that may be negative needs `i128`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a 64-bit value as a 128-bit one | `a as u128`, `a as i128` | R1 |
| the 128-bit ranges | `u128`: `0 ..= u128::MAX` (2^128 - 1); `i128`: `i128::MIN ..= i128::MAX` (-2^127 ..= 2^127 - 1) | R1 |
| a difference that may be negative | `(a as i128) - (b as i128)` | R1 |
| bound a product of two u64 | `assert(a * b <= u128::MAX) by (nonlinear_arith);` | R2 |
| the same on widened copies | `assert(x * y <= u128::MAX) by (nonlinear_arith) requires x <= u64::MAX, y <= u64::MAX;` | R2 |
| bound a signed product, both ends | `assert(i128::MIN <= p * q <= i128::MAX) by (nonlinear_arith);` | W1 |
| the tight range of an i64 product | `i64::MIN * i64::MAX <= p * q <= i64::MIN * i64::MIN` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
