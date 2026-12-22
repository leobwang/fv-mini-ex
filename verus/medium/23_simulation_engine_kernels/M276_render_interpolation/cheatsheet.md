# M276 · Render interpolation between two physics states: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (**W1**:
**w1_…**). Toggle its step, save, and watch the same errors appear (R3 has a probe but no step). Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if`, `u32`/`i32`/`u64`/`i64`, casts with
`as`, arithmetic in spec code on `int`, `proof fn`. To read the frozen `Clock`: a struct with a `&self`
method, `&&&` ("and", one condition per line), and a `Ghost<int>` field, a proof-only value read with `@`
([E149](../../../easy/E149_fixed_timestep_accumulator/problem.rs) has the same `Clock` and `wf()`). You do not
write any of these: `alpha` uses only the line `self.acc < DT`. **New here:** scaling before dividing; what a
narrowing cast keeps; overflow goals for a product of two variables and `by (nonlinear_arith)`; the case
split on a factor's sign; `>>` on signed integers and `by (bit_vector)`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M276` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow | an exec `+`, `-` or `*` may leave its type's range | widen the operands first (R3), bound the product (R4, R5), or say what the shifted operand is (R6) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | if an overflow error comes with it, fix that one first; if it comes alone, compare your formula with the clause (order of `*` and `/`, rounding) |
| assertion failed on an assert with `by (nonlinear_arith)` | the fact does not follow from the assert's own `requires`, or is false | repeat the facts it needs after `requires` (R4), the sign too (R5) |
| requires not satisfied, pointing at a fact after the `requires` of an assert | that fact is not known where the assert stands | for the sign of a factor, put the assert inside the `if` branch for that sign (R5) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the assert | check that the divisor is `2^k` for a shift by `k` (R6) |
| note: recommendation not met: value may be out of range of the target type | a cast may change the value | a bound on the value before the cast (R2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` parts only |

In the trees Verus writes the parameter `a` as `old(a)`, the constant `DT` as `DT()`, a cast `al as i64`
as `clip(i64, al)`, unnamed values as `tmp%`, and literals in decimal (`0x1_0000` is `65536`).

---

## Part 1 · `alpha`

Statement: `self.acc` is the time not simulated yet, in ns, and `wf()` includes `acc < DT`. Return
`acc / DT` as a Q16.16 number rounded down: `acc * 0x1_0000`, divided by `DT`. It is below `0x1_0000`,
that is, below 1.

### A fraction in whole numbers

**R1 · `x * K / N`** with literals or constants `K` and `N` changes the **goal list**: the product must
fit, so `x` needs a bound. In the other order, `x / N * K` fits easily but is a different number:
whole-number division drops the fraction before it is scaled up. (`5 * 1000 / 8` is `625`, and
`5 / 8 * 1000` is `0`.) Placeholders: `done: u64` bytes of a download of `SIZE` bytes, scale `K = 1000`.

| Experiment | Verifier |
|---|---|
| off R1 `done <= 0xFFFF_FFFF_FFFF,` | ✗ overflow `done * 1000 / SIZE` · ✘ `done * 1000 < 18446744073709551616` |
| probe `let early = done / SIZE * 1000; assert(early == (done * 1000) / SIZE as int);` | ✗ unknown |

### Back to a smaller type

**R2 · a narrowing cast `q as u16`** changes the **context**: the result equals `q` only when `q` is
known to fit. A cast never gives an overflow error; the goal that uses the result fails instead. A
quotient by a literal or a constant takes over the bound of the number that is divided: from
`t < 1000 * SIZE` the verifier finds `t / SIZE < 1000` without help. Placeholders: `t: u64`,
`q = t / SIZE`.

| Experiment | Verifier |
|---|---|
| off R2 `t < 1000 * SIZE,` | ✗ postcondition `r == t as int / SIZE as int` |
| probe `assert(q < 1000);` | ✓ known |

---

## Part 2 · `lerp`

Statement: `a` and `b` are any two `i32` values, and `al` is a fraction between 0 and `0x1_0000` (which
is 1). Return `a + ((b - a) * al) / 0x1_0000`, with the division rounding down as in spec code. The
second clause says that the result lies between `a` and `b`, in either order.

### Widening first

**R3 · `x as i64 - y as i64`** changes the **goal**: the difference of two `i32` values can need 33 bits,
so `x - y` may overflow. In `i64` both operands and their difference fit. Placeholders:
`before now: i32`.

| Experiment | Verifier |
|---|---|
| probe `let bad: i32 = now - before;` | ✗ overflow `let bad: i32 = now - before;` · ✘ `now - before < 2147483648` |

### Bounds on a product of two variables

**R4 · `assert(F) by (nonlinear_arith) requires A;`** changes the **context**: afterwards `F` is known.
The verifier does not multiply inequalities by itself, so it cannot bound a product of two variables,
not even to show that it fits. The special solver can, but it sees only `A` and the types of the
variables in `F`. A fact from the function's `requires` must be repeated in `A`. Placeholders: `w: u32`
cents, a part `n / 100` with `n <= 100`.

| Experiment | Verifier |
|---|---|
| probe `assert(w * n <= w * 100);` | ✗ unknown |
| probe `assert(w * n <= w * 100) by (nonlinear_arith);` | ✗ unknown |
| off R4 `assert(w * n <= w * 100) by (nonlinear_arith) requires n <= 100;` | ✗ overflow `w as u64 * n as u64` · ✗ postcondition `r <= w * 100` |

One fact does two jobs: the product fits in the `u64`, and the postcondition holds.

**R5 · the sign of a factor** decides the direction. Multiplying `n <= 100` by `w` gives
`w * n <= w * 100` for `w >= 0`, but `w * n >= w * 100` for `w < 0`: with `n = 50` and `w = -2`,
`-100 >= -200`. In R4 the type `u32` said `w >= 0`. For a signed factor, split with `if` and repeat the
sign after `requires`. A fact after `requires` must itself be known where the assert stands, so the
assert goes inside the branch: outside it, the error is "requires not satisfied" on the sign (second
probe). After the `if`, the verifier knows what each branch has shown under that
branch's condition. Placeholders: `w n: int` with `0 <= n <= 100`.

| Experiment | Verifier |
|---|---|
| probe `assert(w * n <= w * 100) by (nonlinear_arith) requires 0 <= n <= 100;` | ✗ unknown |
| probe `assert(w * n <= w * 100) by (nonlinear_arith) requires 0 <= n <= 100, w >= 0;` | ✗ unknown |
| off R5 `assert(w * n <= w * 100) by (nonlinear_arith) requires n <= 100, w >= 0;` | ✗ postcondition `w >= 0 ==> w * n <= w * 100` |
| off R5 `assert(w * n >= w * 100) by (nonlinear_arith) requires n <= 100, w < 0;` | ✗ postcondition `w < 0 ==> w * n >= w * 100` |

This entry bounds the product on one side only. An overflow goal on a signed type has two sides.

### Dividing by a power of two, rounding down

**R6 · `assert((q >> k) == q / 2^k) by (bit_vector);`** changes the **context**. `/` in spec code
rounds down, and so does exec `>>` on a signed integer. But the verifier gives `q >> 3` no arithmetic
meaning until this assert, which a separate solver for fixed-width integers proves for every `q`. Exec
`/` rounds toward zero: `-1 / 8` is `0` in exec code and `-1` in spec code, so it does not match the spec
for negative values. Placeholders: `q: i64`, `k = 3`, so `2^k = 8`.

| Experiment | Verifier |
|---|---|
| probe `let bad = q / 8; assert(bad == q as int / 8);` | ✗ unknown |
| probe `assert((q >> 3) == q / 8);` | ✗ unknown |
| off R6 `assert((q >> 3) == q / 8) by (bit_vector);` | ✗ postcondition `r == q as int / 8` |

### Worked combination

**W1 · R2 + R3 + R4:** what is left of `w` cents after a partner takes the part `n / 256`, rounded down.
Bound the product, compute in `u64`, and cast at the very end. A bound on the product carries over to
the quotient (`part <= w`), so the difference does not go below 0 and the cast keeps it. Placeholders:
`w n: u32` with `n <= 256`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(w * n <= w * 256) by (nonlinear_arith) requires n <= 256;` | ✗ overflow `let part = w as u64 * n as u64 / 256;` · ✗ overflow `(w as u64 - part) as u32` · ✘ `0 <= clip(u64, w) - part` |
| probe `assert(part <= w);` | ✓ known |
| probe `let bad: u32 = w * n / 256;` | ✗ overflow `let bad: u32 = w * n / 256;` · ✘ `w * n < 4294967296` |

Here every number is unsigned, so there is no case split and exec `/` agrees with the spec. In the
exercise the difference has a sign: R5 and R6 come in.

## Traps

- **Multiply before you divide** (R1). `self.acc / DT` is always `0`, because `wf()` says `acc < DT`.
- **Cast last** (R2). `(self.acc * 0x1_0000) as u32` does not keep the product, and there is no overflow
  error to warn you: only the postcondition fails.
- **`b - a` can overflow** even though the result of `lerp` is an `i32`: `b` and `a` can lie at opposite
  ends of the range (R3).
- **The shifted product alone may not fit in an `i32`** for the same reason. Add `a` in `i64` first, then
  cast.
- **`by (nonlinear_arith)` does not see your `requires`** (R4). Write `requires al <= …` again, and the
  sign of the difference. The sign is known only inside an `if` branch: outside it you get "requires not
  satisfied" (R5).
- **Exec `/` is not the spec's `/`** on a negative number (R6). The code then has no overflow error, only
  "postcondition not satisfied" on the clause `r == …`.
- **An overflow error on `a as i64 + (p >> 16)` is about the shift.** The sum does fit, but the verifier
  knows nothing about `p >> 16` before the `bit_vector` assert (R6).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the fraction `x / N` in units of `1 / K` | `x * K / N`, never `x / N * K` | R1 |
| go to a smaller type and keep the value | a bound known before `q as u16` | R2 |
| a difference of two `i32`s | `x as i64 - y as i64` | R3 |
| bound a product, `w >= 0` | `assert(w * n <= w * K) by (nonlinear_arith) requires n <= K, w >= 0;` | R4, R5 |
| bound a product, `w < 0` | `assert(w * n >= w * K) by (nonlinear_arith) requires n <= K, w < 0;` | R5 |
| a bound for either sign | `if w >= 0 { assert… } else { assert… }` | R5 |
| divide a signed integer by 8, rounding down | `assert((q >> 3) == q / 8) by (bit_vector);` then `q >> 3` | R6 |
| multiply, divide, add or subtract, then cast | everything in the wide type, one cast at the end | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
