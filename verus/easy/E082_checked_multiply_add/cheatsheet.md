# E082 · Checked multiply-add: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `Option` read with `r is Some` and
`r->0` (the value inside `Some`, E020), unsigned `checked_mul`/`checked_add` (E047), `?` on an
`Option` (E048), narrowing `as` casts (E044), `i128` (E046). **New here:** the two-sided spec of
signed checked operations, when a chain of checked steps is exact, and doing the chain one size
up before a range test and a cast back.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E082` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, under `r is Some <==> …`, pointing at a `?` | a `?` exit returns `None` where the final value may still fit: the chain is not exact (R2) | do the chain in a wider type, or rule the case out |
| postcondition not satisfied, with the note "value may be out of range of the target type" | a narrowing `as` cast of a value not known to fit: its value is unknown | a range test before the cast (R3) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a checked operation (R1), or a bound proved before it |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes the parameters as `old(x)`, a chained comparison `lo <= e <= hi` as
`let tmp%% = … in tmp%% <= tmp%% && tmp%% <= tmp%%`, and an exec cast as `clip(i64, x)`. A ✘ on
the last line `… ==> r is Some` means: the value fits, but this path returns `None`.

---

## Part 1 · `mul_add`

Statement: for `a, b, c: i64`, return `Some(a * b + c)` when the integer `a * b + c` lies in
`[i64::MIN, i64::MAX] = [-2^63, 2^63 - 1]`, and `None` when it does not.

### Signed checked operations

**R1 · `x.checked_add(y)` on a signed type** changes the **context**. vstd's spec: the result `r`
satisfies `r is Some <==> i32::MIN <= x + y <= i32::MAX` and `r is Some ==> r->0 == x + y`, with
`x + y` the integer sum. A signed range has two ends, so a `None` branch knows only that the sum is
above `i32::MAX` **or** below `i32::MIN`, not which. `checked_mul` has the same shape for `x * y`,
and `i64` and `i128` have the same specs. Placeholders: `x, y: i32`, the result `r: i32` (the sum
clamped to `i32`'s range).

| Experiment | Verifier |
|---|---|
| off R1 `if let Some(s) = x.checked_add(y) { return s; }` | ✗ postcondition `i32::MIN <= (x as int) + (y as int) <= i32::MAX ==> r == (x as int) + (y as int),` · ✘ `r == old(x) + old(y)` |
| probe `assert((x as int) + (y as int) > i32::MAX);` | ✗ unknown |
| probe `assert((x as int) + (y as int) > i32::MAX \|\| (x as int) + (y as int) < i32::MIN);` | ✓ known |

Both probes sit after the step, where only the `None` case arrives. The first fails: the sum may
have gone below `i32::MIN`. The function picks the end by the sign of `x`.

### When a chain of checked steps is exact

**R2 · a `?` chain** changes the **goal list**: each `?` is an exit returning `None`, and the
`ensures` must hold there. So "this step overflowed" must imply "the final value does not fit".
That is true only when the later steps cannot bring an out-of-range value back into range. For
`x + y + z`: with `y >= 0` the first sum can only overflow upward, and with `z >= 0` adding `z`
keeps it above `i32::MAX`. Drop either and a sum that overflowed can come back (`x + y` just
below `i32::MIN`, then `z = 1`). Placeholders: `x, y, z: i32`, the first sum `s: i32`.

| Experiment | Verifier |
|---|---|
| off R2 `y >= 0,` | ✗ postcondition `r is Some <==> i32::MIN <= (x as int) + (y as int) + (z as int) <= i32::MAX,` · ✘ `r is Some` |
| off R2 `z >= 0,` | ✗ postcondition `r is Some <==> i32::MIN <= (x as int) + (y as int) + (z as int) <= i32::MAX,` · ✘ `r is Some` |
| probe `assert(s == (x as int) + (y as int));` | ✓ known |

Both errors point at the `let s = x.checked_add(y)?;` line: the `?` exit is where the `None` is
wrong. Unsigned chains of `*` then `+` are exact for free, since an addend is never negative
(E047). With signed values, `a * b` overflowing and `c` of the opposite sign is exactly this case.

### Back to the narrow type

**R3 · a range test before a narrowing cast** changes the **context**. After
`if t < i32::MIN as i64 || t > i32::MAX as i64 { return None; }`, the verifier knows
`i32::MIN <= t <= i32::MAX`, and there `t as i32` keeps the value. Without the test the cast's
value is unknown (E044). Placeholders: `t: i64`, the result `r: Option<i32>`.

| Experiment | Verifier |
|---|---|
| off R3 `return None;` | ✗ postcondition `r is Some <==> i32::MIN <= t <= i32::MAX,` · ✗ postcondition `r is Some ==> r->0 == t,` |
| probe `assert(i32::MIN <= t <= i32::MAX);` | ✓ known |

Without the step the note "value may be out of range of the target type" appears under the
cast.

### Worked combinations

**W1 · R1 + R2 + R3:** `(x + y) * z` for `x, y, z: i32`, `None` exactly when the result does not
fit `i32`. The `i32` chain is wrong: with `z == 0` the result `0` fits even when `x + y` overflows.
So the work is done one size up, in `i64`. The sum cannot overflow there, but the product can
reach `2^63`, so it goes through `checked_mul`. Its `None` exit is right with no proof: a product
outside `i64`'s range is far outside `i32`'s, and nothing comes after it. Then R3's range test and
the cast back.

| Experiment | Verifier |
|---|---|
| probe `return x.checked_add(y)?.checked_mul(z);` | ✗ postcondition `r is Some <==> i32::MIN <= ((x as int) + (y as int)) * (z as int) <= i32::MAX,` · ✘ `r is Some` |
| probe `let bad = (x as i64 + y as i64) * (z as i64);` | ✗ overflow `let bad = (x as i64 + y as i64) * (z as i64);` · ✘ `clip(i64, clip(i64, x) + clip(i64, y)) * clip(i64, z) < 9223372036854775808` |
| probe `assert(t == ((x as int) + (y as int)) * (z as int));` | ✓ known |
| off W1 `if t < i32::MIN as i64 \|\| t > i32::MAX as i64 { return None; }` | ✗ postcondition `r is Some <==> i32::MIN <= ((x as int) + (y as int)) * (z as int) <= i32::MAX,` · ✗ postcondition `r is Some ==> r->0 == ((x as int) + (y as int)) * (z as int),` |

The exercise is the same plan with `a * b + c` on `i64`, one size up in `i128`: there the
multiply comes first and the add second, so both go through checked operations, and neither `?`
exit needs a proof.

## Traps

- **An `i64` chain `a.checked_mul(b)?.checked_add(c)` is not exact** (R2): `a * b = 2^63`
  overflows `i64`, but `2^63 + (-1)` fits. Its `?` exit returns `None` for an answer that exists.
- **A signed `None` has two causes** (R1): too large or too small. Do not assume which.
- **Plain `*` in `i128` needs a bound first.** `(a as i128) * (b as i128) + (c as i128)` is safe
  (`|a * b| <= 2^126`), but the verifier does not multiply bounds by itself: it reports a possible
  overflow on both operations. The checked chain avoids that; so does a
  `by (nonlinear_arith)` bound on `a * b` before it (E046).
- **`t as i64` of an `i128` is exact only after a range test** (R3). Without one, the cast's value
  is unknown and both `ensures` clauses fail.
- **Parenthesise casts in comparisons.** `(x as int) + (y as int) <= i32::MAX` parses; a bare
  `x as int < …` does not (Verus reads `int<` as the start of a generic type).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `x + y` on a signed type, or `None` if it leaves the range | `x.checked_add(y)` (also `checked_mul`) | R1 |
| what a signed `None` arm knows | `x + y > i32::MAX \|\| x + y < i32::MIN` | R1 |
| unwrap a checked step or return `None` | `let s = x.checked_add(y)?;` | R2 |
| a chain whose `None` exits are right | later steps cannot bring an overflowed value back; else go one size up | R2 |
| a product of two `i64` with no overflow obligation | `(a as i128).checked_mul(b as i128)?` | R1, W1 |
| back to the narrow type | `if t < i32::MIN as i64 \|\| t > i32::MAX as i64 { return None; } Some(t as i32)` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
