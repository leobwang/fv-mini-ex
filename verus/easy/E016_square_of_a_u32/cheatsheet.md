# E016 · Square of a u32: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: exec `fn` with `requires`/`ensures`, `u16`/`u32`/`u64`, `assert`.
**New here:** overflow goals on exec arithmetic, the widening cast `as u64`, and
`assert(F) by (nonlinear_arith) requires A;` for a bound on a product.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E016` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow (on a `+` of two `u32`) | the result may not fit the type the operation is computed in | widen the operands first (R1); casting the result is too late |
| possible arithmetic underflow/overflow (on a `*`) | the default solver does not multiply bounds, so it cannot show the product fits | bound the product first with `by (nonlinear_arith)` (R2) |
| assertion failed (on a plain `assert` about a product) | the default solver does not reason about products of variables | add `by (nonlinear_arith) requires …` (R2) |
| assertion failed (on a `by (nonlinear_arith)` assert) | its own `requires` (and the variables' types) do not imply the bound; the function's `requires` are not visible there | restate the needed bounds in the assert's `requires` (R2) |

The ✔/✘ tree under an overflow error lists the two ends of the range: `0 <= …` and
`… < 4294967296` (2^32, for `u32`) or `… < 18446744073709551616` (2^64, for `u64`). `clip(u64, e)`
is `e` cast to `u64`; here it is just `e`.

---

## Part 1 · `square`

Statement: for `x: u32`, return `r: u64` with `r == x * x`, the exact integer product (at most
`(2^32 - 1)^2 < 2^64`, so it always fits a `u64`).

### Computing in a wider type

**R1 · the widening cast `a as u64`** changes the **goal**. Exec arithmetic adds an overflow goal:
the result must fit the type the operation is computed in. `a + a` on a `u32` is computed in `u32`
and may overflow. After `let a = a as u64;` (same value, now a `u64`) it is computed in `u64`, where
it fits. Casting the result instead, `(a + a) as u64`, is too late: the `u32` addition and its
overflow goal come first. A sum of widened values fits by linear reasoning alone, with no help.
Placeholders: `a: u32`, the result `r: u64` with `r == 2 * a`.

| Experiment | Verifier |
|---|---|
| off R1 `let a = a as u64;` | ✗ overflow `(a + a) as u64` · ✘ `a + a < 4294967296` |
| probe `assert(a + a <= 2 * u32::MAX);` | ✓ known |

### Bounding a product

**R2 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal**: `F` is proved by a
separate prover that reasons about products of variables. The default solver does not: from
`w <= 10^6` and `h <= 10^6` it cannot get `w * h <= 10^12`, so a plain `assert` fails and the exec
`w * h` reports an overflow. The nonlinear prover sees **only** its own `requires` `A` and the types
of the variables in `F`. The function's `requires` are not visible to it, so they are restated.
Afterwards `F` is known in the function, and it covers the overflow goal of `w * h`.
Placeholders: `w, h: u64` with `requires w <= 1_000_000, h <= 1_000_000`, the product `w * h`.

| Experiment | Verifier |
|---|---|
| probe `assert(w * h <= 1_000_000_000_000);` | ✗ unknown |
| probe `assert(w * h <= 1_000_000_000_000) by (nonlinear_arith);` | ✗ unknown |
| off R2 `assert(w * h <= 1_000_000_000_000) by (nonlinear_arith) requires w <= 1_000_000, h <= 1_000_000;` | ✗ overflow `w * h` · ✘ `w * h < 18446744073709551616` |

The second probe fails even though the function says `w <= 1_000_000`: without its own `requires`
the nonlinear prover knows only that `w` and `h` are `u64`.

### Worked combinations

**W1 · R1 + R2 with three factors:** the volume `a * b * c` of a box with `u16` sides, in `u64`.
Widen first (R1). `x * y * z` is `(x * y) * z`: two exec multiplications, so two overflow goals,
and one bound for each (R2). A bound on the whole product says nothing to the default solver about
the inner `x * y`. Stated on the `u16` variables themselves, a bound needs no `requires`: their
types already say `a, b <= 0xFFFF`.

| Experiment | Verifier |
|---|---|
| probe `assert(a * b <= 0xFFFF * 0xFFFF) by (nonlinear_arith);` | ✓ known |
| off W1 `assert(x * y <= 0xFFFF * 0xFFFF) by (nonlinear_arith) requires x <= 0xFFFF, y <= 0xFFFF;` | ✗ overflow `x * y * z` · ✘ `x * y < 18446744073709551616` |
| off W1 `assert(x * y * z <= 0xFFFF * 0xFFFF * 0xFFFF) by (nonlinear_arith) requires x <= 0xFFFF, y <= 0xFFFF, z <= 0xFFFF;` | ✗ overflow `x * y * z` · ✘ `clip(u64, x * y) * z < 18446744073709551616` |

The exercise has a single multiplication, so it needs one bound, on the widened value.

## Traps

- **Casting the result is too late** (R1). `(x * x) as u64` multiplies in `u32` and fails with an
  overflow error (`x * x < 4294967296` marked `✘`). Widen `x` first.
- **The default solver does not multiply bounds.** `(x as u64) * (x as u64)` fails with an overflow
  error even though the square always fits a `u64`, and a plain `assert` of the bound fails too.
  One `by (nonlinear_arith)` assert fixes it (R2).
- **The nonlinear prover forgets everything but its `requires`** (R2). On the widened `y = x as u64`
  the type only says `y < 2^64`, so `requires y <= u32::MAX` is needed; without it the assert fails.
- **Not forced by the checker:** the same bound stated on the `u32` argument itself,
  `assert(x * x <= u64::MAX) by (nonlinear_arith);`, needs no `requires`, because the type of `x`
  already says `x <= u32::MAX` (as in W1's probe). Either form is fine.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| compute with a `u32` in `u64` | `let y = x as u64;` before the operation | R1 |
| a sum that cannot overflow | `(a as u64) + (b as u64)` | R1 |
| bound a product of bounded values | `assert(w * h <= K) by (nonlinear_arith) requires w <= A, h <= B;` | R2 |
| bound a product of narrow-typed values | `assert(a * b <= 0xFFFF * 0xFFFF) by (nonlinear_arith);` (`a, b: u16`) | W1 |
| a product of three factors | one bound for `x * y`, one for `x * y * z` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
