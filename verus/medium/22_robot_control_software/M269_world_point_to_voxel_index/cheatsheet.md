# M269 · World point to voxel index with floor semantics: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `i32`/`u32`/`usize`, `Option`, `proof fn`,
`proof { … }` blocks, arithmetic in spec code on `int`. **New here:** exec signed `/` and `%` by a
variable against the spec's floor division (E037 is the warm-up, with divisor 2); proving that a value
you computed is a quotient; bounds on products and on quotients; decoding an array index with `/` and
`%`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M269` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply that clause | in `axis_key`, the converse lemma (R4); at a `None` or `Some`, the missing range test (R7) |
| requires not satisfied (pointing into the `requires` of an `assert … by (nonlinear_arith)`) | that fact is not known where the `assert` stands | the equation of the division (R3), or an earlier bound (R5) |
| assertion failed on an `assert … by (nonlinear_arith)` | the fact does not follow from the facts in its own `requires`; nothing else was used | add the missing fact to its `requires` (R5), or check the signs (R2) |
| precondition not satisfied at `lemma_multiply_divide_lt(n, d, m)` | `n < d * m` is not known there, with the brackets as written | prove the bound on `n` first (R6) |
| precondition not satisfied at `lemma_fundamental_div_mod_converse(…)` | the remainder you passed is not known to be in `0 .. d`, or the equation is not known | prove the range first (R5) |
| possible arithmetic underflow/overflow | an exec `+`, `-` or `*` may leave its type's range | bound the product (R5) |
| note: function body check: not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus listed only the first failures of that function | fix the listed ones and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees `old(x)` is the parameter as passed, `clip(usize, e)` is a cast, and `tmp%` and `tmp%%`
are values Verus has no name for. A product bound is checked twice, for 32-bit and 64-bit `usize`.

---

## Part 1 · `axis_key`

Statement: along one axis the voxels have `res` mm each and voxel 0 starts at coordinate `o`. Return the
number of the voxel that holds coordinate `p`: the difference `p - o` divided by `res` and rounded down.
It is negative when `p` is below `o`.

### Two divisions with the same sign `/`

**R1 · exec `x / d` on a signed type** rounds toward zero, while the spec's `/` by a positive number
rounds down. An `ensures q == x as int / d as int` therefore puts a floor in the **goal**. The two agree
for `x >= 0`, and the verifier knows that without help, also for a variable `d`. For `x < 0` they agree
only when the division is exact. Placeholders: `x: i32`, `d: i32` with `d > 0`.

| Experiment | Verifier |
|---|---|
| off R1 `x >= 0,` | ✗ postcondition `q == x as int / d as int` |
| probe `let e = -7i32 / 2; assert(e == -3);` | ✓ known |
| probe `assert(-7int / 2 == -4);` | ✓ known |

**R2 · exec `x / d` and `x % d` of a negative `x`** put this in the **context**: they are the quotient
and the remainder of `-x`, both negated. So the exec remainder lies in `-d < r <= 0`, unlike the spec's
`x % d`, which lies in `0 .. d`. The equation that ties `q`, `r` and `x` together is not known yet (R3).
Placeholders: `x: i32` with `x < 0`, `d: i32` with `d > 0`, `q = x / d`, `r = x % d`.

| Experiment | Verifier |
|---|---|
| off R2 `x < 0,` | ✗ postcondition `-d < r <= 0` |
| probe `assert(q == -((-x) / d as int) && r == -((-x) % d as int));` | ✓ known |
| probe `assert(r == x as int % d as int);` | ✗ unknown |
| probe `assert(x == d * q + r);` | ✗ unknown |

### Quotient and remainder by a variable

**R3 · `lemma_fundamental_div_mod(x, d);`** (from `vstd::arithmetic::div_mod`) changes the **context**:
`x == d * (x / d) + x % d` becomes known. For a variable `d` the verifier knows the range of the
remainder but not this equation. The arguments are `int`s and may be negative: write `x as int`.
Placeholders: `x: u32`, `d: u32` with `d > 0`, `q = x / d`, `r = x % d`.

| Experiment | Verifier |
|---|---|
| off R3 `proof { lemma_fundamental_div_mod(x as int, d as int); }` | ✗ assertion `assert(x == d * q + r);` |
| probe `assert(r < d);` | ✓ known |

**R4 · `lemma_fundamental_div_mod_converse(x, d, q, r);`** goes the other way. It adds its `requires`,
`0 <= r < d` and `x == q * d + r`, to the **goal list**. Afterwards `x / d == q` and `x % d == r` are in
the **context**. That proves that a value you computed is the spec's quotient: pass it as `q`, and pass
what is left over, `x - q * d`, as `r`. Here `x` and `q` may be negative, `r` may not. Placeholders:
`q: int`, `d: int` with `d >= 5`, the remainder 4.

| Experiment | Verifier |
|---|---|
| off R4 `lemma_fundamental_div_mod_converse(q * d + 4, d, q, 4);` | ✗ postcondition `(q * d + 4) / d == q` |
| probe `lemma_fundamental_div_mod_converse(q * d + 4, d, q, d + 4);` | ✗ precondition `lemma_fundamental_div_mod_converse(q * d + 4, d, q, d + 4);` |

### Products

**R5 · `assert(P) by (nonlinear_arith) requires A, B;`** adds to the **goal list**: first `A` and `B`,
from what is known at that point, then `P` from `A` and `B` alone. Afterwards `P` is in the **context**.
The verifier does not bound a product of two variables from bounds on its factors, so both
the range of a leftover `x - q * d` and an exec `*` of two variables need such a step. Give both ends of both factors. Placeholders: `w: usize`, `h: usize`, both
at most 1000.

| Experiment | Verifier |
|---|---|
| off R5 `assert(w * h <= 1000 * 1000) by (nonlinear_arith) requires 0 <= w <= 1000, 0 <= h <= 1000;` | ✗ overflow `w * h` · ✘ `w * h < 4294967296` · ✘ `w * h < 18446744073709551616` |
| probe `assert(w * h <= 1000 * 1000) by (nonlinear_arith);` | ✗ unknown |
| probe `assert(w * h <= 900 * 900) by (nonlinear_arith) requires 0 <= w <= 900, 0 <= h <= 900;` | ✗ unknown |

The first probe fails although the function's `requires` give both bounds: inside `by (nonlinear_arith)`
they are not visible. The second one fails with "requires not satisfied": the product bound does follow
from `w, h <= 900`, but those are not known at that point.

### Worked combination

**W1 · R3 + R4 + R5:** how many boxes of `d` items hold `n` items. The spec asks for
`(n + d - 1) / d`, which is not the quotient the code computes. The equation for the code's quotient
(R3) gives the range of the leftover `s` of the spec's quotient (R5), and the converse lemma turns that
into the spec's `/` (R4). Placeholders: `n: u32`, `d: u32`, `q = n / d`, `r = n % d`, the result `c`.

| Experiment | Verifier |
|---|---|
| off W1 `lemma_fundamental_div_mod(n as int, d as int);` | ✗ assertion `assert(n == d * q + r);` |
| probe `assert(0 <= s < d);` | ✗ unknown |
| probe `assert(c == (n + d - 1) / d as int);` | ✗ unknown |
| off W1 `lemma_fundamental_div_mod_converse(n + d - 1, d as int, c as int, s);` | ✗ postcondition `c == (n + d - 1) / d as int` |

The exercise has the same three steps, but its dividend is negative: the equation comes from the
negated dividend (R2, R3), and the result is adjusted down instead of up.

---

## Part 2 · `voxel_index`

Statement: `m` is a box of `m.nx * m.ny * m.nz` cubic voxels with edge `m.res` mm, whose corner is the
point `m.o`. The key of a point `p` is its voxel number on each axis, as in Part 1. If the key components
lie in `0 .. m.nx`, `0 .. m.ny` and `0 .. m.nz`, return the array entry `x + nx * (y + ny * z)`;
otherwise return `None`. The entry multiplies variables, so it needs R5 again, twice.

### From signed to `usize`

**R7 · `k as usize` of a signed `k`** equals `k` only when `k >= 0`; otherwise its value is unknown. An
early `return None` for a negative `k` puts `k >= 0` in the **context** of the lines after it, and adds
"`None` is right here" to the **goal list**. Placeholders: `k: i32`, `n: usize`.

| Experiment | Verifier |
|---|---|
| off R7 `if k < 0 { return None; }` | ✗ postcondition `None => !(0 <= k < n),` · ✘ `u == old(k)` |
| probe `assert(u == k);` | ✓ known |

---

## Part 3 · `voxel_key`

Statement: given an array entry `i < m.nx * (m.ny * m.nz)`, return the key `(x, y, z)` inside the map with
`x + nx * (y + ny * z) == i`.

**R6 · `lemma_multiply_divide_lt(n, d, m);`** (from `vstd::arithmetic::div_mod`) adds its `requires`,
`0 < d` and `n < d * m`, to the **goal list**. Afterwards `n / d < m` is in the **context**. For a variable
`d` the verifier does not find this bound by itself. `m` may be any `int` expression, also a product.
Placeholders: `n d m: int`.

| Experiment | Verifier |
|---|---|
| off R6 `lemma_multiply_divide_lt(n, d, m);` | ✗ postcondition `n / d < m` |
| probe `assert(n / d < m);` | ✗ unknown |
| probe `lemma_multiply_divide_lt(n, d, m - 1);` | ✗ precondition `lemma_multiply_divide_lt(n, d, m - 1);` |

**W2 · R3 + R6:** locker `i` stands in a wall of `h` rows with `w` lockers each. Its row is `i / w` and
its column `i % w`. The equation (R3) puts the two back together, and `i < w * h` gives `row < h` (R6).
Placeholders: `i w h: usize`.

| Experiment | Verifier |
|---|---|
| probe `assert(row < h);` | ✗ unknown |
| off W2 `lemma_fundamental_div_mod(i as int, w as int);` | ✗ postcondition `rc.1 + w * rc.0 == i` |
| off W2 `lemma_multiply_divide_lt(i as int, w as int, h as int);` | ✗ postcondition `rc.0 < h` · ✘ `rc.0 < old(h)` |

The exercise splits twice, because its index has three digits: the quotient of the first split is the
input of the second.

## Traps

- **Truncation looks right in tests with positive coordinates.** Only points below the corner show the
  bug: they land in voxel 0 instead of off the map (R1).
- **Do not adjust every negative dividend.** An exact division, such as `-200 / 100`, is already the
  floor. The exec remainder tells the two cases apart (R2).
- **The exec remainder of a negative dividend is not positive.** A test `r > 0` never fires there (R2).
- **`a.div_euclid(b)` is floor division for `b > 0`, but Verus has no specification for it:**
  "`core::num::impl&%2::div_euclid` is not supported".
- **`x as int < y` does not parse** ("expected `,`"): write `(x as int) < y`.
- **A negative `i32` cast to `usize` is not a small number** (R7). Test the sign before the cast.
- **Brackets in products matter.** `a * b * c` is `(a * b) * c`, and the verifier does not know that it
  equals `a * (b * c)`. Pass `lemma_multiply_divide_lt` the grouping that is already known (R6).
- **A bound on an outer product needs the inner one first** (R5): the outer assert's `requires` mentions
  the inner product.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| floor division in a contract | `ensures q == x as int / d as int` with `d > 0` | R1 |
| exec `x / d`, `x % d` for `x < 0` | `-((-x) / d)`, `-((-x) % d)`; the remainder is in `-d < r <= 0` | R2 |
| `x == d * (x / d) + x % d` | `lemma_fundamental_div_mod(x as int, d as int);` | R3 |
| "my `q` is the spec's `x / d`" | show `0 <= x - q * d < d`, then `lemma_fundamental_div_mod_converse(x, d, q, x - q * d);` | R4 |
| an exec product cannot overflow | `assert(w * h <= W * H) by (nonlinear_arith) requires 0 <= w <= W, 0 <= h <= H;` | R5 |
| `n / d < m` from `n < d * m` | `lemma_multiply_divide_lt(n as int, d as int, m as int);` | R6 |
| signed to `usize` | `if k < 0 { return None; }` first, then `k as usize` | R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
