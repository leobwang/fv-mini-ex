# E148 · Orientation test in i64 without overflow: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, `if` with an early `return`,
`i32`/`i64`, structs and enums, `spec fn`. **New here:** widening signed values before arithmetic,
two-sided bounds on a product of signed values with `by (nonlinear_arith)`, and an enum result
specified by `r is V <==> P`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E148` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow, tree `… < 2147483648` (2^31) | the operation is computed in `i32` and may not fit | widen the operands to `i64` first (R1) |
| possible arithmetic underflow/overflow on a `*`, tree `… < 9223372036854775808` (2^63) | the operation is computed in `i64`; the default solver does not multiply the bounds of the factors | bound the product with `by (nonlinear_arith)` before computing it (R2) |
| the same error on the `+` or `-` of two products | the range of one of the products is not known | one bound per product (W1) |
| assertion failed, on a `by (nonlinear_arith)` assert | its own `requires` do not imply the bound | restate both ends of the range of both factors (R2) |
| requires not satisfied | a fact in the assert's `requires` is not known at that point | check the claimed range of the factor against the function's `requires` |
| postcondition not satisfied, on `r is V <==> …` | some return gives the wrong variant for its case, or a case has no return of its own | test the sign before returning (R3) |

In the ✔/✘ tree `old(v)` is the parameter `v` as passed in, and `tmp%%` stands for an operand of a
chained comparison such as `-K <= f * v <= K`: the first `✘` is its left half, the second its right
half.

---

## Part 1 · `orient`

Statement: three points `o`, `a`, `b` of the plane, each a `Pt` with `i32` coordinates `x` (to the
right) and `y` (up) in mm, all within `±(2^30 - 1)`. Standing at `o` and facing `a`, return `Ccw`
when `b` is on the left (a counterclockwise turn), `Cw` when it is on the right (clockwise), and
`Collinear` when it is on the line through `o` and `a`. The answer is the sign of the cross product
`cross(o, a, b) = (a.x - o.x) * (b.y - o.y) - (a.y - o.y) * (b.x - o.x)`, an exact `int` in the
spec. The code computes it in `i64`, without `i128`. For example `o = (0, 0)`, `a = (1, 0)`,
`b = (0, 1)` gives `1 * 1 - 0 * 0 = 1 > 0`, so `Ccw`. If `o == a` there is no direction to face;
the cross product is 0 and the answer is `Collinear`.

### Computing in a wider type

**R1 · the widening cast `x as i64`** of an `i32` changes the **goal**. Exec `x - y` must fit the
type it is computed in. In `i32` the difference of two arbitrary values may not fit. The cast keeps
the value, negative ones included, and in `i64` every such difference fits, by linear reasoning
alone. Casting the result, `(x - y) as i64`, is too late: the `i32` subtraction and its overflow goal
come first. Placeholders: `x, y: i32`, the difference `d: i64`.

| Experiment | Verifier |
|---|---|
| probe `assert((-5i32) as i64 == -5);` | ✓ known |
| off R1 `let (x, y) = (x as i64, y as i64);` | ✗ overflow `(x - y) as i64` · ✘ `-2147483648 <= x - y` · ✘ `x - y < 2147483648` |
| probe `assert(-0x1_0000_0000 < x - y < 0x1_0000_0000);` | ✓ known |

### Bounding a product of signed values

**R2 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal**: `F` is proved by a
separate prover that reasons about products of variables, which the default solver does not do. That
prover sees **only** its own `requires` `A` and the types of the variables; the function's `requires`
are restated in `A`. For **signed** factors both ends count. Two very negative factors have a huge
positive product, so upper bounds alone prove nothing. `A` gives a lower and an upper bound for each
factor, and `F` bounds the product on both sides, because exec `f * v` has an overflow goal at each
end of `i64`. Placeholders: a force `f` and a speed `v`, both `i64` within `±10^6`; their product is
the power, negative when the motor brakes.

| Experiment | Verifier |
|---|---|
| probe `assert(-1_000_000_000_000 <= f * v <= 1_000_000_000_000);` | ✗ unknown |
| probe `assert(f * v <= 1_000_000_000_000) by (nonlinear_arith) requires f <= 1_000_000, v <= 1_000_000;` | ✗ unknown |
| off R2 `assert(-1_000_000_000_000 <= f * v <= 1_000_000_000_000) by (nonlinear_arith) requires -1_000_000 <= f <= 1_000_000, -1_000_000 <= v <= 1_000_000;` | ✗ overflow `f * v` · ✘ `-9223372036854775808 <= f * v` · ✘ `f * v < 9223372036854775808` |

The first probe is the plain `assert`. The second has upper bounds only: it is false for
`f = v = -10^7`, which its `requires` allow.

### An enum result

**R3 · `ensures r is A <==> P, r is B <==> Q`** on an enum result changes the **goal list**: every
return proves every clause, for the variant it returns. `r is A` says that `r` is the variant `A`.
Returning `A` needs `P` and `!Q`, and returning the third variant needs `!P` and `!Q`, so the third
variant needs no clause of its own. Each return sits behind the test that supplies its facts.
Placeholders: a wheel speed `v: i64` and the guide's enum `Motion` (`Forward`, `Backward`, `Stopped`).

| Experiment | Verifier |
|---|---|
| probe `return Motion::Stopped;` | ✗ postcondition `m is Forward <==> v > 0,` · ✗ postcondition `m is Backward <==> v < 0,` |
| off R3 `return Motion::Backward;` | ✗ postcondition `m is Backward <==> v < 0,` · ✘ `m is Backward == (old(v) < 0)` |
| probe `assert(v == 0);` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R3:** is a target ahead of the robot or behind it? The sign of the dot product
`hx * tx + hy * ty` decides, where `(hx, hy)` is the heading vector and `(tx, ty)` the vector from the
robot to the target. Widen the four values (R1), bound **each** product on its own (R2), then add.
A sum of two products is linear in the products, so from the two bounds the solver gets the range
of the sum by itself. Then test the sign (R3). Placeholders: `i32` components within `±10^9`, widened
to `p, q, r, s: i64`; the guide's enum `Side` (`Ahead`, `Behind`, `Abeam`: exactly sideways).

| Experiment | Verifier |
|---|---|
| off W1 `assert(-1_000_000_000_000_000_000 <= p * q <= 1_000_000_000_000_000_000) by (nonlinear_arith) requires -1_000_000_000 <= p <= 1_000_000_000, -1_000_000_000 <= q <= 1_000_000_000;` | ✗ overflow `let d = p * q + r * s;` · ✘ `p * q < 9223372036854775808` |
| off W1 `assert(-1_000_000_000_000_000_000 <= r * s <= 1_000_000_000_000_000_000) by (nonlinear_arith) requires -1_000_000_000 <= r <= 1_000_000_000, -1_000_000_000 <= s <= 1_000_000_000;` | ✗ overflow `let d = p * q + r * s;` · ✘ `r * s < 9223372036854775808` |
| probe `assert(-2_000_000_000_000_000_000 <= p * q + r * s <= 2_000_000_000_000_000_000);` | ✓ known |

Without one of the bounds Verus reports two errors on that line: the product itself, and the
addition that uses it. The exercise has the same shape, with coordinate differences as factors and
a subtraction between the products.

## Traps

- **The range `2^30 - 1` is what makes `i64` enough.** A coordinate difference is then strictly
  within `±2^31`, a product strictly within `±2^62`, and a difference of two products strictly
  within `±2^63`. At the full `i32` range it is false: `o = (-2^31, -2^31)`, `a = (2^31 - 1, -2^31)`,
  `b = (-2^31, 2^31 - 1)` have cross product `(2^32 - 1)^2`, about `2^64`.
- **Widen before the multiplication** (R1). In this range the differences also fit `i32`, so
  `(a.x - o.x) as i64` verifies too. A product computed in `i32` does not: "possible arithmetic
  underflow/overflow", with `ux * vy < 2147483648` marked `✘`.
- **Bound both ends** (R2). With upper bounds only, the nonlinear assert fails: two negative
  factors can have a large positive product.
- **One bound per product** (W1). A single nonlinear assert about the whole `ux * vy - uy * vx`
  leaves the overflow errors on both products, since each multiplication has its own goal.
- **Mind the order of the factors in the formula.** Swapping `Ccw` and `Cw`, or the two products,
  gives a mirror image: "postcondition not satisfied" on both clauses.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a difference of two `i32` values that cannot overflow | `x as i64 - y as i64` | R1 |
| bound a product of signed values | `assert(-K <= f * v <= K) by (nonlinear_arith) requires -A <= f <= A, -B <= v <= B;` with `K = A * B` | R2 |
| the type limits as literals | `0x8000_0000` is 2^31, `0x4000_0000_0000_0000` is 2^62 | R2 |
| specify a three-way answer | `ensures r is A <==> P, r is B <==> Q` | R3 |
| return by sign | `if d > 0 { … } else if d < 0 { … } else { … }` | R3 |
| a sum or difference of two products | one bound per product, then `+` or `-` with no help | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
