# M022 · Euclidean division for i64: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `i32`/`u32`, `as int`, `spec fn`,
`proof fn`, `Option` results with `r is None` and `r matches Some(…) ==> …`; E081 (the magnitude of
a signed `x` as `(-(x + 1)) as u64 + 1`, because `-x` overflows at the minimum and a negative
`x as u64` has no known value); M021 (`lemma_fundamental_div_mod` and
`assert … by (nonlinear_arith) requires …`). R2 and R3 recall M021's two. **New here:** what exec
`/` on a signed type requires and what Verus then knows (R1); floor division of a negative
dividend through `|x| - 1 = -(x + 1)` (R3); building a negative result that may reach the minimum
without casting `2^31` or `2^63` (R4); flipping the sign of a quotient for a negative divisor, and
why `-q` cannot overflow once `MIN / -1` is excluded (R5).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree. For a postcondition, fix the clause marked `failed this postcondition`, not every `✘` |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M022` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied on an exec signed `x / d` (tree `x.div_req(d)`) | `d != 0` and `!(x == MIN && d == -1)` are not both known there | exclude both cases first (R1); in the exercise this is the `None` test |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause | fix that clause only, even when the tree marks other parts ✘. Usually a missing fact about a product: the div-mod equation (R2), a multiplied-out identity (R3), or the sign flip (R5) |
| possible arithmetic underflow/overflow on `-e` | the negation may hit the minimum, whose negation does not fit | prove `e > MIN` (R5), or negate something smaller and subtract 1 afterwards (R4) |
| possible division by zero (unsigned `ua / ub`) | `ub != 0` is not known: often `ub` came from a cast whose value is unknown | compute `ub` so its value is known (E081's route) |
| requires not satisfied (on a fact in a `nonlinear_arith` `requires` list) | that fact is not known at this point | establish it first: the lemma call (R2) and the shift (R3) for `a == ub * q + m`, the `None` test for `ub >= 2 \|\| a != i64::MIN` |
| note: recommendation not met: value may be out of range of the target type | a cast whose operand may not fit, so its value is unknown | make the operand's range known at the cast (R4, E081) |

In the trees Verus writes the function's parameters as `old(a)`, `old(b)`. It writes a negation
`-e` as `0 - e`, or as `tmp% - e` when `e` contains a cast (read both as `-e`). A cast whose value
it may not know is `clip(T, e)`: `e` forced into the range of `T`, unknown when it does not fit.
Range bounds are decimal: `2147483648` is `2^31` and `9223372036854775808` is `2^63`, so
`0 - q < 9223372036854775808` reads "`-q` fits in `i64`". A chained comparison such as
`0 <= m < abs(b as int)` is expanded into `let tmp%% = …` lines, so `tmp%% <= tmp%%` is its
`0 <= m` half. `✗ overflow` below is short for Verus's "possible arithmetic underflow/overflow".
When a postcondition fails, the tree lists the parts of that clause it could not prove, which may
include parts that are true but unproved: the clause under `failed this postcondition` is the one
to fix.

---

## Part 1 · `div_rem_euclid`

Statement: for any `a, b: i64`, return `Some((q, m))` with `a == b * q + m` and
`0 <= m < abs(b)`, where `abs(x)` is `|x|`. That pair is unique: `q` is `a / |b|` rounded down,
with its sign flipped when `b < 0`, and `m` is never negative (`-7 == 2 * (-4) + 1`,
`7 == (-2) * (-3) + 1`). It is what spec `/` and `%` on `int` compute. Return `None` exactly when
no such pair fits in `i64`: `b == 0`, or `a == i64::MIN` and `b == -1`, where `q` would be `2^63`.
The first `ensures` (`r is None <==> …`) forces both directions, so `None` for any other input fails
too. `checked_div_euclid`, `checked_rem_euclid` and `i128` are banned.

### Signed division

**R1 · exec `x / d` on a signed type** changes the **goal list**: it adds the goal
`d != 0 && !(x == MIN && d == -1)`, reported as "precondition not satisfied". `MIN / -1` is
`2^31` for `i32` (`2^63` for `i64`) and does not fit. After the division the **context** gains
almost nothing: exec signed `/` truncates toward zero (`-7 / 2 == -3`), while spec `/` rounds so that
the remainder is nonnegative (`-7 / 2 == -4`). Verus links the exec `q` to spec `x / d` only when
`x >= 0` and `d > 0`. For `d < 0` it does not even know the sign of `q`, and it does not know the
div-mod equation. So in the exercise, the `None` test uses R1's condition, but the division itself
happens on magnitudes in `u64`. Placeholders: `x d: i32`, `q = x / d`.

| Experiment | Verifier |
|---|---|
| off R1 `!(x == i32::MIN && d == -1),` | ✗ precondition `let q = x / d;` |
| probe `assert(d > 0 && x >= 0 ==> q == x / d);` | ✓ known |
| probe `assert(d < 0 && x >= 0 ==> q <= 0);` | ✗ unknown |
| probe `assert(d > 0 ==> x == d * q + x % d);` | ✗ unknown |

The naive exercise body, `Some((a / b, a % b))` after the `None` test, fails "postcondition not
satisfied" on the `r matches Some((q, m)) ==> …` clause, with `old(a) == old(b) * q + m ✘` and
`tmp%% <= tmp%% ✘` (`0 <= m`). The second is false for `a = -7`, `b = 2` (`m == -1`); the first is
true there but unknown to Verus.

### Quotient and remainder on unsigned words

**R2 · `lemma_fundamental_div_mod(x as int, d as int);`** (vstd, `use
vstd::arithmetic::div_mod::lemma_fundamental_div_mod;`, requires `d != 0`) changes the **context**:
afterwards `x == d * (x / d) + x % d` is known. On unsigned words Verus knows by itself only bounds
on each part (`x % d < d`, `x / d <= x`), not how they add up to `x`. As in M021, write products in
the lemma's order, divisor first: `d * q`. Placeholders: `x d: u32`, `d > 0`, `q = x / d`,
`m = x % d`, result `(q, m)`.

| Experiment | Verifier |
|---|---|
| probe `assert(x == d * q + m);` | ✗ unknown |
| off R2 `lemma_fundamental_div_mod(x as int, d as int);` | ✗ postcondition `x == d * r.0 + r.1` · ✘ `old(x) == old(d) * r.0 + r.1` |

The probe sits before the lemma call. `r.1 < d` holds without the lemma: Verus knows `x % d < d`.

### A negative dividend

**R3 · `assert(d * (-q1 - 1) == -(d * q1) - d) by (nonlinear_arith);`** changes the **context**.
For `x < 0`, divide `x1 = -x - 1` (that is `|x| - 1`, which is `>= 0`) instead. When
`x1 == d * q1 + r1` with `0 <= r1 < d`, then `x == d * (-q1 - 1) + (d - 1 - r1)`, and
`0 <= d - 1 - r1 < d` again. So the floor quotient of a negative `x` is `-q1 - 1` and its remainder
`d - 1 - r1`, with no case split on `r1 == 0`. The only nonlinear fact is multiplying out
`d * (-q1 - 1)`, which Verus does not do by itself; the rest is linear. The identity holds for all
values, so the step needs no `requires`. Placeholders: `x d q1 r1: int`, `-x - 1 == d * q1 + r1`.

| Experiment | Verifier |
|---|---|
| probe `assert(d * (-q1 - 1) == -(d * q1) - d);` | ✗ unknown |
| off R3 `assert(d * (-q1 - 1) == -(d * q1) - d) by (nonlinear_arith);` | ✗ postcondition `x == d * (-q1 - 1) + (d - 1 - r1)` |

Why `-x - 1` and not `-x`: `-x` overflows at the minimum, while `-(x + 1)` lies in
`0 ..= i32::MAX` and its cast to `u32` is exact (E081).

### Building a result that may be the minimum

**R4 · `-(q1 as i32) - 1`** changes the **goal list**. `q1 as i32` is exact only where
`q1 <= i32::MAX` is known; otherwise its value is unknown (`clip(i32, q1)`), and the negation may
overflow. Verus knows `q1 = x1 / d <= x1` by itself, so a bound on `x1` is enough: here a
`requires`, in the exercise the fact that `-(a + 1)` came from an `i64`. Then `-(q1 as i32) - 1`
reaches `i32::MIN` with no overflow, when `q1 == i32::MAX`. The tempting
`-((q1 + 1) as i32)` casts `2^31` in exactly that case. Placeholders: `x1 d: u32`, `d > 0`,
`q1 = x1 / d`, result `q == -(x1 / d) - 1`.

| Experiment | Verifier |
|---|---|
| off R4 `x1 <= 0x7FFF_FFFF,` | ✗ overflow `-(q1 as i32) - 1` · ✗ postcondition `q == -(x1 / d) - 1` · ✘ `0 - clip(i32, q1) < 2147483648` |
| probe `assert(q1 <= x1);` | ✓ known |
| probe `let bad: i32 = -((q1 + 1) as i32);` | ✗ overflow `let bad: i32 = -((q1 + 1) as i32);` · ✘ `tmp% - clip(i32, clip(u32, q1 + 1)) < 2147483648` |

In the exercise the case is `a == i64::MIN`, `b == 1`: `ua = 2^63 - 1`, `uq = 2^63 - 1`, and the
answer `q == i64::MIN`.

### A negative divisor

**R5 · flipping the sign of a quotient** changes the **goal list**, then the **context**. When
`x == e * q` for the magnitude `e = |d|` of a negative divisor `d`, the answer for `d` is `-q`,
since `(-e) * (-q) == e * q`. Two facts about products, each one `nonlinear_arith` step:

- `-q` adds the overflow goal `q != i32::MIN`. It follows from `x == e * q` only with the range of
  `x`: for `e >= 2`, `e * i32::MIN` is below `i32::MIN`; for `e == 1` it needs `x != i32::MIN`.
  In the exercise that is the `None` test's `!(a == i64::MIN && b == -1)`, and the step's
  `requires` also lists the remainder's range `0 <= m < ub`.
- `-e * (-q) == e * q` carries the equation over to `-e`. In the exercise, with `b == -ub`, it is
  `b * (-q) == ub * q`, with `b == -ub` in its `requires`: the block does not see how `ub` was
  computed.

Placeholders: `x: i32`, `e: u32 >= 1`, `q: i32`, `x == e * q`, result `p == -q`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(q > i32::MIN) by (nonlinear_arith) requires x == e * q, e >= 1, e >= 2 \|\| x != i32::MIN;` | ✗ overflow `-q` · ✘ `0 - q < 2147483648` |
| off R5 `assert(-e * (-q) == e * q) by (nonlinear_arith);` | ✗ postcondition `x == -e * p` |

### Worked combinations

**W1 · R2 + R3 + R4:** the floor of `x / d` for any `x: i32` and `d: u32 > 0`, as the `q` with
`d * q <= x < d * q + d`. For `x >= 0` divide `x` itself (R2). For `x < 0` divide
`x1 = -(x + 1)`, then shift (R3), and build `-(q1 as i32) - 1` (R4).

| Experiment | Verifier |
|---|---|
| off W1 `lemma_fundamental_div_mod(x0 as int, d as int);` | ✗ postcondition `d * q <= x` · ✗ postcondition `x < d * q + d` · ✘ `old(d) * q <= old(x)` · ✘ `old(x) < old(d) * q + old(d)` |
| off W1 `lemma_fundamental_div_mod(x1 as int, d as int);` | ✗ postcondition `d * q <= x` · ✗ postcondition `x < d * q + d` · ✘ `old(d) * q <= old(x)` · ✘ `old(x) < old(d) * q + old(d)` |
| off W1 `assert(d * (-q1 - 1) == -(d * q1) - d) by (nonlinear_arith);` | ✗ postcondition `d * q <= x` · ✗ postcondition `x < d * q + d` · ✘ `old(d) * q <= old(x)` · ✘ `old(x) < old(d) * q + old(d)` |

**W2 · E081 + R2 + R5:** `x >= 0` divided by a negative `d: i32`, as `(q, m)` with
`x == d * q + m` and `0 <= m < -d`. Take the magnitude `ud` of `d` (E081), divide in `u32` (R2), and
flip the quotient (R5). Here the quotient is `>= 0`, so `-q` cannot overflow and only the second
R5 step is needed.

| Experiment | Verifier |
|---|---|
| off W2 `lemma_fundamental_div_mod(ux as int, ud as int);` | ✗ postcondition `x == d * r.0 + r.1` · ✘ `old(x) == old(d) * r.0 + r.1` |
| off W2 `assert(d * (-q) == ud * q) by (nonlinear_arith) requires d == -ud;` | ✗ postcondition `x == d * r.0 + r.1` · ✘ `old(x) == old(d) * r.0 + r.1` |

The exercise runs W1 (on `i64` and `u64`, with the magnitude `ub` of `b` as divisor) and then, for
`b < 0`, the flip of W2 with both R5 steps, since a negative dividend can give `q == i64::MIN`.

## Traps

- **Exec `a / b` and `a % b` on `i64` truncate.** `-7 / 2 == -3` and `-7 % 2 == -1` in Rust, while
  the spec wants `-4` and `1`. For `b < 0` Verus knows nothing about the exec result (R1).
  Divide magnitudes in `u64`.
- **`-b` overflows at `i64::MIN`**, and a negative `b as u64` has an unknown value (then
  `ua / ub` fails "possible division by zero"). Use E081's `(-(b + 1)) as u64 + 1`, which gives
  `2^63` for `b == i64::MIN`.
- **`-a` overflows at `i64::MIN` too.** For `a < 0` divide `-(a + 1)` (that is `|a| - 1`) and
  shift the result by one (R3): `q = -uq - 1`, `m = ub - 1 - um`. No case split on `um == 0` is
  needed.
- **`-((uq + 1) as i64)` casts `2^63`** when `a == i64::MIN` and `b == 1`. Write
  `-(uq as i64) - 1` (R4).
- **The `None` cases are exactly two.** `b == 0`, and `a == i64::MIN` with `b == -1`. Testing only
  `b == 0` leaves `-q` unprovable for `b == -1` ("requires not satisfied" on
  `ub >= 2 || a != i64::MIN`); returning `None` for more inputs breaks the `<==>`.
- **`nonlinear_arith` sees only its `requires`.** The flip needs `b == -ub` listed, and the
  `q > i64::MIN` step needs the equation, the remainder's range and the `None` test's fact (R5).
  Each listed fact must itself be known at that point.
- **`checked_div_euclid` and `checked_rem_euclid` are banned**: their vstd specs return
  `a / b` and `a % b` in spec (Euclidean) arithmetic, the whole answer. `div_euclid`,
  `rem_euclid` and `unsigned_abs` are not supported at this Verus version. `checked_div` and
  `checked_rem` are supported but truncate, as exec `/` and `%` do.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the two inputs with no `i64` answer | `b == 0 \|\| (a == i64::MIN && b == -1)` | R1 |
| `\|b\|` as `u64`, also for `i64::MIN` | `if b > 0 { b as u64 } else { (-(b + 1)) as u64 + 1 }` | E081 |
| the equation `ua == ub * (ua / ub) + ua % ub` | `proof { lemma_fundamental_div_mod(ua as int, ub as int); }` | R2 |
| floor quotient and remainder of a negative `a` | divide `ua = (-(a + 1)) as u64`; then `-uq - 1` and `ub - 1 - um` | R3 |
| multiply out `ub * (-uq - 1)` | `assert(ub * (-uq - 1) == -(ub * uq) - ub) by (nonlinear_arith);` | R3 |
| a negative `i64` that may be `i64::MIN` | `-(uq as i64) - 1` (never `-((uq + 1) as i64)`) | R4 |
| `-q` fits | `assert(q > i64::MIN) by (nonlinear_arith) requires a == ub * q + m, 0 <= m < ub, ub >= 2 \|\| a != i64::MIN;` | R5 |
| the answer for `b == -ub` | `assert(b * (-q) == ub * q) by (nonlinear_arith) requires b == -ub;`, then `(-q, m)` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
