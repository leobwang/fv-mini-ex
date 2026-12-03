# H012 · Inverse mod 2^32 by Newton–Hensel lifting: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `u16`/`u32`, `as int`,
spec arithmetic on `int`; spec `/` and `%` on `int` (for `m > 0`: `0 <= x % m < m`); E040 (ghost
parameters `Ghost(k): Ghost<T>`); E043 (wrapping methods); E050 (`assert … by (bit_vector)
requires …`); M021 (`lemma_fundamental_div_mod`, `assert … by (nonlinear_arith) requires …`).
R1–R3 recall those. **New here:** the vstd `div_mod` lemmas that move `%` through a product
(`lemma_mul_mod_noop_right`), drop a multiple of the modulus (`lemma_mod_multiples_vanish`,
`lemma_small_mod`) and pass to a smaller modulus (`lemma_mod_mod`); a lifting proof split into
milestones; a ghost bound handed from one call to the next.

**Notation.** Write `a ≡ b (mod m)` for `a % m == b % m`: `a` and `b` leave the same remainder
modulo `m`. The **inverse of `n` modulo `2^32`** is the `r` in `0 .. 2^32` with `n * r ≡ 1
(mod 2^32)`. It exists exactly when `n` is odd. **Newton–Hensel lifting** turns an inverse modulo
`pk` into one modulo `pk * pk`: if `n * x ≡ 1 (mod pk)`, then `x' = x * (2 - n * x)` satisfies
`n * x' ≡ 1 (mod pk * pk)`. It is Newton's method for the root of `f(x) = 1/x - n`, and the
proof below is two lines of algebra.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree. For a postcondition, fix the clause under `failed this postcondition` |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H012` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause | fix the clause under `failed this postcondition`, not every `✘` in the tree. Usually a `div_mod` lemma call is missing (R4, R5, R6) or a product was not multiplied out (R3) |
| precondition not satisfied (at a call, pointing at one `requires` of the callee) | the callee's `requires` at these arguments is not known here | establish it first: `lemma_odd_square(n)` before the first `newton_step`, `pk * pk > 1` before `lemma_mod_multiples_vanish`, the right ghost value (R7). A vstd lemma's `requires` is shown in `arithmetic/div_mod.rs`, with `0 < tmp%` in the tree when it is a modulus that must be positive |
| requires not satisfied (on a fact in the `requires` of a `by (nonlinear_arith)` step) | that fact is not known at this point | call `lemma_fundamental_div_mod` first, so `p == pk * k + 1` is known (R3) |
| possible arithmetic underflow/overflow | an exec `*` or `-` may leave `u32` | use `wrapping_mul` / `wrapping_sub` (R1): the exercise computes modulo `2^32` on purpose |
| assert_nonlinear_by: Resource limit (rlimit) exceeded | `nonlinear_arith` gave up | a smaller step, or `bit_vector` for a fact about low bits (R2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` marks a part not proved | for a postcondition, start from the clause under `failed this postcondition`: when one clause fails, the tree can mark others ✘ that hold |

In the trees Verus writes the function's parameters as `old(n)`, and literals in decimal:
`4294967296` is `2^32` and `4294967295` is `2^32 - 1`. `n * r % 4294967296` means
`(n * r) % 2^32`: `*`, `/` and `%` bind equally tight, from the left. `clip(u16, e)` is the exec
value of `e` as a `u16`, and `tmp%` is an intermediate value Verus named. `0 - x` is how it writes
`-x`. `✗ overflow` in the rows below is short for "possible arithmetic underflow/overflow",
which covers both directions.

---

## Part 1 · `inv_mod_2_32`

Statement: for odd `n: u32`, return `r` with `(n * r) % 0x1_0000_0000 == 1`, the product taken
over `int`. That `r` is unique below `2^32`, so the spec says exactly which value to return. The
milestones build one Newton step, `newton_step(n, x, Ghost(pk))`, from four lemmas. The ghost `pk`
is how many low bits are already right (as a modulus: `pk = 2^bits`).

### The wrapping arithmetic

**R1 · `x.wrapping_mul(y)`, `x.wrapping_sub(y)`** change the **context**: on `u16` their results are
`(x * y) % 0x1_0000` and `(x - y) % 0x1_0000`, the exact `int` result reduced into `0 .. 2^16`. On
`u32`, as in the exercise, the modulus is `0x1_0000_0000`. They add no overflow goal. With a
**literal** modulus the verifier also drops an inner `%` by itself (the second probe). Use: each
`requires` of `lemma_wrapped_step` is one wrapping result, and `mont_neg_inv` negates with
`0u32.wrapping_sub(x)`. Placeholders: `a b c: u16`, `r` pre-declared so the off experiment still
compiles.

| Experiment | Verifier |
|---|---|
| probe `let bad: u16 = a - b * c;` | ✗ overflow `let bad: u16 = a - b * c;` · ✘ `0 <= tmp% - clip(u16, b * c)` |
| off R1 `r = a.wrapping_sub(b.wrapping_mul(c));` | ✗ postcondition `r == (a - (b * c) % 0x1_0000) % 0x1_0000,` |
| probe `assert(r == (a - b * c) % 0x1_0000);` | ✓ known |

The first probe fails twice on the same line: `b * c` may overflow, and `a - b * c` may go below 0
(the tree's `0 <= …`, an underflow).

### The base case

**R2 · `assert(F) by (bit_vector) requires A;`** changes the **goal**: `F` is proved by the
bit-vector solver from `A` alone. It settles facts about the low bits of a product of words, such
as `% 4` of `a * b`, which `nonlinear_arith` runs out of resources on. In `bit_vector`, `a * b` on
`u16` is the exact product and does not wrap (the second probe), so the fact carries over to the
`int` product in the `ensures`. Use: `lemma_odd_square`, `n * n ≡ 1 (mod 4)` for odd `n`, so
`x0 = n` starts the lifting with 2 correct bits. Placeholders: `a b: u16` with `a % 4 == 3`,
`b % 4 == 3`.

| Experiment | Verifier |
|---|---|
| probe `assert((a * b) % 4 == 1) by (nonlinear_arith) requires a % 4 == 3, b % 4 == 3;` | ✗ out of resource `assert((a * b) % 4 == 1) by (nonlinear_arith) requires a % 4 == 3, b % 4 == 3;` |
| probe `assert(a * b >= a) by (bit_vector) requires b > 0;` | ✓ known |
| off R2 `assert((a * b) % 4 == 1) by (bit_vector) requires a % 4 == 3, b % 4 == 3;` | ✗ postcondition `(a * b) % 4 == 1,` |

`bit_vector` cannot prove the whole exercise: four Newton steps in one `bit_vector` assert, or one
step from 8 to 16 correct bits (modulus `2^8` to `2^16`), run out of resources. That is why the
lifting is proved over `int`.

### The lifting algebra

**R3 · `assert(E) by (nonlinear_arith) requires x == d * k + 1;`** after
**`lemma_fundamental_div_mod(x, d)`** changes the **context**: `E`, a product multiplied out,
becomes known. The lemma (requires `d != 0`) gives `x == d * (x / d) + x % d`; with `x % d == 1`
and `k = x / d` that is `x == d * k + 1`. Before the lemma it is unknown (the first probe). The
`nonlinear_arith` step sees only its `requires`, and each listed fact is first a goal there, so the
lemma comes first. Without it the step fails with "requires not satisfied" (the exercise's
checkpoint). Use: in `lemma_hensel`, with `p == pk * k + 1`, `p * (2 - p)` multiplied out as
`(pk * pk) * (…) + 1`, a multiple of `pk * pk` plus 1. Also `n * (x * s) == (n * x) * s` in
`lemma_wrapped_step` and `n * (-x) == -(n * x)` in `mont_neg_inv`, both with no `requires`.
Placeholders: `x d: int` with `d > 0`, `x % d == 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(x == d * k + 1);` | ✗ unknown |
| probe `assert(x * x == d * (d * k * k + 2 * k) + 1);` | ✗ unknown |
| off R3 `assert(x * x == d * (d * k * k + 2 * k) + 1) by (nonlinear_arith) requires x == d * k + 1;` | ✗ postcondition `x * x == d * (d * (x / d) * (x / d) + 2 * (x / d)) + 1,` |

The second probe is the same fact without `nonlinear_arith`: the ordinary solver does not multiply
out `(d * k + 1) * (d * k + 1)`.

**R4 · `lemma_mod_multiples_vanish(j, b, m)` and `lemma_small_mod(b, m)`** change the **context**.
The first (requires `0 < m`) adds `(m * j + b) % m == b % m`: a multiple of `m` vanishes. The second
(requires `b < m`, with `m` a `nat`, hence `m as nat`) adds `b % m == b`. With a variable modulus
neither is known by itself. Together: anything of the form `m * j + 1` is `1` modulo `m`, for
`m > 1`. Use: in `lemma_hensel` with `m = pk * pk` and `j` the multiplier from R3, after proving
`pk * pk > 1` (a `nonlinear_arith` step with `requires pk > 1`). Placeholders: `a m j: int` with
`m > 1`, `a == m * j + 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(a % m == 1int % m);` | ✗ unknown |
| off R4 `lemma_mod_multiples_vanish(j, 1, m);` | ✗ postcondition `a % m == 1,` |
| off R4 `lemma_small_mod(1, m as nat);` | ✗ postcondition `a % m == 1,` |

The probe writes `1int`: in `1 % m` the literal's type is not inferred ("type annotations needed").

### From the wrapping results to the algebra

**R5 · `lemma_mul_mod_noop_right(x, y, m)`** (requires `0 < m`) changes the **context**: it adds
`(x * (y % m)) % m == (x * y) % m`, so a factor already reduced modulo `m` may be replaced by the
unreduced one. The verifier does not move `%` through a product by itself, even with a literal
modulus. Pick `x` and `y` so that the lemma's product is literally the term you have. Use:
`lemma_wrapped_step` calls it twice, once for each wrapped factor it unreduces (`x2`, then
`s`), and `mont_neg_inv` calls it once, for `r`. Placeholders: `x y: int`, modulus `0x1_0000`.

| Experiment | Verifier |
|---|---|
| off R5 `lemma_mul_mod_noop_right(x, y, 0x1_0000);` | ✗ postcondition `(x * (y % 0x1_0000)) % 0x1_0000 == (x * y) % 0x1_0000,` |

### From modulus 2^32 down to pk * pk

**R6 · `lemma_mod_mod(v, t, c)`** (requires `0 < t`, `0 < c`) changes the **context**: it adds
`(v % (t * c)) % t == v % t`. Reducing modulo a multiple of `t` first loses nothing modulo `t`. The
lemma speaks about the product `t * c`, so the larger modulus must be **known** to be `t * c`. In
the exercise the larger modulus is `2^32` and `t = pk * pk`. `lemma_fundamental_div_mod(2^32, t)`
with `2^32 % t == 0` makes `2^32` the product `t * (2^32 / t)` (W3). Placeholders: `v t c: int`
with `t > 0`, `c > 0`.

| Experiment | Verifier |
|---|---|
| off R6 `lemma_mod_mod(v, t, c);` | ✗ postcondition `(v % (t * c)) % t == v % t,` |

### Chaining the steps

**R7 · an exec helper with a `Ghost(k): Ghost<int>` parameter** changes the **goal list** at each
call. The caller picks `k` (here a literal), the callee's `requires` at that `k` become goals, and
its `ensures` at that `k` become known. A ghost bound handed from one call to the next works like a
loop invariant written out by hand: `r7_double`'s `ensures y <= 2 * k` at `k = 3` is the next
call's `requires x <= k` at `k = 6`. A wrong `k` fails the precondition (the probe). Use: four
`newton_step` calls with `pk` = `4`, `16`, `256`, `0x1_0000`. Verus evaluates the literal
requires `0x1_0000_0000int % (16 * 16) == 0` by itself. Placeholders: `x: u16` with `x <= 3`,
`r` pre-declared.

| Experiment | Verifier |
|---|---|
| probe `r = r7_double(y, Ghost(3));` | ✗ precondition `x <= k,` · ✘ `y <= 3` |
| off R7 `r = r7_double(y, Ghost(6));` | ✗ postcondition `r == 4 * x,` |

### Worked combinations

**W1 · R1 + R5:** a wrapped multiply-add on `u16` is the exact `a * (b + c)` reduced modulo `2^16`.
The wrapping specs give `(a * ((b + c) % 0x1_0000)) % 0x1_0000`; R5 removes the inner `%`. In the
exercise, `lemma_wrapped_step` does this twice with a regrouping (R3) in between.

| Experiment | Verifier |
|---|---|
| off W1 `lemma_mul_mod_noop_right(a as int, b + c, 0x1_0000);` | ✗ postcondition `r == (a * (b + c)) % 0x1_0000,` |

**W2 · R3 + R4:** the square of a number that is `1` modulo `d` is again `1` modulo `d` (`d > 1`).
Write `x == d * k + 1`, multiply out `x * x` as `d * (…) + 1`, and let the multiple of `d`
vanish. `lemma_hensel` has the same shape. There the multiple is of `pk * pk`, not `pk`, because
the error term `pk * k` is squared.

| Experiment | Verifier |
|---|---|
| off W2 `assert(x * x == d * (d * k * k + 2 * k) + 1) by (nonlinear_arith) requires x == d * k + 1;` | ✗ postcondition `(x * x) % d == 1,` |
| off W2 `lemma_mod_multiples_vanish(d * k * k + 2 * k, 1, d);` | ✗ postcondition `(x * x) % d == 1,` |

**W3 · R3 + R6 + R4:** from `v % m == 1` and `t` dividing `m` (`m % t == 0`, `t > 1`), `v % t == 1`.
`lemma_fundamental_div_mod(m, t)` makes `m` the product `t * (m / t)` that R6 needs. Without it,
`lemma_mod_mod`'s `requires 0 < m / t` is not known either.

| Experiment | Verifier |
|---|---|
| off W3 `lemma_fundamental_div_mod(m, t);` | ✗ postcondition `v % t == 1,` · ✗ precondition `lemma_mod_mod(v, t, m / t);` |
| off W3 `lemma_mod_mod(v, t, m / t);` | ✗ postcondition `v % t == 1,` |
| off W3 `lemma_small_mod(1, t as nat);` | ✗ postcondition `v % t == 1,` |

In the exercise, `newton_step` applies `lemma_mod_down` to both sides of the mod-`2^32` equation
from `lemma_wrapped_step`, then uses `lemma_hensel`'s fact modulo `pk * pk`.

## Part 2 · `mont_neg_inv`

Statement: for odd `n: u32`, return `r` with `(n * r) % 0x1_0000_0000 == 0xFFFF_FFFF`, that is,
`n * r ≡ -1 (mod 2^32)`. This is Montgomery's `N' = -n^(-1) mod 2^32`, which REDC (H013) needs
as a precondition. It takes no new entry. Negate the inverse with a wrapping subtraction from 0
(R1), take the `% 2^32` out of the product (R5), and turn `n * (-x)` into `-(n * x)` (R3). The
last step, from `(n * x) % 2^32 == 1` to `(-(n * x)) % 2^32 == 2^32 - 1`, needs nothing: with a
literal modulus Verus does it by itself.

## Traps

- **`x * (2 - n * x)` in plain `u32` overflows.** The product and the subtraction both leave `u32`.
  The algorithm computes modulo `2^32` on purpose: use `wrapping_mul` and `wrapping_sub` (R1).
- **The wrapping specs are exact, but only modulo `2^32`.** Every fact about a wrapped value is a
  fact about `% 0x1_0000_0000` of an `int` expression. `lemma_wrapped_step` turns three of them
  into one (R5).
- **`%` does not move through a product by itself,** even with a literal modulus. Each "reduce,
  then multiply" is one `lemma_mul_mod_noop_right` call (R5), with the product written exactly as
  in your term.
- **`nonlinear_arith` sees only its `requires`.** For the Hensel identity, list
  `p == pk * k + 1`. It must be known first, from `lemma_fundamental_div_mod(p, pk)` (R3).
- **Hensel lifts to `pk * pk`, not to `2^32`.** The facts live modulo different numbers.
  `lemma_mod_down` (R6) brings the mod-`2^32` equation down to `pk * pk`. That needs `pk * pk` to
  divide `2^32`, which is why the schedule `4, 16, 256, 2^16` squares exactly onto `2^32`.
  Starting from `x0 = n` modulo 8, the textbook's 3 → 6 → 12 → 24 → 48 bits, would need a last
  step whose target `2^32` is smaller than `pk * pk = 2^48`.
- **`bit_vector` does not scale.** It proves the base case (R2) but runs out of resources on the
  later steps: the lifting is proved over `int`.
- **`wrapping_neg` and `checked_neg` are not supported** at this Verus version (an error before
  verification). Negate with `0u32.wrapping_sub(x)`.
- **`1 % m` needs a type:** write `1int % m` in a spec expression where nothing else fixes the
  literal's type.
- **The `nonlinear` attribute is banned.** It would turn on nonlinear reasoning for a whole
  function; the exercise asks for the individual product steps.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `(n * x) % 2^32` and `(2 - v) % 2^32` in exec code | `n.wrapping_mul(x)`, `2u32.wrapping_sub(v)` | R1 |
| low bits of a product of words | `assert((n * n) % 4 == 1) by (bit_vector) requires n % 2 == 1;` | R2 |
| `p % pk == 1` as an equation | `lemma_fundamental_div_mod(p, pk);` gives `p == pk * (p / pk) + 1` | R3 |
| multiply out a product | `assert(E) by (nonlinear_arith) requires p == pk * k + 1;` | R3 |
| a multiple of `m` vanishes, `1 % m == 1` | `lemma_mod_multiples_vanish(j, 1, m); lemma_small_mod(1, m as nat);` | R4 |
| drop an inner `% m` inside a product | `lemma_mul_mod_noop_right(x, y, m);` gives `(x * (y % m)) % m == (x * y) % m` | R5 |
| pass to a divisor `t` of the modulus | `lemma_mod_mod(v, t, c);` gives `(v % (t * c)) % t == v % t` | R6 |
| make `2^32` the product `t * c` | `lemma_fundamental_div_mod(0x1_0000_0000, t);` with `0x1_0000_0000int % t == 0` | W3 |
| hand a bound from call to call | `let x = step(n, x, Ghost(16));` | R7 |
| negate modulo `2^32` | `0u32.wrapping_sub(x)` | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
