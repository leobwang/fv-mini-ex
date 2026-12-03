# H013 · Montgomery reduction and multiplication (R = 2^64): cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`/`u128`, `as int`, `spec fn`,
`proof fn`, a `proof { }` block inside an exec fn; E083 (`/` and `%` by a literal are exact, and a
narrowing cast keeps a value that provably fits); M021 (`assert … by (nonlinear_arith) requires …`,
and multiplying out a product of a sum). R1, R5 and R8 recall them. **New here:** the `wrapping_mul`
spec; moving `% m` through a product (`lemma_mul_mod_noop_left/right`) and regrouping it
(`lemma_mul_is_associative`); dropping a multiple of the modulus (`lemma_mod_multiples_vanish`,
also with a negative multiplier); an overflow budget that comes from a bound on the modulus
(`n < 2^63`) when there is no wider type; proving a postcondition from milestone lemmas called in
exec code.

**Symbols.** `x mod k` is `x % k`, the remainder in `[0, k)`. `a ≡ b (mod n)` means
`a % n == b % n`. `R = 2^64` (`0x1_0000_0000_0000_0000`). `n` is the odd modulus, `1 < n < 2^63`.
`ninv` is Montgomery's `N'`: `n * ninv ≡ -1 (mod R)`, written `(n * ninv) % R ==
0xFFFF_FFFF_FFFF_FFFF` (that is `R - 1`). `R^-1` is the inverse of `R` mod `n` (it exists
because `n` is odd); the spec never writes it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree. For a postcondition, fix the clause under `failed this postcondition`, not every `✘` |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H013` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause | the lemma call that supplies the missing fact: a mod-of-product fact (R3, R4), a dropped multiple (R7, R8). Fix the clause under `failed this postcondition`, not every `✘` |
| precondition not satisfied (at a call of your milestone lemma or of `redc`) | one of that lemma's `requires` is not known at the call | an earlier step: a missing lemma call (`u * 2^64 == s` needs `lemma_redc_divisible` first), or a reduce-then-cast (R1) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type | bound the product first (R5); here the budget comes from `n < 2^63` |
| assertion failed (on a plain `assert`) | the fact is not known at that point | the lemma that supplies it (R3, R4, R7) or a `nonlinear_arith` step (R5, R8) |
| assertion failed (on a `by (nonlinear_arith)` assert) | the listed `requires` do not imply it: the block sees nothing else | add the missing fact (a bound on `d`, `n > 0`) to its `requires` |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast (`t as u64`, `(u - n) as u64`) of a value not known to fit; its value is then unknown | reduce first (`t % 0x1_0000_0000_0000_0000`), or prove the bound before the cast (R1) |
| note: function body check: not all errors may have been reported | Verus stopped listing failures in that function (here: without `lemma_redc_bound`, with `s >> 64`, and in `mont_mul` without its step), so more clauses may be unproved | fix the listed errors and rerun, or pass `--multiple-errors N` to see more at once |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is a part not proved | for a postcondition, start from the clause under `failed this postcondition`: the tree can mark other `ensures` `✘` too |

In the trees Verus writes the function's parameters as `old(x)`; `clip(u64, e)` is `e` cut to
`u64`'s range (the value an exec cast or operation produces); `tmp%` (and `tmp%%` in a chained
comparison such as `1 < n < …`) is an intermediate value Verus named. Literals are decimal:
`4294967296` is 2^32, `9223372036854775808` is 2^63, `18446744073709551616` is 2^64,
`18446744073709551615` is 2^64 - 1, and `340282366920938463463374607431768211456` is 2^128.
`a * b % c` means `(a * b) % c`: `*`, `/` and `%` bind equally tight, from the left.
`✗ overflow` is this file's short name for Verus's "possible arithmetic underflow/overflow".

---

## Part 1 · `redc`

Statement: for `t < n * R`, return the `r < n` with `r * R ≡ t (mod n)`, i.e. `t * R^-1 mod n`.
REDC computes it with no division by `n`: `m = ((t mod R) * ninv) mod R`; then `t + m * n` is a
multiple of `R`, because `m * n ≡ (t mod R) * ninv * n ≡ -(t mod R) (mod R)`; `u = (t + m * n) / R`
is below `2n` and `u * R ≡ t (mod n)`; one conditional `u - n` brings it below `n`. The overflow
budget: `t < n * R` and `m * n < R * n`, so `t + m * n < 2 * n * R < 2^128` because `n < 2^63`.
The sum is a `u128`, Rust's widest integer, so the bound on `n` is the only way to make it fit.
Four milestones split the proof: divisibility, the bound, the congruence, and the subtraction.

### Exec words

**R1 · `(x % 0x1_0000_0000) as u32`** changes the **context**: a narrowing cast keeps the value only
when Verus can show it fits, and `x % K` by a literal `K` is known to be below `K` (E083). The bare
truncation `x as u32` has an unknown value: it is **not** known to be `x % 2^32`, and Verus adds
the note "value may be out of range of the target type". The same rule covers the exercise's last
casts: `u as u64` and `(u - n as u128) as u64` keep their values once `u < 2n < 2^64` is known.
Placeholders: `x: u64`, the low half `r: u32` (`let mut r: u32 = 0;` first, so the off experiment
still compiles).

| Experiment | Verifier |
|---|---|
| off R1 `r = (x % 0x1_0000_0000) as u32;` | ✗ postcondition `r == x % 0x1_0000_0000` |
| probe `r = x as u32;` | ✗ postcondition `r == x % 0x1_0000_0000` |
| probe `assert(x as u32 == x % 0x1_0000_0000);` | ✗ unknown |
| probe `assert((x / 0x1_0000_0000) as u32 == x / 0x1_0000_0000);` | ✓ known |

**R2 · `x.wrapping_mul(y)`** changes the **context**: its result is `(x * y) % 2^32` for `u32`
(`% 2^64` for `u64`), the exact product reduced. It adds no overflow goal, unlike an exec `x * y`.
In the exercise, `m = tl.wrapping_mul(ninv)` is `(tl * ninv) % 2^64` with no step.
Placeholders: `x y: u32`.

| Experiment | Verifier |
|---|---|
| probe `r = x * y;` | ✗ overflow `r = x * y;` · ✘ `x * y < 4294967296` |
| off R2 `r = x.wrapping_mul(y);` | ✗ postcondition `r == (x * y) % 0x1_0000_0000` |

### Products modulo a literal

**R3 · `lemma_mul_mod_noop_left(x, y, m);` and `lemma_mul_mod_noop_right(x, y, m);`** (vstd,
`use vstd::arithmetic::div_mod::…;`, require `m > 0`) change the **context**: afterwards
`((x % m) * y) % m == (x * y) % m`, and `(x * (y % m)) % m == (x * y) % m`. Verus does not move
`% m` in or out of a product by itself, even for a literal `m`: a product of two variables is an
opaque term to it. Placeholders: `x y: int`, `m = 0x1_0000_0000`.

| Experiment | Verifier |
|---|---|
| probe `assert((x * y) % 0x1_0000_0000 == ((x % 0x1_0000_0000) * y) % 0x1_0000_0000);` | ✗ unknown |
| off R3 `lemma_mul_mod_noop_left(x, y, 0x1_0000_0000);` | ✗ postcondition `(x * y) % 0x1_0000_0000 == ((x % 0x1_0000_0000) * (y % 0x1_0000_0000)) % 0x1_0000_0000` |
| off R3 `lemma_mul_mod_noop_right(x % 0x1_0000_0000, y, 0x1_0000_0000);` | ✗ postcondition `(x * y) % 0x1_0000_0000 == ((x % 0x1_0000_0000) * (y % 0x1_0000_0000)) % 0x1_0000_0000` |

The probe sits before both calls.

**R4 · `lemma_mul_is_associative(a, b, c);`** (`use vstd::arithmetic::mul::lemma_mul_is_associative;`)
changes the **context**: afterwards `a * (b * c) == (a * b) * c`. Verus knows `p * q == q * p` but
does not regroup a product of three terms, so a fact about `b * c` says nothing about
`(a * b) * c` until this call. Placeholders: `a b c: int` with `b * c == 7`.

| Experiment | Verifier |
|---|---|
| probe `assert((a * b) * c == a * (b * c));` | ✗ unknown |
| off R4 `lemma_mul_is_associative(a, b, c);` | ✗ postcondition `(a * b) * c == 7 * a` |

Once `b * c` is a known literal, `a * 7` is linear and Verus finishes alone. The exercise has the
same last step: after R3 and R4, `(ninv * n) % R` is the literal `R - 1`, and
`((t % R) * (R - 1) + t) % R == 0` needs nothing more.

### The overflow budget

**R5 · a product bound by `nonlinear_arith`** changes the **goal list**: exec `x + y * d` adds the
goal that the sum fits, and Verus does not multiply bounds by itself. One step bounds the product.
The block sees only its own `requires` and the type range of each machine-typed variable in it
(`y: u32` gives `y < 2^32`), not the function's `requires`: list `d < 0x8000_0000` there (M021).
Placeholders: `x: u64` below `2^63`, `y d: u32` with `d < 2^31`.

| Experiment | Verifier |
|---|---|
| probe `assert(y * d < 0x8000_0000_0000_0000);` | ✗ unknown |
| probe `assert(y * d < 0x8000_0000_0000_0000) by (nonlinear_arith);` | ✗ unknown |
| off R5 `assert(y * d < 0x8000_0000_0000_0000) by (nonlinear_arith) requires d < 0x8000_0000;` | ✗ overflow `x + y as u64 * d as u64` · ✘ `tmp% + clip(u64, clip(u64, y) * clip(u64, d)) < 18446744073709551616` |

In the exercise the step is `m * n < 0x1_0000_0000_0000_0000 * n` (a variable times a literal on
the right, so linear afterwards). From it and `t < n * 2^64` Verus gets `t + m * n < 2 * n * 2^64`
alone, then `< 2^128` from `n < 2^63`, and `(t + m * n) / 2^64 < 2 * n` from the literal
division. In `mont_mul` the step is `a * b < n * 0x1_0000_0000_0000_0000`, from `a < n`, `b < n`,
`n < 2^63`.

### Dividing by R exactly

**R6 · `/` by a literal after `% K == 0`** changes the **context**: for a literal `K`,
`s == (s / K) * K + s % K` is known by itself, so once `s % K == 0` is known (a `requires`, or a
lemma's `ensures`) the division is exact: `(s / K) * K == s`. A shift `s >> 32` has no arithmetic
meaning for Verus. Placeholders: `s u: u64`, `K = 0x1_0000_0000`.

| Experiment | Verifier |
|---|---|
| off R6 `s % 0x1_0000_0000 == 0,` | ✗ postcondition `u * 0x1_0000_0000 == s` |
| probe `assert(s == (s / 0x1_0000_0000) * 0x1_0000_0000 + s % 0x1_0000_0000);` | ✓ known |
| probe `u = s >> 32;` | ✗ postcondition `u * 0x1_0000_0000 == s` |

In the exercise, `lemma_redc_divisible`'s `ensures` plays the role of the `requires`: after the
call, `u = s / 0x1_0000_0000_0000_0000` has `u * 2^64 == s` with no step.

### Congruence mod n

**R7 · `lemma_mod_multiples_vanish(k, x, d);`** (vstd, requires `d > 0`) changes the
**context**: afterwards `(d * k + x) % d == x % d`. Adding any multiple of `d` keeps the class mod
`d`, and `k` may be negative (`-k` subtracts the multiple). The lemma writes the product `d * k`;
the probe writes the same sum with `k * d` inside `%`, and Verus does not match it. When the sum
is a named value instead (`u * 2^64 == t + m * n` in a `requires`, as in `lemma_redc_congruent`),
the call `lemma_mod_multiples_vanish(m, t, n)` is enough. Placeholders: `x k d: int`, `d > 0`.

| Experiment | Verifier |
|---|---|
| off R7 `lemma_mod_multiples_vanish(k, x, d);` | ✗ postcondition `(x + d * k) % d == x % d` |
| probe `assert((x + k * d) % d == x % d);` | ✗ unknown |

**R8 · multiply out, then R7** changes the **context**: `(x + d) * y == d * y + x * y` needs
`nonlinear_arith` (M021's multiplying out), and then `d * y` is a multiple of `d` that R7 drops.
The exercise's `lemma_sub_keeps` is the same with `x - d` in place of `x + d`: write the product
as `n * (-k) + u * k` and call R7 with the negative multiplier `-k`. Placeholders: `x d y: int`,
`d > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert((x + d) * y == d * y + x * y);` | ✗ unknown |
| off R8 `assert((x + d) * y == d * y + x * y) by (nonlinear_arith);` | ✗ postcondition `((x + d) * y) % d == (x * y) % d` |
| off R8 `lemma_mod_multiples_vanish(y, x * y, d);` | ✗ postcondition `((x + d) * y) % d == (x * y) % d` |

### Worked combinations

**W1 · R2 + R3 + R4:** multiplying by an inverse mod `2^32` undoes a multiplication. With
`(n * inv) % K == 1`, `x.wrapping_mul(n).wrapping_mul(inv)` is `((x * n) % K * inv) % K`. R3 (left)
turns it into `(x * n * inv) % K`, R4 regroups it to `(x * (n * inv)) % K`, and R3 (right) to
`(x * ((n * inv) % K)) % K`, which is `x * 1 % K == x`. Each call is needed.

| Experiment | Verifier |
|---|---|
| off W1 `lemma_mul_mod_noop_left(x * n, inv as int, 0x1_0000_0000);` | ✗ postcondition `r == x` |
| off W1 `lemma_mul_is_associative(x as int, n as int, inv as int);` | ✗ postcondition `r == x` |
| off W1 `lemma_mul_mod_noop_right(x as int, n * inv, 0x1_0000_0000);` | ✗ postcondition `r == x` |

`lemma_redc_divisible` is this chain with `ninv * n ≡ -1` instead of `1`, the factors
`(t % R, ninv, n)`, and `t` added at the end.

**W2 · R1 + R6 + R7:** halve modulo an odd `d`: the `r < d` with `2 * r ≡ x (mod d)`. If `x` is odd,
`x + d` is even (`d` is odd); adding `d` keeps the class (R7 with `k = 1`); `/ 2` is exact on an even
number (R6); the quotient is below `d`, so it fits in `u32` (R1). The parity facts (`% 2` by a
literal) need no step.

| Experiment | Verifier |
|---|---|
| off W2 `lemma_mod_multiples_vanish(1, x as int, d as int);` | ✗ postcondition `(2 * r) % (d as int) == (x as int) % (d as int)` · ✘ `2 * r % old(d) == old(x) % old(d)` |

Montgomery's bit-serial form repeats this halving 64 times, so that `r * 2^64 ≡ t`. REDC does all
64 halvings in one step: `m * n` is the multiple of `n` that makes all 64 low bits of `t + m * n`
zero.

## Part 2 · `mont_mul`

Statement: for `a, b < n`, return the `r < n` with `r * R ≡ a * b (mod n)`, i.e. `redc(a * b)`. For
numbers in Montgomery form (`a = x * R mod n`, `b = y * R mod n`), `r` is `x * y * R mod n`, the
product in Montgomery form. The only new fact is the bound `a * b < n * R` (R5), which `redc`'s
`requires` needs and which also discharges the overflow goal of `a as u128 * b as u128`. Two `u64`
values always have a product below `2^128`, but Verus does not multiply their bounds by itself.
Without the step: "precondition not satisfied" on `redc`'s `t < n * 0x1_0000_0000_0000_0000` and
"possible arithmetic underflow/overflow" on the product, after the note "not all errors may have
been reported".

## Traps

- **`t as u64` has an unknown value.** Reduce first: `(t % 0x1_0000_0000_0000_0000) as u64` (R1).
  With the bare cast, the call of `lemma_redc_divisible` fails "precondition not satisfied" on its
  `m == …`, and Verus adds the out-of-range note at the cast.
- **`s >> 64` has no arithmetic meaning.** Divide by the literal `0x1_0000_0000_0000_0000` (R6).
  With the shift, `u`'s value is unknown, and the first error is "postcondition not satisfied" with
  `failed this postcondition` under `r < n` (its second span, "at the end of the function body",
  covers the whole `if`/`else`); then "precondition not satisfied" on `lemma_redc_congruent`'s
  `u * 0x1_0000_0000_0000_0000 == t + m * n`, and the out-of-range note at `(u - n as u128) as u64`.
- **The sum `t + m * n` overflows u128 without the budget.** Verus does not multiply `m < 2^64` by
  `n < 2^63`; call `lemma_redc_bound` (one R5 step) before the exec sum. Without it both the product
  and the sum get "possible arithmetic underflow/overflow", and Verus adds "not all errors may have
  been reported" (fix these two and rerun).
- **Divisibility first.** `u * 2^64 == s` follows from the literal division only once
  `s % 2^64 == 0` is known (R6), so call `lemma_redc_divisible` before `lemma_redc_congruent`;
  otherwise the latter's `requires` is "not satisfied".
- **One `nonlinear_arith` call does not prove divisibility.** Stated as one step, the
  `lemma_redc_divisible` fact runs out of resources (also at a higher rlimit). Chain the vstd lemmas
  (W1) and let Verus finish once `(ninv * n) % R` is a literal.
- **Factor order inside `%`.** `lemma_mod_multiples_vanish(k, x, d)` states `(d * k + x) % d`; a goal
  with `k * d` written directly inside `%` is not matched (R7's probe). Put the sum in a named
  equation, or write the product in the lemma's order.
- **Subtracting `n` is a negative multiple.** `lemma_mod_multiples_vanish` accepts `-k` (R8).
- **When a postcondition fails, fix the clause under `failed this postcondition`, not every `✘`.**
  Without `lemma_redc_congruent` the tree marks `r < old(n) ✔` and the congruence `✘`, but in other
  problems (M021) it marks a clause that holds `✘` too. The clause under `failed this
  postcondition` is the one to fix.
- **No wider type.** `u128` is Rust's widest integer, so the bound `n < 2^63` is the only thing
  that keeps `t + m * n` inside it. The `nonlinear` attribute is banned: the products are the lesson.
- **Finish with the conditional subtraction, not `u % n`.** The spec states only the value, so
  `(u % n as u128) as u64` plus a mod lemma would pass too, but it is the division by `n` that REDC
  exists to avoid. One subtraction suffices because `u < 2n` (`lemma_redc_bound`), and R8 keeps the
  class.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the low word of a `u128` | `(t % 0x1_0000_0000_0000_0000) as u64` (never `t as u64`) | R1 |
| a product mod `2^64` in exec code | `x.wrapping_mul(y)`: Verus knows `(x * y) % 2^64` | R2 |
| move `% m` into or out of a product | `lemma_mul_mod_noop_left(x, y, m);` / `lemma_mul_mod_noop_right(x, y, m);` | R3 |
| regroup `(a * b) * c` | `lemma_mul_is_associative(a, b, c);` | R4 |
| an exec product fits | `assert(m * n < 0x1_0000_0000_0000_0000 * n) by (nonlinear_arith) requires 0 <= m < 0x1_0000_0000_0000_0000, 0 < n;` | R5 |
| exact division by `2^64` | `s / 0x1_0000_0000_0000_0000` after `s % 0x1_0000_0000_0000_0000 == 0` is known | R6 |
| drop a multiple of `d` mod `d` | `lemma_mod_multiples_vanish(k, x, d);` gives `(d * k + x) % d == x % d` | R7 |
| `(x - d) * k ≡ x * k (mod d)` | `assert((x - d) * k == d * (-k) + x * k) by (nonlinear_arith);` then R7 with `-k` | R8 |
| multiply by an inverse mod `2^32` / `2^64` | R3 left, R4, R3 right | W1 |
| `a * b < n * 2^64` for `mont_mul` | `assert(a * b < n * 0x1_0000_0000_0000_0000) by (nonlinear_arith) requires a < n, b < n, n < 0x8000_0000_0000_0000;` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
