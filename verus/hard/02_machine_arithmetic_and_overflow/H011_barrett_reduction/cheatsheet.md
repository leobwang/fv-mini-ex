# H011 · Barrett reduction for a 64-bit word: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`/`u128`, `as int`, `spec fn`,
`proof fn`, lemma calls in `proof { }` blocks; M021 (`lemma_fundamental_div_mod` for a variable
divisor, `assert … by (nonlinear_arith) requires …`, multiplying out `(q + 1) * b`); E083 (a tight
product bound before a widened multiply, splitting by `/` by a literal). R1, R2, R3 and R5 recall
those on the shapes this exercise needs. **New here:** a literal dividend over a variable divisor
(`2^64 / n`, the `int` suffix); chaining two product brackets through a shared factor with one
`nonlinear_arith` step; exact narrowing of a `u128` quotient; remainder uniqueness with
`lemma_fundamental_div_mod_converse` (R4); a returned witness (the correction count) that pins
the algorithm.

**Barrett in one paragraph.** For a modulus `n > 1`, `mu = floor(2^64 / n)` is a fixed-point
reciprocal of `n` (64 fraction bits). For a word `x < 2^64`, `q = floor(x * mu / 2^64)` estimates
`floor(x / n)` from below, off by at most 1. So `x - q * n` lies in `[0, 2n)`, and subtracting `n`
once when it is `>= n` gives `x mod n`. Here `2^64` is 2 to the power 64, written
`0x1_0000_0000_0000_0000` in code (`^` is XOR in Rust and Verus).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree. For a postcondition, fix the clause under `failed this postcondition`, not every `✘` |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H011` checks that.
`✗ overflow` is this file's short name for Verus's "possible arithmetic underflow/overflow", which
covers both directions.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at that return the context does not imply that clause | usually a missing fact about a product: a bracket (R1), a chain step (R2), a multiplied-out identity (R5), or the converse (R4). Fix the clause under `failed this postcondition`: the tree can mark other clauses ✘ that hold |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type | a `nonlinear_arith` bound on the product first (R3), or a lemma whose `ensures` bounds the product term itself (Part 3) |
| assertion failed (on a plain `assert`) | the fact is not known at that point | the step that supplies it: a lemma call (R1, R4) or a `nonlinear_arith` step (R2, R5); for a product, also try the lemma's factor order (R1) |
| assertion failed (on a `by (nonlinear_arith)` assert) | the listed `requires` do not imply the assertion: the block sees nothing else | add the missing fact to its `requires`, often a sign such as `x >= 0` or `n > 0` (R2) |
| requires not satisfied (on a fact in a `nonlinear_arith` `requires` list) | that fact is not known at this point | establish it first: the bracket from `lemma_mu_bracket` or the R1 call |
| precondition not satisfied (on a lemma call) | the caller does not know that lemma's `requires` at these arguments; the tree shows which (`tmp%` is an argument already computed, such as `q + 1`) | multiply out first (R5), or call the lemma that bounds the remainder |
| type annotations needed (`hint_please_add_suffix_on_literal…`) | a literal wider than any machine type meets a variable in `/` or `%` | write `0x1_0000_0000_0000_0000int`; with a `u64` divisor also `(n as int)` |

In the trees Verus writes the function's parameters as `old(x)`, `old(n)`, a cast `e as u64` as
`clip(u64, e)`, and wide literals in decimal: `4294967296` is 2^32, `18446744073709551616` is
2^64, `340282366920938463463374607431768211456` is 2^128. `tmp%` is an argument or operand already
computed. A postcondition error also points `at the end of the function body` to the return
expression; when the body ends in an `if`/`else`, that is the whole `if`.

---

## Part 1 · `barrett_mu`

Statement: for `n > 1`, return `mu == 2^64 / n` (spec `/` on `int`, the floor). `2^64` does not fit in
`u64`, so compute in `u128`; the result fits because `n >= 2` makes `mu <= 2^63`. The milestone
`lemma_mu_bracket` states the facts about `mu` that the rest of the exercise uses.

### A literal over a variable

**R1 · `lemma_fundamental_div_mod(0x1_0000_0000int, d);`** (vstd, `use
vstd::arithmetic::div_mod::lemma_fundamental_div_mod;`, requires `d != 0`) changes the **context**:
afterwards `d * (2^32 / d) + 2^32 % d == 2^32` is known. Before it Verus knows only bounds on each
part: `0 <= 2^32 / d <= 2^32` and `0 <= 2^32 % d < d`. The sign of the quotient needs no step
(first probe). The dividend is a literal here, which needs the
`int` suffix next to a variable. The lemma states the product as `d * (2^32 / d)`; the same fact
with the factors swapped is not matched (last probe). Placeholders: `d: int`, `d > 0`, the
literal `2^32` one width below the exercise's `2^64`; the ensures is the upper half of the bracket,
`2^32 - d < d * (2^32 / d)`.

| Experiment | Verifier |
|---|---|
| probe `assert(0x1_0000_0000int / d >= 0);` | ✓ known |
| probe `assert(0x1_0000_0000int / d <= 0x1_0000_0000);` | ✓ known |
| probe `assert(d * (0x1_0000_0000int / d) <= 0x1_0000_0000);` | ✗ unknown |
| off R1 `lemma_fundamental_div_mod(0x1_0000_0000int, d);` | ✗ postcondition `0x1_0000_0000 - d < d * (0x1_0000_0000int / d),` |
| probe `assert((0x1_0000_0000int / d) * d <= 0x1_0000_0000);` | ✗ unknown |

The first three probes sit before the lemma call, the last one after it. In the exercise the lemma
gives `n * mu + 2^64 % n == 2^64` with `mu` for `2^64 / n`; `lemma_mu_bracket` then states
`mu * n <= 2^64` (verified there, but if such a step fails, restate it as `n * mu`). The sign
`mu >= 0`, which the `mu <= 2^63` step lists, is known with no step, as in the first probe.

### A chain through a product

**R2 · `assert(F) by (nonlinear_arith) requires A, B, …;`** changes the **goal**: `F` is proved from
the listed facts alone, with reasoning about products. Chaining two product inequalities through
a shared factor is one such step: from `a * 1000 <= b * w` and `w * k <= 1000`, multiplying the
first by `k` gives `a * 1000 * k <= b * w * k <= b * 1000`. Multiplying an inequality by `b` or
`k` needs its sign, so `b >= 0` and `k > 0` belong in the list. Placeholders: `a b w k: int`, the
scale `1000` standing for the exercise's `2^64`.

| Experiment | Verifier |
|---|---|
| probe `assert(a * k <= b) by (nonlinear_arith);` | ✗ unknown |
| probe `assert(a * k <= b) by (nonlinear_arith) requires a * 1000 <= b * w, w * k <= 1000, k > 0;` | ✗ unknown |
| off R2 `assert(a * k <= b) by (nonlinear_arith) requires a * 1000 <= b * w, w * k <= 1000, b >= 0, k > 0;` | ✗ postcondition `a * k <= b,` |

The first probe has an empty list, so the block knows nothing. The second misses `b >= 0`, and
with a negative `b` the claim is false. In `lemma_mu_bracket` the step for `mu <= 2^63` has the
same shape: `2 * mu <= n * mu <= 2^64`, from the bracket, `n >= 2` and the sign of `mu`.

### Computing in a wider type

**R3 · a product bound, `/` by a literal, then a narrowing cast** change the **goal list** and the
**context**. Exec `(x as u64) * (w as u64)` adds an overflow goal that the bounds of `x` and `w` do
not prove, so bound the product first with `nonlinear_arith`. It must be tight,
`x * w <= u32::MAX * u32::MAX`, to leave room for the `+ x`. Then, for the literal `K = 2^32`,
`p == p / K * K + p % K` is known with no step, so `p / K` brackets `p` from both sides
(`p / K * K <= p < (p / K + 1) * K`, the first two probes), `p / K < 2^32` follows from the bound
on `p`, and `(p / K) as u32` keeps its value. `p >> 32` and the truncating `p as u32` have unknown values.
Placeholders: `x w: u32`, `p: u64`, result `h` = the high word of `x * w + x`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(x * w <= u32::MAX * u32::MAX) by (nonlinear_arith);` | ✗ overflow `let p: u64 = (x as u64) * (w as u64) + (x as u64);` · ✘ `clip(u64, clip(u64, x) * clip(u64, w)) + clip(u64, x) < 18446744073709551616` |
| probe `assert(p / 0x1_0000_0000 * 0x1_0000_0000 <= p);` | ✓ known |
| probe `assert(p < (p / 0x1_0000_0000 + 1) * 0x1_0000_0000);` | ✓ known |
| probe `assert(p / 0x1_0000_0000 < 0x1_0000_0000);` | ✓ known |
| probe `assert(((p >> 32) as u32) == p / 0x1_0000_0000);` | ✗ unknown |
| probe `assert((p as u32) == p % 0x1_0000_0000);` | ✗ unknown |

The off row reports the overflow twice, for the product and for the sum. In `barrett_mu` the cast
`p as u64` of `p = 2^64 / n` keeps its value only after `lemma_mu_bracket` has made `mu <= 2^63`
known; without the call the cast's value is unknown and the ensures fails. The milestone
`barrett_estimate` is R3 one width up: `x * mu <= u64::MAX * u64::MAX`, then
`(p / 0x1_0000_0000_0000_0000) as u64`.

## Part 2 · `lemma_barrett_bounds`

Statement: for `0 <= x < 2^64`, `n > 1` and `mu == 2^64 / n`, the estimate `q = barrett_q(x, mu)`,
that is `floor(x * mu / 2^64)`, satisfies `q * n <= x` (never too large) and `x - q * n < 2 * n`
(at most one `n` too small). This is the theorem behind Barrett reduction. Two brackets are the
whole input: `q * 2^64 <= x * mu < (q + 1) * 2^64` (known by itself, R3's first two probes) and
`mu * n <= 2^64 < (mu + 1) * n` (`lemma_mu_bracket`).

### Worked combination

**W1 · R1 + R2:** scaling by the reciprocal `w = floor(2^32 / d)` and dividing by `2^32` never
overshoots: `e = floor(x * w / 2^32)` has `e * d <= x`. R1 gives `d * w <= 2^32`; the bracket of
`e` by the literal is known by itself (the probe); one R2 step chains the two. The plain
`assert(d * w <= 0x1_0000_0000);` turns the R1 equation into the bracket the chain lists.

| Experiment | Verifier |
|---|---|
| off W1 `lemma_fundamental_div_mod(0x1_0000_0000int, d);` | ✗ assertion `assert(d * w <= 0x1_0000_0000);` |
| probe `assert(e * 0x1_0000_0000 <= x * w);` | ✓ known |
| off W1 `assert(e * d <= x) by (nonlinear_arith) requires e * 0x1_0000_0000 <= x * w, d * w <= 0x1_0000_0000, x >= 0, d > 0;` | ✗ postcondition `e * d <= x,` |

In the exercise this is the first ensures, one width up. The second ensures chains the upper
halves the same way: `x * 2^64 <= x * (mu + 1) * n = x * mu * n + x * n < (q + 1) * 2^64 * n +
2^64 * n` (the first step is `<=`, because at `x = 0` both sides are 0), so `x < (q + 2) * n`.
It uses `x < 2^64` as well as the two upper halves; as in W1, every fact the chain uses, signs
included, belongs in the step's list.

## Part 3 · `barrett_reduce`

Statement: for `n > 1` and `mu == 2^64 / n`, return `r.0 == x % n` and `r.1`, the number of times
`n` was subtracted after the estimate (`r.1 <= 1`), with
`x == (barrett_q(x, mu) + r.1) * n + r.0`. The count is a witness: it ties the result to Barrett's
estimate, so a bare exec `x % n` fails the third ensures. It does not forbid an exec `/` or `%`
by `n` next to the proof: a body that calls `lemma_barrett_bounds`, runs the same R5/R4 steps on a
ghost `m`, and returns `(x % n, x / n - q)` also verifies. Avoiding the division is the point of the algorithm, not
something the spec can check.

After `lemma_barrett_bounds`, the fact `q * n <= x` is about the product term `q * n` itself, so
exec `x - q * n` needs no further bound: an overflow goal on a product is proved from a known fact
about that product, never from bounds on its factors (W2 shows the same with `k * d`).

### Unique remainders

**R4 · `lemma_fundamental_div_mod_converse(x, d, k, s);`** (vstd, `use
vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;`, requires `d != 0`,
`0 <= s < d` and `x == k * d + s` with the product in that order) changes the **context**:
afterwards `k == x / d` and `s == x % d` are known. Any split of `x` into a multiple of `d` plus
something in `[0, d)` is the division. Verus does not conclude this from the equation by itself.
Placeholders: `x d k s: int`, `d > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(s == x % d);` | ✗ unknown |
| off R4 `lemma_fundamental_div_mod_converse(x, d, k, s);` | ✗ postcondition `k == x / d,` |
| probe `assert(s == x % d && k == x / d);` | ✓ known |

The first probe sits before the call, the last one after it. The milestone `lemma_unique_rem` is
this call, stated for the remainder.

### Multiplying out

**R5 · `assert((k - 1) * d == k * d - d) by (nonlinear_arith);`** changes the **context**: Verus
does not multiply out a product of a sum or a difference by itself (M021's R3). Afterwards a fact
about `k * d` carries over to `(k - 1) * d` by linear reasoning. No `requires` are needed: the
identity holds for all `k`, `d`. Placeholders: `k d z: int`, `z == k * d`.

| Experiment | Verifier |
|---|---|
| probe `assert((k - 1) * d == k * d - d);` | ✗ unknown |
| off R5 `assert((k - 1) * d == k * d - d) by (nonlinear_arith);` | ✗ postcondition `(k - 1) * d == z - d,` |

### Worked combination

**W2 · R4 + R5:** correcting a quotient estimate `k` that is one too **large** (`x < k * d <= x + d`)
by adding `d` back: the remainder is `d - (k * d - x)`, with quotient `k - 1`. The `requires`
bound the product term `k * d` itself, so the widened multiply needs no R3 bound (first probe).
Widening is still needed: in `u32` the product may overflow (second probe). Multiply out
`(k - 1) * d` (R5), then the converse names the remainder (R4).

| Experiment | Verifier |
|---|---|
| probe `assert(k * d < 0x2_0000_0000);` | ✓ known |
| probe `let bad: u32 = k * d;` | ✗ overflow `let bad: u32 = k * d;` · ✘ `k * d < 4294967296` |
| off W2 `assert((k - 1) * d == k * d - d) by (nonlinear_arith);` | ✗ precondition `lemma_fundamental_div_mod_converse(x as int, d as int, k - 1, r as int);` · ✘ `x == tmp% * d + r` |
| off W2 `lemma_fundamental_div_mod_converse(x as int, d as int, k - 1, r as int);` | ✗ postcondition `r == x % d,` |
| probe `let km1: int = k - 1;` | ✓ verifies: in ghost code `k - 1` is an `int` |

In the first off-W2 row `tmp%` is the argument `k - 1`. Inside a `proof { }` block, arithmetic on
machine integers is on `int`: `k - 1` with `k: u32` is an `int` (it may be `-1`), so it goes to
the lemma's `int` parameter with no cast (the last probe, which sits after the call). In the
exercise `q + 1` and `m - n` pass to `lemma_unique_rem` the same way.

The exercise is the mirror image: the estimate is at most one too **small**, so the correction
subtracts `n` once, with quotient `q + 1` and the identity `(q + 1) * n == q * n + n`.

## Part 4 · `mulmod_barrett`

Statement: for `1 < n < 2^32` and `a, b < n`, return `(a * b) % n`, by one `barrett_reduce`. This
is how Barrett is used: the product of two residues is reduced by the precomputed `mu`. The only
new fact is the bound `a * b < 2^64`, which keeps exec `a * b` in `u64` (the input word that
`barrett_reduce` takes). Verus does not multiply `a < n` and `b < n` by itself, so it is one R2
step whose list holds `a < n`, `b < n` and `n < 2^32`; the signs come from the `u64` types
(`nonlinear_arith` adds the type range of every machine-typed variable). Without it: "possible
arithmetic underflow/overflow" on `a * b` (✘ `a * b < 18446744073709551616`); without
`n < 0x1_0000_0000` in the list: "assertion failed" on the step.

## Traps

- **`>>` and truncating casts have no value.** `(p >> 64) as u64` and `p as u64` leave the result
  unknown and the ensures fails. Divide by the literal `0x1_0000_0000_0000_0000` and cast only a
  value known to fit (R3).
- **`u64::MAX / n` is not `2^64 / n`.** It is one too small when `n` divides `2^64` (a power of two).
  Compute `0x1_0000_0000_0000_0000u128 / (n as u128)`.
- **The wide literal needs `int`.** In spec and proof code, `0x1_0000_0000_0000_0000 / n` gives
  "type annotations needed"; write `0x1_0000_0000_0000_0000int / n`, and `(n as int)` for a `u64`
  `n`.
- **A `u128` product needs a bound first** (R3): `x * mu <= u64::MAX * u64::MAX` by
  `nonlinear_arith`. After it, the quotient by `2^64` fits in `u64` with no further step.
- **`nonlinear_arith` sees only its list.** Each chain step in Part 2 needs both brackets it uses
  and the signs `x >= 0`, `n > 0`; the upper one also `x < 2^64`. Dropping a sign gives
  "assertion failed" on the step (R2's second probe).
- **Factor order.** vstd's lemmas state `d * (x / d)` and need `x == q * d + r`. A fact with the
  factors swapped is matched only sometimes (R1's last probe). If a step fails, swap the factors.
- **The remainder needs uniqueness.** `x == q * n + m` with `0 <= m < n` does not give
  `m == x % n` by itself: call the converse (R4), through `lemma_unique_rem`.
- **`(q + 1) * n` is not multiplied out by itself** (R5), so the converse's `x == (q + 1) * n + r`
  precondition fails until the identity is known.
- **The `nonlinear` attribute is banned.** It would turn on nonlinear reasoning for a whole
  function, which hides every step this exercise is about.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the equation for `2^64 / n` | `lemma_fundamental_div_mod(0x1_0000_0000_0000_0000int, n);` | R1 |
| a wide literal over a variable | `0x1_0000_0000_0000_0000int / (n as int)` | R1 |
| chain two product brackets | `assert(F) by (nonlinear_arith) requires A, B, sign facts;` | R2 |
| `mu <= 2^63` from `mu * n <= 2^64`, `n >= 2` | one R2 step: `2 * mu <= n * mu <= 2^64`, signs in the list | R2 |
| a `u128` product of two `u64` | `assert(x * mu <= u64::MAX * u64::MAX) by (nonlinear_arith);` then `(x as u128) * (mu as u128)` | R3 |
| the high word of a `u128` | `(p / 0x1_0000_0000_0000_0000) as u64` (never `p >> 64`) | R3 |
| bracket of `p / K` for a literal `K` | nothing: `p / K * K <= p < (p / K + 1) * K` is known (R3's probes) | R3 |
| `q * n <= x` and `x - q * n < 2n` | two `nonlinear_arith` steps, lower and upper bracket halves (Part 2) | W1 |
| exec `x - q * n` without overflow | a lemma whose `ensures` bounds `q * n` itself | Part 3 |
| `r == x % n` from `x == q * n + r`, `0 <= r < n` | `lemma_fundamental_div_mod_converse(x, n, q, r);` | R4 |
| multiply out `(q + 1) * n` | `assert((q + 1) * n == q * n + n) by (nonlinear_arith);` | R5 |
| exec `a * b` for `a, b < n < 2^32` | `assert(a * b < 0x1_0000_0000_0000_0000) by (nonlinear_arith) requires a < n, b < n, n < 0x1_0000_0000;` | Part 4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
