# M026 · Division by a constant via multiply and shift: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u16`/`u32`/`u64`, `as int`, `spec fn`,
`proof fn`; spec `/` and `%` on `int`; E051 (`lemma_u64_shr_is_div`, `lemma2_to64`); E052
(`lemma_pow2_adds`); E030 and M021 (`lemma_fundamental_div_mod`); M019 and M021 (`assert … by
(nonlinear_arith) requires …`); E083 (a tight product bound before an exec `*`); E084 (`Ghost`
parameters). R1, R2, R4 and R5 recall those. **New here:** `lemma_fundamental_div_mod_converse`,
which proves that a quotient *is* a given value (R3); powers of two above `2^32` by splitting the
exponent (R1, W3); a shift by a variable amount as a division (R5); and the Granlund–Montgomery
argument: a rounded-up reciprocal times `a` has an error below one unit of the shift.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree. For a postcondition, fix the clause under `failed this postcondition`, not every `✘` |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M026` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | fix that clause, not every `✘` in the tree: usually a missing lemma call (a `pow2` value R1, the shift R5, the converse R3) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | bound the product first with a `nonlinear_arith` step (R4) |
| assertion failed (on a plain `assert`, or a `by (compute)` assert) | the fact is not known at that point; `by (compute)` stops at vstd's opaque `pow` | the step that supplies it: a lemma call (R1, R3, R5) or a `nonlinear_arith` step (R2) |
| assertion failed (on a `by (nonlinear_arith)` assert) | the listed `requires` do not imply the assertion: the block sees nothing else, not even the value of a `let` | add the missing fact to its `requires`: a sign such as `t > 0`, a bound, or a `let`'s value such as `n == pow2(32 + s)` (Traps) |
| requires not satisfied (on a fact in a `nonlinear_arith` `requires` list) | that fact is not known at this point | establish it first: `n == 0x1_0000_0000 * pow2(s)` by R1, `a == b * q + m` by `lemma_fundamental_div_mod`, a bound by an earlier R2 step |
| precondition not satisfied (on a lemma call) | the callee's `requires` are not known at the call | supply them; for the converse, the bounds `0 <= m < d` with a `nonlinear_arith` step (W1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` marks a part not proved | for a postcondition, start from the clause under `failed this postcondition`; for a call, the `✘` lines are that callee's `requires` |

In the trees Verus writes `x as u64` as `clip(u64, x)` and `n as int` of a `nat` as `clip(nat, …)`.
`tmp%` and `tmp%%` are temporaries: a chained comparison such as `0 <= m < d` (in a lemma's
`requires`) becomes `let tmp%% = …` lines and `tmp%% < tmp%%`. Literals come out in decimal:
`4294967296` is `2^32` and `18446744073709551616` is `2^64`. `by (compute)` reports what it could
not finish as `simplified to …`, where `pow(2, 35)` is `pow2(35)` left unevaluated. `✗ overflow`
in the rows is short for "possible arithmetic underflow/overflow".

---

## Part 1 · `lemma_magic`

Statement: compilers replace `a / b`, for a constant `b > 0` and a 32-bit `a`, by
`(a * c) >> (32 + s)`, a multiply by the "magic" number `c` and a right shift. `magic_ok(b, c, s)`
says that `c` is `2^(32+s) / b` rounded up, with an excess `e = c * b - 2^(32+s)` between `0` and
`2^s`. Prove that then `a / b == (a * c) / 2^(32+s)` for every `0 <= a < 2^32`. Why it holds:
with `n = 2^(32+s)`, `q = a / b` and `m = a % b`, `b * (a * c - q * n) == m * n + a * e`, which lies
in `[0, b * n)` because `m < b` and `a * e < 2^32 * 2^s = n`. So `a * c - q * n` is a remainder
of `a * c` by `n`, and `q` its quotient.

### Powers of two

**R1 · `lemma2_to64();` and `lemma_pow2_adds(e1, e2);`** change the **context**. vstd defines `pow2`
through an opaque `pow`, so Verus knows no value of `pow2` by itself, not even `pow2(16)`.
`lemma2_to64()` gives the literal values `pow2(0)` … `pow2(32)` (and `pow2(64)`), nothing from 33 to
63; its companion `lemma2_to64_rest()` (same module) gives `pow2(33)` … `pow2(64)`. Neither gives a
value for a variable exponent such as `pow2(16 + s)`: `lemma_pow2_adds(e1, e2)` gives
`pow2(e1 + e2) == pow2(e1) * pow2(e2)`, also for a variable exponent. Together they turn `pow2(16 + s)` into `0x1_0000 * pow2(s)`, a literal times a term,
which linear reasoning can use. Placeholders: `s: nat`, the split at 16 (the exercise splits at 32).

| Experiment | Verifier |
|---|---|
| probe `assert(pow2(16) == 0x1_0000);` | ✗ unknown |
| off R1 `lemma2_to64();` | ✗ postcondition `pow2(16 + s) == 0x1_0000 * pow2(s)` |
| probe `assert(pow2(40) == 0x100_0000_0000);` | ✗ unknown |
| probe `assert(pow2(40) == 0x100_0000_0000) by (compute);` | ✗ unknown |
| off R1 `lemma_pow2_adds(16, s);` | ✗ postcondition `pow2(16 + s) == 0x1_0000 * pow2(s)` |

The first probe sits before `lemma2_to64()`, the other two after it. `pow2(40)` is still unknown
after the lemma, and `by (compute)` cannot help: it stops at the opaque `pow` ("simplified to
`clip(nat, pow(2, 40)) == 1099511627776`"). W3 shows the way (or call `lemma2_to64_rest()`).

### Products from listed facts

**R2 · `assert(F) by (nonlinear_arith) requires A, B;`** changes the **goal**: `F` is proved from
`A` and `B` alone, with reasoning about products that Verus does not do otherwise. The block sees
nothing else, not even the function's `requires` or the value of a `let`, so list every fact it
needs. Each listed fact is
first a goal at that point ("requires not satisfied" when it is not known yet). Placeholders:
`y e t n: int` with `0 <= y < 2^16`, `0 <= e <= t`, `t > 0` and `n == 2^16 * t`; the goal
`y * e < n` (a small factor times a bounded error stays below one unit `n`, the shape of step 3 in
`lemma_magic`).

| Experiment | Verifier |
|---|---|
| probe `assert(y * e < n);` | ✗ unknown |
| probe `assert(y * e < n) by (nonlinear_arith) requires 0 <= y < 0x1_0000, 0 <= e <= t, n == 0x1_0000 * t;` | ✗ unknown |
| probe `let u = 0x1_0000 * t; assert(y * e < u) by (nonlinear_arith) requires 0 <= y < 0x1_0000, 0 <= e <= t, t > 0;` | ✗ unknown |
| off R2 `assert(y * e < n) by (nonlinear_arith) requires 0 <= y < 0x1_0000, 0 <= e <= t, n == 0x1_0000 * t, t > 0;` | ✗ postcondition `y * e < n` |

The second probe leaves out `t > 0`, which the function's `requires` has: the block does not see
it, and without it the claim is false (`t == 0` gives `n == 0`). In the exercise the same role is
played by `n > 0`. The third probe names `u` with a `let` and lists no fact about it: the block
does not know `u == 0x1_0000 * t`. In the exercise, `let n = pow2(32 + s) as int;` is such a `let`
(Traps).

### Naming a quotient

**R3 · `lemma_fundamental_div_mod_converse(x, d, q, m);`** (vstd, `use
vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;`) changes the **context**: afterwards
`q == x / d` and `m == x % d` are known. Its `requires` are `d != 0`, `0 <= m < d` and
`x == q * d + m`, each a goal at the call. It is the way to prove that a quotient *is* a given
value: show that `x - q * d` lies in `[0, d)`, then call it with `m = x - q * d`. Its partner
`lemma_fundamental_div_mod(x, d)` (M021) goes the other way: from `x / d` to the equation.
Placeholders: `x d q: int` with `d > 0` and `q * d <= x < q * d + d`.

| Experiment | Verifier |
|---|---|
| probe `assert(x / d == q);` | ✗ unknown |
| probe `lemma_fundamental_div_mod_converse(x, d, q, x - q * d + 1);` | ✗ precondition `lemma_fundamental_div_mod_converse(x, d, q, x - q * d + 1);` · ✘ `x == q * d + tmp%` |
| off R3 `lemma_fundamental_div_mod_converse(x, d, q, x - q * d);` | ✗ postcondition `x / d == q` |

The second probe passes a wrong remainder. The tree lists the converse's `requires` with the
arguments as temporaries: `x == q * d + tmp%` ✘ (the equation) and `tmp%% < tmp%%` ✘ (the bound
`m < d`).

### Worked combination

**W1 · R2 + R3:** scaling both sides of a division by `k > 0` keeps the quotient:
`(x * k) / (d * k) == x / d`. Split `x` by `d` with `lemma_fundamental_div_mod` (`x == d * q + m`),
bound `x * k - q * (d * k)` into `[0, d * k)` with one `nonlinear_arith` step, and name the quotient
with the converse.

| Experiment | Verifier |
|---|---|
| off W1 `assert(0 <= x * k - q * (d * k) < d * k) by (nonlinear_arith) requires x == d * q + m, 0 <= m < d, k > 0;` | ✗ precondition `lemma_fundamental_div_mod_converse(x * k, d * k, q, x * k - q * (d * k));` · ✘ `tmp%% < tmp%%` |
| off W1 `lemma_fundamental_div_mod_converse(x * k, d * k, q, x * k - q * (d * k));` | ✗ postcondition `(x * k) / (d * k) == x / d` |

`lemma_magic` has the same three moves, with `n` in place of `d * k`. The SKELETON bounds its
remainder `a * c - q * n` in two `nonlinear_arith` steps, the error term `a * e < n` first, so that
each step has one reason; one step listing the facts of both also verifies. Each step's list
states the bound on `e` in terms of `n`, because the block does not see `let n = pow2(32 + s) as
int` (Traps).

A shortcut also verifies here (measured, also at `--rlimit 5`): after R1's two calls, one step on
the `ensures` itself,
`assert(a / b == (a * c) / n) by (nonlinear_arith) requires magic_ok(b, c, s), n == pow2(32 + s), 0 <= a < 0x1_0000_0000, n == 0x1_0000_0000 * pow2(s);`.
Either proof is accepted. The steps say why the claim holds, and their `nonlinear_arith` goals
contain products only, with the division left to the two div-mod lemmas.

## Part 2 · `div_magic`

Statement: compute `a / b` for `a: u32`, where `b` is a `Ghost<int>`: only the proof sees it, so
the code cannot divide by it and must multiply by `c` and shift by `32 + s`. Every exec step must
stay in range.

### A product that fits

**R4 · a tight product bound before an exec `*`** changes the **goal list** (E083): the overflow
goal of `(x as u32) * c` is not proved from bounds on `x` and `c`, because Verus does not multiply
bounds. A `nonlinear_arith` step that bounds the product supplies it. Inside the block a
machine-typed variable's type range is known (`x: u16` gives `x <= 0xFFFF`), but a bound from the
function's `requires` (`c <= 0xFFFF` on a `u32`) must be listed. Placeholders: `x: u16`, `c: u32`
with `c <= 0xFFFF`.

| Experiment | Verifier |
|---|---|
| probe `assert(x * c <= 0xFFFF * 0xFFFF) by (nonlinear_arith);` | ✗ unknown |
| off R4 `assert(x * c <= 0xFFFF * 0xFFFF) by (nonlinear_arith) requires c <= 0xFFFF;` | ✗ overflow `(x as u32) * c` · ✘ `clip(u32, x) * c < 4294967296` |

### A shift by a variable amount

**R5 · `lemma_u64_shr_is_div(p, k);`** (vstd::bits, requires `k < 64`) changes the **context**:
afterwards `p >> k == p / pow2(k)` is known. Exec `>>` has no arithmetic meaning by itself. For a
literal shift a `by (bit_vector)` assert can state one, but for a variable `k` it cannot: a
bit-vector assert cannot mention `pow2`. Call the lemma inside `proof { }`. Placeholders:
`p k: u64` with `k < 64`.

| Experiment | Verifier |
|---|---|
| probe `assert(p >> 1 == p / 2);` | ✗ unknown |
| probe `proof { lemma_u64_shr_is_div(p, 64); }` | ✗ precondition `lemma_u64_shr_is_div(p, 64);` |
| off R5 `lemma_u64_shr_is_div(p, k);` | ✗ postcondition `r == p as nat / pow2(k as nat)` |

### Worked combination

**W2 · R1 + R4 + R5:** scale a `u32` by a 16-bit fraction `c / 2^16` (Q16 fixed point), rounding
down: bound the product (R4), shift by 16 (R5), and name `pow2(16)` (R1).

| Experiment | Verifier |
|---|---|
| off W2 `assert(x * c <= 0xFFFF_FFFF * 0x1_0000) by (nonlinear_arith) requires c <= 0x1_0000;` | ✗ overflow `let p = (x as u64) * (c as u64);` · ✘ `clip(u64, x) * clip(u64, c) < 18446744073709551616` |
| off W2 `lemma_u64_shr_is_div(p, 16);` | ✗ postcondition `r == (x as int) * (c as int) / 0x1_0000` |
| off W2 `lemma2_to64();` | ✗ postcondition `r == (x as int) * (c as int) / 0x1_0000` |

`div_magic` differs in two ways. The shift is the variable `k = 32 + s`, so no literal `pow2`
value is needed: `lemma_magic` speaks about `pow2(32 + s)` directly. And the result is a `u32`:
the cast `(p >> k) as u32` keeps its value, because after `lemma_magic` the value is `a / b`, and
Verus knows `a / b <= a` for `a >= 0`, `b > 0` by itself.

## Part 3 · `magic_constants`

Statement: the constants GCC and LLVM emit for unsigned 32-bit division by 10 (`c = 0xCCCC_CCCD`,
shift 35, so `s = 3`) and by 3 (`c = 0xAAAA_AAAB`, shift 33, so `s = 1`) satisfy `magic_ok`. The
excesses are `10 * 0xCCCC_CCCD - 2^35 == 2 <= 8` and `3 * 0xAAAA_AAAB - 2^33 == 1 <= 2`.

### Worked combination

**W3 · R1 twice:** a power of two above `2^32` as a literal. `lemma2_to64()` gives nothing from
`pow2(33)` to `pow2(63)`, so split the exponent at 32 first. `lemma2_to64_rest()` (vstd, same
module; not imported in `problem.rs`, so call it as `vstd::arithmetic::power2::lemma2_to64_rest()`)
gives `pow2(33)` … `pow2(64)` as literals and also closes `magic_constants`; the split is the move
that also works for a variable exponent, as in `lemma_magic`.

| Experiment | Verifier |
|---|---|
| off W3 `lemma2_to64();` | ✗ postcondition `pow2(40) == 0x100_0000_0000` |
| off W3 `lemma_pow2_adds(32, 8);` | ✗ postcondition `pow2(40) == 0x100_0000_0000` |

`magic_ok` is not recursive, so it unfolds by itself; only the `pow2` values are missing.

## Traps

- **A `let`'s value is not seen inside `nonlinear_arith`.** `let n = pow2(32 + s) as int;` names
  `n`, but the block sees only its own `requires`. Step 3 with `magic_ok(b, c, s)` and
  `e == c * b - n` listed in place of `0 <= e <= pow2(s)` gives "assertion failed": `magic_ok`
  speaks of `pow2(32 + s)`, and the block does not know that this is `n`. List the bound on `e`
  directly (as step 3 does), or add `n == pow2(32 + s)` to the list; both verify. The R2 probe
  with `let u` shows the same thing.
- **`nonlinear_arith` sees only its `requires`.** `n > 0` and `n == 0x1_0000_0000 * pow2(s)` must
  be listed, and each must already be known: without R1's two calls they give "requires not
  satisfied".
- **`pow2(32 + s)` is opaque.** `lemma2_to64()` gives nothing from `pow2(33)` to `pow2(63)`, and
  no lemma gives a value for a variable exponent: split with `lemma_pow2_adds(32, s)` (R1). For a
  fixed exponent, `lemma2_to64_rest()` also works (W3). `by (compute)` does not evaluate `pow2`
  either.
- **The naive body overflows.** `(((a as u64) * c) >> (32 + s)) as u32` gives "possible arithmetic
  underflow/overflow" on `(a as u64) * c` (and "postcondition not satisfied"). Bound the product
  first (R4): `0xFFFF_FFFF * 0xFFFF_FFFF` fits in `u64`, and `c < 2^32` comes from `magic_ok`.
- **The shift needs its lemma.** Without `lemma_u64_shr_is_div(p, k)` Verus knows nothing about
  `p >> k` (R5), and without the `lemma_magic` call nothing links `p / pow2(k)` to `a / b`.
- **`b` is ghost.** `a / b` in the body does not compile ("cannot divide `u32` by
  `vstd::prelude::int`"), and `a as int` outside `proof { }` is "The Verus types 'nat' and 'int'
  can only be used in ghost code".
- **The `nonlinear` attribute is banned.** It would turn on nonlinear reasoning for the whole
  function; here each product fact is a step.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `pow2(k)` for `k <= 32` as a literal | `lemma2_to64();` | R1 |
| split a power of two | `lemma_pow2_adds(32, s);` gives `pow2(32 + s) == pow2(32) * pow2(s)` | R1 |
| `pow2(35)` | `lemma2_to64(); lemma_pow2_adds(32, 3);` (or `lemma2_to64_rest();`) | W3 |
| a fact about products from listed facts | `assert(F) by (nonlinear_arith) requires A, B;` (list a `let`'s value too) | R2 |
| prove `x / d == q` | show `0 <= x - q * d < d`, then `lemma_fundamental_div_mod_converse(x, d, q, x - q * d);` | R3 |
| the equation `x == d * (x / d) + x % d` | `lemma_fundamental_div_mod(x, d);` | W1 |
| an exec product that fits | `assert(a * c <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith) requires c <= 0xFFFF_FFFF;` | R4 |
| `p >> k` as a division | `proof { lemma_u64_shr_is_div(p, k); }` (needs `k < 64`) | R5 |
| a divisor only the proof sees | a `Ghost(b): Ghost<int>` parameter | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
