# M021 · Ceiling and round-half-even division: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u64`, `as int`, `spec fn`, `proof fn`;
spec `/` and `%` on `int` (for `b > 0`: `0 <= a % b < b`); E030 (`lemma_fundamental_div_mod` in a
`proof { }` block links exec `a / b` and `a % b`); M019 (`assert … by (nonlinear_arith) requires …`
for facts about products). R1 and R2 recall those two. **New here:** overflow-safe rounding (`q + 1`
only after proving `q < a` from a positive remainder, and the remainder `m` against `b - m`
instead of `2 * m` against `b`, R4); a tie-to-even case split on `q % 2`; specs that say what a
rounded quotient is without `/`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M021` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause | usually a missing fact about a product: the div-mod equation (R1) or a multiplied-out identity (R3) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave `u64` | prove the bound first (R2), or rewrite the test so that it cannot overflow (R4) |
| assertion failed (on a plain `assert`) | the fact is not known at that point | the step that supplies it: a lemma call (R1) or a `nonlinear_arith` step (R2, R3); for a product, also try the lemma's factor order (R1) |
| assertion failed (on a `by (nonlinear_arith)` assert) | the listed `requires` do not imply the assertion: the block sees nothing else | add the missing fact to its `requires` (the div-mod equation, a sign, `b > 0`) |
| requires not satisfied (on a fact in a `nonlinear_arith` `requires` list) | that fact is not known at this point | establish it first; for `a == b * q + m`, call `lemma_fundamental_div_mod` (R1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only; for a postcondition, start from the clause marked `failed this postcondition` (see below) |

In the trees Verus writes the function's parameters as `old(a)`, `old(b)`, and `a / b * b` means
`(a / b) * b`: `*`, `/` and `%` bind equally tight, from the left. An overflow tree shows the
range test that failed, such as `q + 1 < 18446744073709551616` (that number is 2^64). When a
postcondition fails, the tree lists every `ensures` clause and can mark ✘ one that holds: in
`div_round_half_even`, rounding every tie up gives one error, on the tie clause, yet the tree
marks both clauses ✘. The clause under `failed this postcondition` is the one to fix.

---

## Part 1 · `div_ceil`

Statement: for `b > 0`, return `r = ceil(a / b)`, the least `r` with `r * b >= a`. The spec says it
without `/`: `r * b >= a` and `r * b < a + b` (one more multiple of `b` below would already be
below `a`). The code must not overflow for any `a`, including `a == u64::MAX`.

### Quotient and remainder

**R1 · `lemma_fundamental_div_mod(x as int, d as int);`** (vstd, `use
vstd::arithmetic::div_mod::lemma_fundamental_div_mod;`, requires `d != 0`) changes the **context**:
afterwards `x == d * (x / d) + x % d` is known. Without it, Verus knows about exec `q = x / d` and
`x % d` with a variable `d` only bounds on each one, `x % d < d` and `q <= x`, not how `q`, the
remainder and `d` add up to `x`. The lemma takes `int`s, so cast the arguments. It states the product
as `d * (x / d)`; write products in that order (see the last probe). Placeholders: `x d: u64`,
`d > 0`, `q = x / d`, result `r = d * q` (`x` rounded down to a multiple of `d`).

| Experiment | Verifier |
|---|---|
| probe `assert(x % d < d);` | ✓ known |
| probe `assert(q <= x);` | ✓ known |
| probe `assert(x == d * q + x % d);` | ✗ unknown |
| off R1 `lemma_fundamental_div_mod(x as int, d as int);` | ✗ overflow `d * q` · ✗ postcondition `r <= x` · ✘ `d * q < 18446744073709551616` |
| probe `assert(d * q <= x);` | ✓ known |
| probe `assert(q * d <= x);` | ✗ unknown |

The first three probes sit before the lemma call, the last two after it. The last one is the same
fact with the factors swapped: Verus treats a product of two variables as an opaque term, and
matches `q * d` with `d * q` sometimes but not always. In the exercise's `m == 0` branch of
`div_ceil`, the ensures `r * b >= a` (with `r` = `q`) follows from the lemma with no step, yet a probe
`assert(q * b == a);` at the same point fails while `assert(b * q == a);` holds. When a fact about
`q * b` fails, restate it in the lemma's order, `b * q`.

### A bound that needs a product

**R2 · `assert(F) by (nonlinear_arith) requires A, B;`** changes the **goal**: `F` is proved from
`A` and `B` alone, with reasoning about products (`d * q`) that Verus does not do otherwise. The
block sees nothing else: not the function's `requires`, not the lemma's fact. So list every fact it
needs; each listed fact becomes a goal at this point (proved from the context as usual). Use: show
`q + 1` cannot overflow by bounding `q` below something that fits. Placeholders: `x d: u64`,
`d >= 2`, `q = x / d`, `m = x % d`, the R1 call before; result `q + 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(2 * q <= x);` | ✗ unknown |
| probe `assert(2 * q <= x) by (nonlinear_arith);` | ✗ unknown |
| off R2 `assert(2 * q <= x) by (nonlinear_arith) requires x == d * q + m, d >= 2;` | ✗ overflow `q + 1` · ✘ `q + 1 < 18446744073709551616` |

The first probe: without `nonlinear_arith`, `x == d * q + m` and `d >= 2` do not give `2 * q <= x`.
The second: with `nonlinear_arith` but an empty `requires`, the block knows nothing about `x`.

### Multiplying out

**R3 · `assert((x + 1) * y == x * y + y) by (nonlinear_arith);`** changes the **context**: Verus does
not multiply out a product of a sum by itself. After the identity is known, a fact about `x * y`
carries over to `(x + 1) * y` by plain linear reasoning. No `requires` are needed, because the
identity holds for all `x, y`. Use: the ensures speak about `r * b`; when `r` is `q + 1`, this links
`(q + 1) * b` to `q * b`, which Verus matched with R1's `b * q` in the exercise (the identity
`(q + 1) * b == b * q + b` works there too). Placeholders: `x y z: int`, `z == x * y`.

| Experiment | Verifier |
|---|---|
| probe `assert((x + 1) * y == x * y + y);` | ✗ unknown |
| off R3 `assert((x + 1) * y == x * y + y) by (nonlinear_arith);` | ✗ postcondition `(x + 1) * y == z + y` |

### Worked combination

**W1 · R1 + R2 + R3:** the least `r` with `r * d > x` (the multiple of `d` strictly above `x`), for
`d >= 2`. It is always `x / d + 1`. Split with R1, bound `q` so that `q + 1` fits (R2), and
multiply out `(q + 1) * d` for the ensures (R3).

| Experiment | Verifier |
|---|---|
| off W1 `assert(2 * q <= x) by (nonlinear_arith) requires x == d * q + m, d >= 2;` | ✗ overflow `q + 1` · ✘ `q + 1 < 18446744073709551616` |
| off W1 `assert((q + 1) * d == q * d + d) by (nonlinear_arith);` | ✗ postcondition `x < r * d` · ✗ postcondition `r * d <= x + d` · ✘ `old(x) < r * old(d)` · ✘ `r * old(d) <= old(x) + old(d)` |

`div_ceil` differs in two ways. It adds 1 only when the remainder is not 0. And `b` may be 1, so
`2 * q <= a` is false in general (for `b == 1`, `q == a`). Bound `q` with a fact that holds in the
branch that adds 1.

## Part 2 · `div_round_half_even`

Statement: for `b > 0`, return `a / b` rounded to the nearest integer, with a tie (`a / b`
exactly halfway between two integers) going to the even one. `abs(x)` is `|x|`, and
`|a - r * b|` is how far `r * b` is from `a`. The spec: `2 * abs(a - r * b) <= b` (`r * b` is
within half of `b` of `a`, so `r` is a nearest integer), and when `2 * abs(a - r * b) == b` (a tie)
`r % 2 == 0`. This is IEEE 754's roundTiesToEven, applied to an integer quotient.

### Comparing without overflow

**R4 · test `m > d - m`, not `2 * m > d`** changes the **goal list**. Exec `2 * m` adds the goal
`2 * m < 2^64`, which fails for `m >= 2^63`, and a remainder can be that large when `d > 2^63`.
`d - m` adds only the goal `m <= d`, and `m < d` gives it. For `m = x % d` Verus knows `m < d` by
itself (R1's first probe). Both tests mean the same. Placeholders: `m d: u64` with `requires m < d`.

| Experiment | Verifier |
|---|---|
| off R4 `m < d,` | ✗ overflow `m > d - m` · ✘ `0 <= d - m` |
| probe `let bad: bool = 2 * m > d;` | ✗ overflow `let bad: bool = 2 * m > d;` · ✘ `2 * m < 18446744073709551616` |

`✗ overflow` is this file's short name for Verus's "possible arithmetic underflow/overflow", which
covers both directions. The off-R4 row is an underflow: `d - m` below 0, the tree's `0 <= d - m`.

### Worked combination

**W2 · R1 + R3 + R4:** the two gaps from `x` to the multiples of `d` around it. `x % d` is the gap
down to `(x / d) * d`, and `d - x % d` is the gap up to `(x / d + 1) * d`. `d - m` cannot underflow
(R4). Rounding to the nearest multiple means picking the smaller gap.

| Experiment | Verifier |
|---|---|
| off W2 `lemma_fundamental_div_mod(x as int, d as int);` | ✗ postcondition `r.0 == x - (x / d) * d` · ✘ `r.0 == old(x) - old(x) / old(d) * old(d)` |
| off W2 `assert((q + 1) * d == q * d + d) by (nonlinear_arith);` | ✗ postcondition `r.0 == x - (x / d) * d` · ✗ postcondition `r.1 == (x / d + 1) * d - x` · ✘ `r.1 == (old(x) / old(d) + 1) * old(d) - old(x)` |

In the exercise the gaps are `m` (for `r = q`) and `b - m` (for `r = q + 1`). `abs` unfolds by
itself: Verus sees `a - q * b == m >= 0` and `a - (q + 1) * b == m - b < 0` once R1 and R3 are known.
On a tie, `q % 2` decides. The parity of `q + 1` follows from that of `q` with no step, since `% 2`
by a literal is linear for Verus.

## Traps

- **`(a + b - 1) / b` overflows.** The textbook ceiling formula fails "possible arithmetic
  underflow/overflow" on `a + b` for large `a`. Divide first, then add 1 when the remainder is not 0.
- **`q + 1` must be shown to fit.** Verus knows `q <= a` by itself, not `q < a`. When the remainder
  `m` is positive, `a == b * q + m` gives `q < a` (R2), and `a <= u64::MAX` does the rest.
- **`2 * m` overflows when `b > 2^63`.** Compare the remainder `m` with `b - m` (R4).
- **The div-mod equation is not known by itself** for a variable divisor. Call
  `lemma_fundamental_div_mod(a as int, b as int)` once, right after computing `a / b` and `a % b`
  (R1).
- **`nonlinear_arith` sees only its `requires`.** List the equation, the sign facts and `b > 0`
  (R2). Each listed fact must itself be known at that point.
- **Factor order:** the lemma speaks about `b * q`; a fact about `q * b` is matched to it only
  sometimes (R1's last probe). If a step fails on `q * b`, write it as `b * q`, the lemma's order,
  as in the `requires` of R2.
- **On a tie, an odd `q` rounds up.** Testing only `m > b - m` rounds every tie down; `m >= b - m`
  rounds every tie up. Each breaks the tie clause for half of the ties.
- **`checked_next_multiple_of` is banned.** Its vstd spec rounds `a` up to a multiple of `b`, which
  would hand over most of `div_ceil`. `u64::div_ceil` is not supported at this Verus version.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the equation `a == b * (a / b) + a % b` | `proof { lemma_fundamental_div_mod(a as int, b as int); }` | R1 |
| bounds on exec `a / b`, `a % b` | nothing: `a % b < b` and `a / b <= a` are known | R1 |
| a fact about products from listed facts | `assert(F) by (nonlinear_arith) requires A, B;` | R2 |
| `q + 1` fits in `u64` | prove `q < a` (or `2 * q <= a`) first with R2 | R2 |
| multiply out a product of a sum | `assert((q + 1) * b == q * b + b) by (nonlinear_arith);` | R3 |
| compare a remainder with half the divisor | `m < b - m` (never `2 * m < b`) | R4 |
| gap down / up to the neighbouring multiples | `m` and `b - m` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
