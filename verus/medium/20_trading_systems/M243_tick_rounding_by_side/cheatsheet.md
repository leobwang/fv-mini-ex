# M243 · Round a limit price to ticks, by side: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, `if`/`else`, `u64`, `proof { }`
blocks, `proof fn`, and an enum with an exec `match`. Exec `/` and `%` by a variable need the
divisor nonzero, which `requires 0 < tick` gives. **New here:** four vstd arithmetic lemmas, each
a fact about the exact terms it names: `lemma_fundamental_div_mod`, `lemma_mod_multiples_basic`,
`lemma_mul_is_commutative` and `lemma_mul_is_distributive_add_other_way`; and the overflow goal of
an exec product, proved from them.

**The units.** `px` is a price in units of $0.0001, at most `0xFFFF_FFFF`: the range of a price field in
Nasdaq TotalView-ITCH (Nasdaq's market-data feed), a 4-byte unsigned integer with 4 implied
decimals. `tick` is the tick size in the same units, `0 < tick <= 0xFFFF_FFFF` (`tick = 100` is one
cent). The result `p` is a price in the same units, on the grid: `p % tick == 0`.

| Side | Rounds | Ensures | Meaning |
|---|---|---|---|
| both | | `p % tick == 0` | the venue takes only grid prices |
| Buy | down | `p <= px < p + tick` | the largest grid price at or below the limit: never pay more |
| Sell | up | `px <= p < px + tick` | the smallest grid price at or above the limit: never sell for less |

The brackets pin `p` exactly, so a price already on the grid comes back unchanged (`p == px`): that
is a consequence of the three clauses, not a fourth one.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M243` checks that.
To try a step of the exercise on its own, copy the file and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow, ✘ `q * tick < 18446744073709551616` | the exec product may reach `2^64`: the verifier has no fact about the term `q * tick` | the lemma (R1) gives `tick * q <= px`; relate the two orders (R3) |
| possible arithmetic underflow/overflow, ✘ `clip(u64, q + 1) * tick < 18446744073709551616` | the same for `(q + 1) * tick`: a product of a sum, not expanded | expand it (R4) |
| postcondition not satisfied, ✘ `p % old(tick) == 0` | the grid clause: the verifier does not know what `%` does to a product | `lemma_mod_multiples_basic` on the product as the code writes it (R2) |
| postcondition not satisfied on a bracket, ✘ on `tmp%% <= tmp%%` or on `tmp%% < tmp%%` | a chained comparison `a <= b < c`: each side is marked on its own, and the side marked ✘ was not proved | the same facts as for the overflow error of that arm |
| assertion failed with `by (nonlinear_arith)`, or "Resource limit (rlimit) exceeded" | nonlinear_arith cannot prove the fact, or runs out of budget on it (a `%` fact) | call the vstd lemma for it instead (R2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `old(tick)` for the argument `tick` as passed, `tmp%%` for a temporary (a
chained comparison `a <= b < c` becomes `let tmp%% = a; let tmp%% = b; …`), and `clip(u64, q + 1)`
for the exec value of `q + 1` as a u64. That value equals `q + 1`, since `q <= px <= 0xFFFF_FFFF`.

---

## Part 1 · `round_to_tick`

Statement: return `p`, the grid price for the limit `px`: rounded down for a Buy and up for a Sell
(the table above). The usual body is `q = px / tick`, `r = px % tick`, then `q * tick`, or
`(q + 1) * tick` for a Sell with `r != 0`. The arithmetic is simple; the work is the facts the
verifier needs about each product.

### The equation behind `/` and `%`

**R1 · `lemma_fundamental_div_mod(x, d)`** changes the **context**. For exec `x / d` and `x % d`
with a variable `d > 0`, the verifier knows bounds only: `x % d < d` and `x / d <= x`. The lemma, in
`vstd::arithmetic::div_mod`, adds the equation `x == d * (x / d) + x % d`. Linear facts about the
product `d * q` then follow, such as `d * q <= x`. It is a proof fn: call it inside `proof { }`, on
`int` arguments (`x as int`). With only `use vstd::prelude::*;` in the file, write its full path, as
the guide does. Placeholders: `x d: u64` with `d > 0`, `q = x / d`.

| Experiment | Verifier |
|---|---|
| probe `assert(q <= x);` | ✓ known |
| probe `assert(x % d < d);` | ✓ known |
| probe `assert(d * q <= x);` | ✗ unknown |
| off R1 `proof { vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int, d as int); }` | ✗ postcondition `d * q <= x` |

The third probe sits above the lemma call: there, nothing links `d * q` to `x`.

### A multiple is on the grid

**R2 · `lemma_mod_multiples_basic(k, m)`** changes the **context**: it adds `(k * m) % m == 0`, for
`m > 0`. To the verifier `%` of a product is an unknown value, and nonlinear_arith runs out of
budget on it, so this fact comes from the lemma (in `vstd::arithmetic::div_mod`). It names the
product `k * m`: the multiplier first. Placeholders: `k m: u64` with `m > 0`, `o = k * m`.

| Experiment | Verifier |
|---|---|
| probe `assert(o % m == 0);` | ✗ unknown |
| probe `assert(o % m == 0) by (nonlinear_arith) requires o == k * m, m > 0;` | ✗ out of resource `assert(o % m == 0) by (nonlinear_arith) requires o == k * m, m > 0;` |
| off R2 `proof { vstd::arithmetic::div_mod::lemma_mod_multiples_basic(k as int, m as int); }` | ✗ postcondition `o % m == 0` |

### One product, two orders

**R3 · `lemma_mul_is_commutative(a, b)`** changes the **context**: it adds `a * b == b * a` (in
`vstd::arithmetic::mul`). Each lemma names its product in a fixed order: R1 gives `d * q`, R2 gives
`k * m`. Whether the solver relates `q * d` to `d * q` by itself depends on the rest of the
function, not on a rule you can rely on: sometimes it does, often it does not. In the guide, after
R1, the exec product `q * d` has an overflow goal that `d * q <= x` does not reach. After the call,
facts about one order are facts about the other. Placeholders: as R1.

| Experiment | Verifier |
|---|---|
| probe `assert(x == d * q + x % d);` | ✓ known |
| probe `assert(q * d <= x);` | ✗ unknown |
| off R3 `proof { vstd::arithmetic::mul::lemma_mul_is_commutative(q as int, d as int); }` | ✗ overflow `q * d` · ✘ `q * d < 18446744073709551616` |

### Expanding a product of a sum

**R4 · `lemma_mul_is_distributive_add_other_way(x, y, z)`** changes the **context**: it adds
`(y + z) * x == y * x + z * x` (in `vstd::arithmetic::mul`). A product of a sum, `(a + 1) * b`, is
one more term to the verifier: it does not expand it. With `x = b`, `y = a`, `z = 1` the lemma
expands it; `1 * b` is linear, so it is `b`. `assert(F) by (nonlinear_arith);` proves the same
expansion, as the second probe shows. Placeholders: `a b: int`.

| Experiment | Verifier |
|---|---|
| probe `assert((a + 1) * b == a * b + b);` | ✗ unknown |
| probe `assert((a + 1) * b == a * b + b) by (nonlinear_arith);` | ✓ known |
| off R4 `vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(b, a, 1);` | ✗ postcondition `(a + 1) * b == a * b + b` |

### Worked combination

**W1 · R1 + R3 + R2:** an arena of `cap` bytes hands out blocks of `size > 0` bytes. The
`n = cap / size` whole blocks that fit take `size * n` bytes: at most `cap`, and a whole number of
blocks (`b % size == 0`). The code writes `size * n`, the order R1 names, so R1 alone bounds the
product and its overflow goal. R2 gives `(n * size) % size == 0`, the other order: R3 makes the two
one value, for the `%` fact. Placeholders: `cap size: u64` with `size > 0`, `n = cap / size`.

| Experiment | Verifier |
|---|---|
| off W1 `proof { vstd::arithmetic::div_mod::lemma_fundamental_div_mod(cap as int, size as int); }` | ✗ overflow `size * n` · ✘ `size * n < 18446744073709551616` · ✗ postcondition `b <= cap` |
| off W1 `proof { vstd::arithmetic::mul::lemma_mul_is_commutative(size as int, n as int); }` | ✗ postcondition `b % size == 0` · ✘ `b % old(size) == 0` |
| off W1 `proof { vstd::arithmetic::div_mod::lemma_mod_multiples_basic(n as int, size as int); }` | ✗ postcondition `b % size == 0` · ✘ `b % old(size) == 0` |

The exercise is W1 with the product written the other way, `q * tick`: R2 on `q` and `tick` then
names the code's order, and R1's `tick * q` does not, so there R3 is needed for the overflow goal
instead of the `%` fact. Add R4, then R2 on `q + 1`, for the round up: W1 does not show that step.

## Traps

- **The rounding direction is part of the spec.** A Sell rounded down fails the Sell clause, and a
  Buy rounded up fails the Buy clause. The brackets pin `p` exactly, so no other value passes.
- **A boundary is part of the spec.** The Buy bracket is `p <= px` and `px < p + tick` (strict): a
  grid price is its own rounding, never one tick lower. Returning `px` itself fails `p % tick == 0`.
- **Every exec product has an overflow goal**, even when it is obviously small. `q * tick <= px`
  holds, but the verifier sees it only through R1 (and R3 for the order).
- **A lemma's fact is about the terms it names.** `(q * tick) % tick == 0` says nothing about
  `(q + 1) * tick`: call R2 again on `q + 1`.
- **nonlinear_arith does not do `%` of a product.** It runs out of budget (R2); use the lemma.
- **Exec `-` can underflow.** A round up written `(px - 1) / tick + 1` underflows at `px == 0`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| quotient and remainder by a variable | `let q = x / d; let r = x % d;` (with `d > 0` known) | R1 |
| the equation `x == d * q + r` | `proof { vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int, d as int); }` | R1 |
| a multiple has remainder 0 | `proof { vstd::arithmetic::div_mod::lemma_mod_multiples_basic(k as int, m as int); }` gives `(k * m) % m == 0` | R2 |
| relate `a * b` and `b * a` | `proof { vstd::arithmetic::mul::lemma_mul_is_commutative(a as int, b as int); }` | R3 |
| expand `(a + 1) * b` | `vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(b, a, 1);` (or `assert((a + 1) * b == a * b + b) by (nonlinear_arith);`) | R4 |
| a multiple `size * n <= cap` and its `%` fact | R1, then R3 on the two orders, then R2 | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
