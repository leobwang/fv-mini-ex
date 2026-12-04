# M246 · Microprice lies between bid and ask: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u64`, spec arithmetic on `int`,
`proof fn`, `proof { }` blocks, casts with `as`. **New here:** bounding a product of two variables
with `by (nonlinear_arith)`, `u128` accumulation, inequalities between products, the vstd division
lemmas `lemma_div_is_ordered` and `lemma_div_multiples_vanish`
(`use vstd::arithmetic::div_mod::{lemma_div_is_ordered, lemma_div_multiples_vanish};`, already in
`problem.rs`), and a narrowing cast proved to fit.

**The quote (frozen):** prices `bid <= ask` are in ticks (whole multiples of the venue's price
increment), sizes `bid_qty`, `ask_qty` in shares, each at most `0xFFFF_FFFF` (2^32 - 1), with
`bid_qty + ask_qty > 0`. The microprice is

    m = (bid * ask_qty + ask * bid_qty) / (bid_qty + ask_qty)      (floor, over int)

Each price is weighted by the other side's size, so a larger bid queue pulls `m` toward the ask.
For bid 100, ask 102, bid_qty 300, ask_qty 100: m = (100 * 100 + 102 * 300) / 400 = 101 (101.5
rounded down).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M246` checks that.
To try a step of the exercise on its own, copy the file and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow, ✘ `clip(u128, x) * clip(u128, y) < 340282366920938463463374607431768211456` | an exec product of two variables, not known to fit | a `by (nonlinear_arith)` bound on `x * y` above the line (R1) |
| possible arithmetic underflow/overflow, ✘ `tmp% + clip(u128, …) < 340282366920938463463374607431768211456` | a sum of products: the first product (`tmp%`) has no known bound, so the sum may not fit | bound every product, not only the last one (R1) |
| postcondition not satisfied, ✘ `tmp%% <= tmp%%` under `bid <= m <= ask` | one end of the chained bound is not known | the inequality for that end (R2), then the two division lemmas (R3, R4) |
| postcondition not satisfied on `m == …` as well | `m` is a narrowing cast of a `u128` that is not known to fit, so its value is unknown | prove `q <= ask` before `q as u64` (R5) |
| assertion failed on an `assert(…) by (nonlinear_arith) requires …` | the fact does not follow from that assert's own `requires` (the function's `requires` and earlier facts are not visible there) | add what is missing to its `requires`, such as `den == bid_qty + ask_qty` (R2) |
| precondition not satisfied at a lemma call, ✘ `tmp% <= tmp%` (or `tmp% <= num`) | the lemma's `requires` (here `x <= y`) is not known at the call | prove it first: the R2 inequality |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `x as u128` as `clip(u128, x)`, `old(bid)` for the argument `bid`, and
`tmp%`, `tmp%%` for a value it computed first (an operand, or a side of a chained `<=`):
`bid <= m <= ask` shows as two `tmp%% <= tmp%%` lines, bid end first.

---

## Part 1 · `microprice`

Statement: return `m`, the microprice above, as a `u64`, and prove `bid <= m <= ask`. The
numerator can reach about `2 * (2^32 - 1)^2`, about `2^65`, so it does not fit in `u64`.

### Products that fit

**R1 · `assert(x * y <= K * K) by (nonlinear_arith) requires x <= K, y <= K;`** changes the
**goal list**, then the **context**. An exec product of two variables adds an overflow goal, and
the verifier does not prove it from bounds on the factors: it does not multiply bounds. The assert
proves the product's bound from its own `requires` (plus the type range of each machine-typed
variable), and afterwards the bound is known, so the exec `*` is safe. Two products of 32-bit
values add up past `2^64`, so the sum is computed in `u128`: widen each factor first,
`(w0 as u128) * (h0 as u128)`. Placeholders: two rectangles `w0 × h0`, `w1 × h1`, each side at most
`0xFFFF_FFFF` (in the exercise: `bid * ask_qty` and `ask * bid_qty`).

| Experiment | Verifier |
|---|---|
| off R1 `assert(w0 * h0 <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith) requires w0 <= 0xFFFF_FFFF, h0 <= 0xFFFF_FFFF;` | ✗ overflow `(w0 as u128) * (h0 as u128)` · ✘ `tmp% + clip(u128, clip(u128, w1) * clip(u128, h1)) < 340282366920938463463374607431768211456` |
| off R1 `assert(w1 * h1 <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith) requires w1 <= 0xFFFF_FFFF, h1 <= 0xFFFF_FFFF;` | ✗ overflow `(w1 as u128) * (h1 as u128)` · ✘ `clip(u128, w1) * clip(u128, h1) < 340282366920938463463374607431768211456` |
| probe `let bad: u64 = w0 * h0 + w1 * h1;` | ✗ overflow `let bad: u64 = w0 * h0 + w1 * h1;` · ✘ `tmp% + clip(u64, w1 * h1) < 18446744073709551616` |

Without the first step Verus reports two overflow errors on the line (the first product and the
sum) and prints the tree for the sum only. The probe runs with both steps in place: each product
fits in `u64`, their sum does not.

### Comparing products

**R2 · `assert(F) by (nonlinear_arith) requires A;` for an inequality between products** changes
the **goal**, then the **context**. Without it the verifier does not know that multiplying both
sides of `a <= b` by `x >= 0` keeps the order, nor even `x * (a + b) == x * a + x * b`. Inside the
block only `A` is visible (and type ranges): the function's `requires` and earlier facts are not,
so a name for a product, such as `t == x * b`, must be stated in `A` again. Placeholders: `x a b t:
int` with `0 <= x`, `a <= b`, `t == x * b`.

| Experiment | Verifier |
|---|---|
| probe `assert(x * a <= x * b);` | ✗ unknown |
| probe `assert(x * (a + b) == x * a + x * b);` | ✗ unknown |
| probe `assert(x * a <= t) by (nonlinear_arith) requires 0 <= x, a <= b;` | ✗ assertion `assert(x * a <= t) by (nonlinear_arith) requires 0 <= x, a <= b;` |
| off R2 `assert(x * a <= t) by (nonlinear_arith) requires 0 <= x, a <= b, t == x * b;` | ✗ postcondition `x * a <= t,` |

The third probe fails although `t == x * b` is a `requires` of the function: the assert does not
see it.

### Dividing an inequality

**R3 · `lemma_div_is_ordered(x, y, d);`** changes the **context**. Its `requires` `x <= y` and
`0 < d` are goals at the call, and afterwards `x / d <= y / d` is known. Division by a variable is
monotone, but the verifier does not know that by itself. A `nonlinear_arith` assert with
`x <= y, 0 < d` in its `requires` also proves it (the probe), and in the exercise one such assert
may replace the whole division step (see W1). Placeholders: `x y d: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(x / d <= y / d) by (nonlinear_arith) requires x <= y, 0 < d;` | ✓ known |
| off R3 `lemma_div_is_ordered(x, y, d);` | ✗ postcondition `x / d <= y / d,` |

**R4 · `lemma_div_multiples_vanish(x, d);`** changes the **context**: for `0 < d` it gives
`(d * x) / d == x`, which is not known by itself for a variable `d`. The fact is about the term
`(d * x) / d`, with `d` first. The same quotient written `(x * d) / d` is not always matched to it
(the probe fails), so the safest habit is to write the products in your inequalities the lemma's
way, `d * x`. (In the exercise the other order happens to verify too.) Placeholders: `x d: int`.

| Experiment | Verifier |
|---|---|
| off R4 `lemma_div_multiples_vanish(x, d);` | ✗ postcondition `(d * x) / d == x,` |
| probe `assert((x * d) / d == x);` | ✗ unknown |

### Back to u64

**R5 · a narrowing cast `q as u64`** (from `u128`) changes the **context** only when `q` is known to
fit: then `q as u64 == q`. Otherwise the cast's value is unknown (it is not known to be
`q % 2^64`), and nothing about it can be proved. There is no error at the cast itself; the failure
shows up at the clause that uses the result. Placeholders: `q: u128`, `cap: u64`, with
`requires q <= cap` as the fact that makes it fit (in the exercise the fact is `q <= ask`, from
R3 and R4).

| Experiment | Verifier |
|---|---|
| off R5 `requires q <= cap,` | ✗ postcondition `r == q,` |
| probe `assert((q + cap) as u64 == q + cap);` | ✗ unknown |

### Worked combination

**W1 · R1 + R2 + R3 + R4:** the pixels of a progress bar to fill, `width * done / total` rounded
down, are at most `width` (with `done <= total`, `total > 0`). Bound the product (R1); then, in a
proof block, `width * done <= total * width` (R2, with `total` first, as R4 states it); divide both
sides by `total` (R3); and `(total * width) / total == width` (R4).

| Experiment | Verifier |
|---|---|
| off W1 `assert(width * done <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith) requires width <= 0xFFFF_FFFF, done <= 0xFFFF_FFFF;` | ✗ overflow `let px = width * done / total;` · ✘ `width * done < 18446744073709551616` |
| off W1 `assert(width * done <= total * width) by (nonlinear_arith) requires done <= total;` | ✗ precondition `lemma_div_is_ordered(width * done, total * width, total as int);` · ✘ `tmp% <= tmp%` |
| off W1 `lemma_div_is_ordered(width * done, total * width, total as int);` | ✗ postcondition `px <= width,` · ✘ `px <= old(width)` |
| off W1 `lemma_div_multiples_vanish(width as int, total as int);` | ✗ postcondition `px <= width,` · ✘ `px <= old(width)` |

The exercise is W1 with two products in a `u128` numerator (R1), a denominator that is a sum, both
ends of the bound (`den * bid <= num` as well as `num <= den * ask`, so two R2 asserts whose
`requires` say what `num` and `den` are, and four lemma calls), and a `u128` result narrowed to
`u64` (R5). Instead of the two R2 asserts and the four calls, one `nonlinear_arith` assert on
`bid <= q <= ask` is also accepted (R3's probe, scaled up): its `requires` must state
`bid <= ask`, what `num`, `den` and `q` are, and `den > 0` (leave out `q`'s or `den > 0` and it
fails). The lemma route is the one this guide teaches step by step.

## Traps

- **The `nonlinear` attribute is banned.** `#[verifier::nonlinear]` on the function proves the
  whole thing at once; the checker rejects it. `by (nonlinear_arith)` on a single assert is
  allowed, and is needed for R1 and R2.
- **The verifier does not multiply bounds** (R1). `ask <= 0xFFFF_FFFF` and `bid_qty <= 0xFFFF_FFFF`
  do not give a bound on `ask * bid_qty` without a `nonlinear_arith` assert. Bound every product,
  not only the last one: the sum's overflow check needs both.
- **`u64` is too small for the numerator's sum**: `2 * (2^32 - 1)^2 > 2^64`. Each product is at
  most `(2^32 - 1)^2 < 2^64`, so once R1 bounds it, it fits in `u64`; it is the sum that needs
  `u128` (the R1 probe: `✘ tmp% + clip(u64, w1 * h1) < 18446744073709551616`). Widening the
  factors, `(bid as u128) * (ask_qty as u128)`, and widening each product,
  `(bid * ask_qty) as u128`, both work.
- **A `nonlinear_arith` assert sees only its own `requires`** (R2). Names such as `num` and `den`
  are just variables inside it: state `den == bid_qty + ask_qty` and
  `num == bid * ask_qty + ask * bid_qty` there, and `bid <= ask`.
- **Both ends are part of the spec.** The ask end alone makes the cast fit and proves the equality;
  without the bid end `bid <= m <= ask` still fails.
- **Divisor first is the safe order** (R4): the lemma's fact is `(d * x) / d == x`, and
  `(x * d) / d` is not always matched to it (R4's probe). In this exercise `bid * den` verifies
  too, but `den * bid` never needs luck.
- **The cast hides the error** (R5). A missing bound shows up as a failed `m == …`, not at
  `q as u64`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an exec product of two variables that cannot overflow | `assert(x * y <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith) requires x <= 0xFFFF_FFFF, y <= 0xFFFF_FFFF;` above it | R1 |
| a sum of products past `u64` | `(a as u128) * (b as u128) + (c as u128) * (d as u128)` | R1 |
| an inequality between products | `assert(x * a <= t) by (nonlinear_arith) requires 0 <= x, a <= b, t == x * b;` | R2 |
| divide both sides of `x <= y` by `d > 0` | `lemma_div_is_ordered(x, y, d);` gives `x / d <= y / d` | R3 |
| `(d * x) / d` is `x` | `lemma_div_multiples_vanish(x, d);` (product written `d * x`) | R4 |
| a `u128` back to `u64` with its value | prove `q <= cap` (any `u64` bound), then `q as u64` | R5 |
| a bound on `a * w / d` from `w <= d`, `0 <= a`, `0 < d` | `assert(a * w <= d * a) by (nonlinear_arith) requires 0 <= a, w <= d;` `lemma_div_is_ordered(a * w, d * a, d);` `lemma_div_multiples_vanish(a, d);` (`0 <= a` is implied when `a` is a `u64`, as in W1; `0 < d` is a goal at both calls) | W1 |
| the division step in one assert | `assert(lo <= q <= hi) by (nonlinear_arith) requires …, q == n / d, d > 0;` (every fact it uses, in its `requires`) | R3, W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
