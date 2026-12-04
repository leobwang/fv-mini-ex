# H101 · Field multiplication in radix 2^51: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `spec fn`, `proof fn` and
`proof { }` blocks, fixed-size arrays `[T; N]` and `a[i]` in specs; `assert … by (bit_vector)` on
`&` and `>>` (E125); the radix-2^51 value `val`, the split lemma called on every word of a carry
chain, and a top carry folded into limb 0 times 19 (M182); `assert … by (nonlinear_arith) requires
…` (M021, M025). **New here:** a product of two multi-limb numbers expanded row by row with
`nonlinear_arith` (R1, R2), the fold of the high columns by `2^255 = p + 19`, a bound before a
widened product (R3), a carry chain on `u128` words narrowed to `u64` limbs (R4),
`lemma_mod_multiples_vanish` (R5), and splitting one long proof into helper functions so each stays
under the resource limit.

**Words.** *p* is `2^255 - 19`, the prime of Curve25519. A *field element* is a number mod p, stored
as five `u64` *limbs* of radix `2^51`: `val(l) = l[0] + l[1]·2^51 + l[2]·2^102 + l[3]·2^153 +
l[4]·2^204` over unbounded integers. `radix51(x0, …, x4)` is the same sum over five `int`s (a helper
outside the spec). The *schoolbook product* of two such numbers has nine *columns*: column `k` is
`Σ_{i+j=k} a_i·b_j` at weight `2^(51k)`, for `k = 0 … 8`. A column of weight `2^(255 + 51j)` equals
`(p + 19)·2^(51j)` times its sum, so mod p it moves to column `j` multiplied by 19: that is the
*fold*, and it leaves the five accumulators `c0 … c4` of the GOAL. A *carry chain* then cuts every
accumulator to its low 51 bits and adds the rest, `c >> 51`, to the next one (*weak reduction*: the
limbs end just above 51 bits, not below p). `x % m` in specs is the non-negative remainder, and
`a ≡ b (mod p)` means `a % p == b % p`.

**Why `/` and `nonlinear` are banned.** An exec `c / 0x8_0000_0000_0000` (a literal divisor) is
linear arithmetic for the default solver, so a carry written with `/` needs no split lemma. The
`#[verifier::nonlinear]` attribute turns on nonlinear reasoning for a whole function; it replaces
`mul_wide`'s bound step. `%` stays allowed: the proof needs it to state congruences, and an exec
`c % 2^51` alone still leaves the carry `c >> 51` to the split lemma.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H101` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| "function body check: Resource limit (rlimit) exceeded" on `fe_mul` | the solver tried to find the product's class mod p by itself and ran out | in `fe_mul`: the `lemma_mul_fold` call and the `lemma_mod_multiples_vanish` call (R2, R5); a wrong column (a missing `19 *`) shows up the same way, so compare the columns with the GOAL |
| postcondition not satisfied, on `val(r) % p() == (val(*a) * val(*b)) % p()` in `fe_mul` | the same missing `lemma_mul_fold` call, when the solver gives up cleanly instead of running out: which of the two you get depends on how the proof block is written (measured: `let (a0, …, a4) = (…);` gives rlimit, ten separate `let a0 = a[0] as int;` lines give this) | the `lemma_mul_fold` call (R2) |
| the same on `weak_reduce`, or on a function that holds the whole computation | too much in one function: the `%` search, or every product and carry at once | put each piece in its own helper (the milestones); in `weak_reduce`, state `p() * carry + val(r) == radix51(c0, …, c4)` as an assert and then call `lemma_mod_multiples_vanish` (R5) |
| a run that does not finish for minutes | one `nonlinear_arith` step on a whole multi-limb product (measured: four limbs times four did not finish in 100 s) | one row at a time (R1, R2) |
| possible arithmetic underflow/overflow, on `(x as u128) * (y as u128)` | the solver does not multiply the bounds of `x` and `y` | a `nonlinear_arith` bound before the product (R3) |
| possible arithmetic underflow/overflow, on `c + (d >> 51)` or on `… + 19 * carry` | the verifier does not know how big a carry is | call the split lemma on that word first (R4) |
| postcondition not satisfied, on a limb bound `r[i] < …` | a kept part `x & mask` is not known to be below `2^51`, or a carry was not added where it belongs | the split call on that word (R4); the extra carry from limb 0 into limb 1 |
| assertion failed, on `assert(p() * (carry as int) + val(r) == radix51(…))` in `weak_reduce` (without that assert: postcondition not satisfied, on `val(r) % p() == …`) | the value relation is false: the top carry without its factor 19, no `e0 >> 51` into limb 1, a carry added to the wrong limb; or, when an overflow error comes with it, a split call is missing | compare the code with the GOAL's algorithm; the split call on every word (R4) |
| postcondition not satisfied, on a row or product equation (`x * radix51(…) == …`) | a distributing step or a row lemma call is missing | R1, R2 |
| assertion failed, on `assert(x * y < …) by (nonlinear_arith)` | an input bound is not in the assert's `requires`; `nonlinear_arith` sees nothing else | restate both bounds there (R3) |
| `! line N: banned for this problem: /` (from `./check`) | a `/` (or `checked_div`, `nonlinear`) outside the spec regions, proof code included | `>> 51` with the split lemma |
| note: function body check: not all errors may have been reported | Verus stopped after the first errors in this function | fix those; the rest show on the next run |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees `tmp%` is an intermediate value Verus named, `old(x)` is the parameter `x` as passed in,
and `clip(u64, e)` is `e` cut to the `u64` range. Big literals are printed in decimal.

---

## Part 1 · `fe_mul` (milestones `lemma_row`, `lemma_mul_fold`, `mul_wide`, `weak_reduce`)

Statement: for `a, b` with every limb `< 2^54`, return `r` with every limb `< 2^52` and
`val(r) % p() == (val(a) * val(b)) % p()`, the way dalek's `FieldElement51::mul` does it: five
folded accumulators in `u128`, then a carry chain.

### The product, one row at a time

**R1 · `assert(x * (sum) == (expanded)) by (nonlinear_arith);`** changes the **goal**: the default
solver does not distribute a variable over a sum, not even `x * (y0 + y1) == x * y0 + x * y1`. One
`nonlinear_arith` step proves a *row* of the schoolbook product: one limb `x` times a whole number is
the sum of the products `x * y_j` at the same literal weights. Placeholders: `x` and the three limbs
`y0, y1, y2` of a radix-`2^12` number, as `int`s.

| Experiment | Verifier |
|---|---|
| probe `assert(x * (y0 + y1) == x * y0 + x * y1);` | ✗ unknown |
| off R1 `assert(x * (y0 + y1 * pow2_12() + y2 * pow2_24()) == x * y0 + (x * y1) * pow2_12() + (x * y2) * pow2_24()) by (nonlinear_arith);` | ✗ postcondition `x * (y0 + y1 * pow2_12() + y2 * pow2_24()) == x * y0 + (x * y1) * pow2_12() + (x * y2) * pow2_24(),` |

In the exercise the row has five terms at the weights `2^0 … 2^204` (milestone `lemma_row`).

**R2 · one distributing step, then a row lemma per limb** changes the **context**. Name the second
factor `v` with `let`; one `nonlinear_arith` step writes `(x0 + x1·K)·v` as `x0·v + (x1·v)·K`; each
row call then rewrites `x_i·v` as products `x_i·y_j` at literal weights. Every product `x_i * y_j` is
now a single unknown for the linear solver, so regrouping them by weight (the columns) needs no
further step. A single `nonlinear_arith` step on the whole product would avoid the rows, but for four
or more limbs it does not finish (measured: 4×4 ran past 100 s). Inside a `nonlinear_arith`
step a `let` name is only a name: the default solver knows `v`'s value (first probe), the
`nonlinear_arith` step does not (second probe). The distributing step holds for any `v`, so it
does not need the value, and that keeps it small. A call of a non-recursive spec fn in the formula
(`radix51(…)`) is unfolded inside `nonlinear_arith`, so `lemma_row`'s step works with `radix51` or
with the sum written out. Placeholders: `x0, x1` (two limbs)
times `y0, y1, y2` (three), radix `2^12`; `0x10_0000_0000int` is `2^36`.

| Experiment | Verifier |
|---|---|
| probe `assert(v == y0 + y1 * pow2_12() + y2 * pow2_24());` | ✓ known |
| probe `assert(v == y0 + y1 * pow2_12() + y2 * pow2_24()) by (nonlinear_arith);` | ✗ unknown |
| off R2 `assert((x0 + x1 * pow2_12()) * v == x0 * v + (x1 * v) * pow2_12()) by (nonlinear_arith);` | ✗ postcondition `(x0 + x1 * pow2_12()) * (y0 + y1 * pow2_12() + y2 * pow2_24())` |
| off R2 `r1_row(x0, y0, y1, y2);` | ✗ postcondition `(x0 + x1 * pow2_12()) * (y0 + y1 * pow2_12() + y2 * pow2_24())` |
| off R2 `r1_row(x1, y0, y1, y2);` | ✗ postcondition `(x0 + x1 * pow2_12()) * (y0 + y1 * pow2_12() + y2 * pow2_24())` |

In the exercise this is the body of `lemma_mul_fold`: one distributing step over five terms, then
`lemma_row` on `a0 … a4`. The fold by `2^255 = p + 19` in its `ensures` comes for free once the rows
are known, because `pow2_51() … pow2_204()` and `p()` are inline literals (W1).

### A product that fits

**R3 · `assert(x * y < B) by (nonlinear_arith) requires …;` before a widened product** changes the
**goal list**: the exec `(x as u64) * (y as u64)` has an overflow goal, and the default solver does
not multiply the bounds `x < 2^14`, `y < 2^14` to discharge it. The assert proves the bound;
`nonlinear_arith` sees only its own `requires` (not the function's), so each input bound is restated
there. Placeholders: `x, y: u32` below `2^14`, the bound `2^28`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u64 = (x as u64) * (y as u64);` | ✗ overflow `let bad: u64 = (x as u64) * (y as u64);` · ✘ `clip(u64, x) * clip(u64, y) < 18446744073709551616` |
| off R3 `x < 0x4000,` | ✗ assertion `assert(x * y < 0x1000_0000) by (nonlinear_arith)` |
| off R3 `y < 0x4000,` | ✗ assertion `assert(x * y < 0x1000_0000) by (nonlinear_arith)` |

In the exercise (milestone `mul_wide`) the inputs are `u64` below `2^54`, the product is in `u128`
and the bound is `2^108`. That bound is what makes the accumulators fit: `c0` is at most one product
plus `19 · 4` products, `< 77 · 2^108 < 2^115`, and the linear solver adds those bounds by itself.

### The carry chain on wide words

**R4 · a split lemma on a wide word, before narrowing its parts** changes the **context**: after the
call, `x & 0xFFF < 2^12` and `x == (x & 0xFFF) + (x >> 12)·2^12` are known for the `u64` `x`. The
casts to `u32` are not what is missing (the probe shows that `(x >> 12) as u32` keeps its value
here); the equation that ties the two parts back to `x` is. Placeholders: `x: u64` below `2^32`,
split at bit 12 into two `u32` limbs.

| Experiment | Verifier |
|---|---|
| probe `assert((x >> 12) as u32 == x >> 12);` | ✓ known |
| off R4 `proof { r4_split(x); }` | ✗ postcondition `val2(r) == x,` |

For an array literal `[e0, e1]` returned or bound with `let`, `r[i]` is known to be the `i`-th
entry, so `val2(r)` and a bound on every `r[i]` need no extra step (the `off R4` row fails only on
the missing equation). In the exercise the words are `u128` accumulators, split at bit 51 with the mask
`0x7_FFFF_FFFF_FFFF`, and the limbs are cast to `u64`. The split lemma is M182's on a `u128` (write
it yourself; it is not a milestone). Call it on **every** word before its `&` or `>>` is used:
`c0`, `d1 … d4` and `e0`.

### Congruences mod p

**R5 · `lemma_mod_multiples_vanish(k, x, m);`** (`use vstd::arithmetic::div_mod::lemma_mod_multiples_vanish;`)
changes the **context**: `(m * k + x) % m == x % m` becomes known, for any `int`s `k`, `x` and any
`m > 0`. It is stated for that exact shape: `(x + k * m) % m` is a different term and stays unknown.
With a literal modulus and a small context the default solver manages alone (the second probe); in
`fe_mul`, with every product and both lemma facts in view, it runs out of resources instead, and the
call replaces that search. Placeholders: `x, k, m` as `int`s, `m > 0`; the toy modulus `q() = 2^24 - 3`.

| Experiment | Verifier |
|---|---|
| off R5 `lemma_mod_multiples_vanish(k, x, m);` | ✗ postcondition `(m * k + x) % m == x % m,` |
| probe `assert((x + k * m) % m == x % m);` | ✗ unknown |
| probe `assert((x + k * q()) % q() == x % q());` | ✓ known |

In the exercise it is used twice. In `weak_reduce`, the chain makes `p·carry + val(r)` equal to
the accumulators' value, linearly: assert that equation, then call
`lemma_mod_multiples_vanish(carry as int, val(r), p())` on it. In
`fe_mul`, `lemma_mod_multiples_vanish(k, C, p())` with `C = radix51(c0, …, c4)` and `k` the
multiple of `p` in `lemma_mul_fold`'s `ensures`. The two `% p()` facts then meet at `C % p()`.

### Worked combinations

**W1 · R1 + R2:** a two-limb times a three-limb number, folded mod `q = 2^24 - 3`. After R2 the
product is four columns of weights `2^0 … 2^36`. Since `2^24 = q + 3` and `2^36 = 2^12·q + 3·2^12`,
the two high columns move to the low two times 3, plus a multiple of `q`. That is linear, so the one
call is the whole proof.

| Experiment | Verifier |
|---|---|
| off W1 `r2_rows(x0, x1, y0, y1, y2);` | ✗ postcondition `(x0 + x1 * pow2_12()) * (y0 + y1 * pow2_12() + y2 * pow2_24())` |

`lemma_mul_fold` is W1 with five limbs on each side, nine columns, the factor 19 and the modulus
`p`.

**W2 · R4 (+ R3's bounds):** weak reduction of two wide accumulators `c0, c1` (value
`c0 + c1·2^12`) into two `u32` limbs. Carry `c0`'s high part into `c1`, take the top carry, put it
back into limb 0 times 3 (it is worth `carry·2^24 = carry·q + 3·carry`), and carry limb 0 once more
into limb 1. The second output is the top carry, so the value relation is exact.

| Experiment | Verifier |
|---|---|
| off W2 `proof { r4_split(c0); }` | ✗ overflow `let d1 = c1 + (c0 >> 12);` · ✗ overflow `let e0 = (c0 & 0xFFF) + 3 * carry;` · ✗ postcondition `r.0[1] < 0x8_0000,` · ✘ `tmp% + clip(u64, 3 * carry) < 18446744073709551616` |
| off W2 `proof { r4_split(d1); }` | ✗ overflow `let e0 = (c0 & 0xFFF) + 3 * carry;` · ✘ `3 * carry < 18446744073709551616` |
| off W2 `proof { r4_split(e0); }` | ✗ overflow `((d1 & 0xFFF) + (e0 >> 12)) as u32` · ✗ postcondition `r.0[0] < pow2_12(),` · ✘ `tmp% + (e0 >> 12) < 18446744073709551616` |

`weak_reduce` is W2 with five `u128` accumulators, bit 51, the factor 19, and a `%` ensures in place
of the returned carry (R5 closes it).

The exercise puts the pieces in helpers: `fe_mul` computes `c0 … c4` with `mul_wide` (R3), calls
`weak_reduce` (W2, R5), and closes with `lemma_mul_fold` (W1) and R5.

## Traps

- **One function for everything sits at the edge of the resource limit.** With every product,
  every carry and the `%` ensures in one body, the measured version passes at rlimit 10 only with
  every proof step in place and fails at 5 ("rlimit exceeded"); one missing step and it fails at 10
  too, with no hint which. The milestones are the cut: rows and fold as proof fns, the product and
  the carry chain as exec helpers whose `ensures` carry only what `fe_mul` needs.
- **One `nonlinear_arith` step on the whole product does not finish.** Four limbs times four ran
  past 100 s. Go one row at a time (R1, R2).
- **The bound before the product, with both bounds in `requires`.** `nonlinear_arith` does not see
  the function's `requires` (R3).
- **A split call before every `&` and `>>`**, on the exact word: `c0`, `d1 … d4`, `e0`. A missing
  one shows up as an overflow on the next `+`.
- **The top carry goes to limb 0 times 19, then limb 0 is masked again and `e0 >> 51` goes into
  limb 1.** The top carry is below about `2^64 + 2^14`, so `e0 = (c0 & mask) + 19·carry` can
  reach about `2^68`. Leave limb 0 unmasked (`e0 as u64`) and the cast cuts it to 64 bits: Verus
  only notes "recommendation not met: value may be out of range" on the cast, and the error is
  "assertion failed" on the linear assert (with `e0 >> 51` dropped as well, also "postcondition
  not satisfied" on the limb bound). Mask it but drop `e0 >> 51` and only the assert fails: the
  limbs are small, the value is wrong.
- **`19 *` on every folded product.** A column without it is a wrong value, and in `fe_mul` that
  shows up as "rlimit exceeded", not as a clean failure: check the columns against the GOAL first.
- **`lemma_mod_multiples_vanish` is stated as `(m * a + b) % m == b % m`.** Pass `a` and `b` so that
  the value you have is `m * a + b` up to linear rearrangement; `(b + a * m) % m` with a variable `m`
  is not matched.
- **`weak_reduce`'s last proof block is a margin, and the margin matters.** With the linear assert
  and the `lemma_mod_multiples_vanish` call, `weak_reduce` verifies at rlimit 2. Without one of
  them it still passes `./check` (rlimit 10), but measured it then fails at the solutions' limit
  (rlimit 5) as soon as `fe_mul` is written differently, although `weak_reduce` itself did not
  change; without both it fails at 5 as is. Keep both.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one row of a product | `assert(x * (b0 + b1 * W1 + …) == x * b0 + (x * b1) * W1 + …) by (nonlinear_arith);` | R1 |
| a whole product | `let v = …; assert((a0 + a1 * W1 + …) * v == a0 * v + (a1 * v) * W1 + …) by (nonlinear_arith);` then a row call per limb | R2 |
| fold column `k + 5` into column `k` | `2^255 = p + 19`: linear once the rows are known; nothing to write | R2, W1 |
| a product that cannot overflow | `assert(x * y < B) by (nonlinear_arith) requires x < X, y < Y;` then `(x as u128) * (y as u128)` | R3 |
| the split at bit 51 of a `u128` | `x & 0x7_FFFF_FFFF_FFFF < pow2_51()`, `x == (x & 0x7_FFFF_FFFF_FFFF) + (x >> 51) * pow2_51()`, each `by (bit_vector)` | R4 |
| carry one accumulator up | `proof { split(c0); } let d1 = c1 + (c0 >> 51);` | R4, W2 |
| fold the top carry | `let e0 = (c0 & mask) + 19 * carry;` then `e0 >> 51` into limb 1 | W2 |
| a limb | `(d & 0x7_FFFF_FFFF_FFFF) as u64` | R4 |
| `(m * k + x) % m == x % m` | `lemma_mod_multiples_vanish(k, x, m);` | R5 |
| close `weak_reduce`'s `%` ensures | `assert(p() * (carry as int) + val(r) == radix51(c0 as int, …));` then the R5 call | R5, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
