# Verus 02 · Machine arithmetic and overflow

Catalog section for `verus/medium|hard/02_machine_arithmetic_and_overflow/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E081–E084 and M021. M021 learner: solved with no hints in 6 runs and passed on the first ./check.)

- **Shape.** There is no state machine and no channel, crash or leakage model. Each problem is one or two pure exec fns on fixed-width words, and the `ensures` states the int value. Frozen names that later problems repeat verbatim:
  - `spec fn abs(x: int) -> int { if x < 0 { -x } else { x } }`, frozen inside the BEGIN SPEC region of the fn that uses it.
  - The `magnitude(x: i64) -> (r: u64)` route `(-(x + 1)) as u64 + 1` (M022 reuses it).
  - Results: `r`; a word pair `(r.0, r.1)` with high first; locals `q = a / b`, `m = a % b`.
  - Ghost true times: `Ghost(ta): Ghost<int>`, `Ghost(tb): Ghost<int>`.
- **Counter model** (the topic's only "model"). Write `requires a == ta % 0x1_0000_0000, b == tb % 0x1_0000_0000, -0x8000_0000 < ta - tb < 0x8000_0000`. The window always goes in the frozen `requires`, and the body never reads a ghost.
- **Spec style.**
  - Powers of two are hex literals with `_` groups (`0x1_0000_0000_0000_0000`), never `^`, which is XOR.
  - Parenthesise casts in comparisons: `(a as int) * (b as int) + (c as int) <= i64::MAX`. A bare `x as int < …` does not parse.
  - Unsigned specs may use bare u64 names, which are promoted to int.
  - Characterize results without `/` when the exec code divides (M021).
- **File layout.**
  - Header: `// ID | Title | time | constructs`, then `GOAL` prose naming the frozen standard subset and explaining any ban.
  - Add a `BANNED:` line only when there is a real shortcut: `i128` in E081; `checked_next_multiple_of, nonlinear` in M021. Ban the `nonlinear` attribute whenever products are the lesson.
  - Then the standard `GUIDE` block. With two fns it says "Each function below has a SKELETON".
  - Imports: `use vstd::prelude::*;` plus named lemma imports, e.g. `use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;`. No globs.
  - Solutions carry `// WHY:` comments. HINTS H1–H3 go after `} // verus!`, and H3 is a near-solution.
- **SKELETON** (`/* SKELETON · <fn>` above each spec region).
  - Numbered steps end with a right-aligned entry tag (`R2`, `R2 R3`).
  - Every `by (nonlinear_arith)` step is given in its exact form with its full `requires` list, e.g. `assert(q < a) by (nonlinear_arith) requires a == b * q + m, m > 0, b > 0;`. The M021 learner had to adapt the guide's `2 * q <= x, d >= 2` form, so state the exercise's form in the SKELETON.
  - The `Checkpoints.` paragraph quotes Verus's exact kind and the clause it points to. It always includes the naive body: `a > b`, plain `b - a`, `(a + b - 1) / b`, `2 * m < b`, `p >> 64`, `x as u64`.
- **Guide placeholders: shrink one width, rename, change the function.**
  - i64/u64 become i32/u32.
  - u64→u128 widening becomes u32→u64.
  - The u32 jiffies counter becomes a u16 counter mod `0x1_0000`.
  - The word split becomes u64→two u16.
  - Division `a, b` becomes `x, d`, and the functions change too: round-down, strictly-above, gaps.
  - Write a `// ---- the guide's own objects ----` block, even if it says only "None: the entries work on …".
  - Part W names what it avoids, e.g. "(no ceiling, no rounding to nearest)".
  - When the toggled step is an assignment, pre-declare `let mut r: u16 = 0;` so the off-experiment still compiles.
- **Measured facts: what closes by itself.**
  - `/` and `%` by a literal K: `x == x / K * K + x % K` and `0 <= x % K < K`.
  - Exec `x % d < d` and `x / d <= x` for a variable `d`.
  - `wrapping_sub`'s spec `(x - y) % 2^w`, and `b.wrapping_sub(a) == (tb - ta) % 2^32` straight from the counter `requires`.
  - The half-range sign lemma `-2^15 < e < 2^15 ==> (e < 0 <==> e % 2^16 >= 2^15)`: the proof body is empty.
  - `% 2` parity of `q + 1`, and unfolding `abs`.
  - Checked i128 chains: `(a as i128).checked_mul(b as i128)?.checked_add(c as i128)?` needs no proof.
- **Measured facts: what needs a step.**
  - The div-mod equation for a variable divisor: `lemma_fundamental_div_mod(a as int, b as int)`. It states the product as `b * q`. A fact about `q * b` matches only sometimes (`assert(q * b == a)` fails where `b * q == a` holds), so write `b * q`.
  - Multiplying out `(q + 1) * b` needs `by (nonlinear_arith)`.
  - Any u128/i128 product needs a `by (nonlinear_arith)` bound first. The bound must be tight (`a * b <= u64::MAX * u64::MAX`), because `u128::MAX` leaves the later `+` overflowing.
  - `nonlinear_arith` sees only its own `requires`. Each listed fact becomes a goal, which fails as "requires not satisfied" when the fact is not yet known.
- **Measured facts: unknown or unsupported.**
  - Unknown values: `>>` with no bit_vector bridge, truncating `p as u64`, and `x as u64` / `d as i32` out of range. The note is "value may be out of range of the target type".
  - Compile error "not supported": `abs`, `unsigned_abs`, `wrapping_neg`, `checked_neg`, `u64::div_ceil`, `next_multiple_of`.
  - An i64 `checked_mul(b)?.checked_add(c)` chain is not exact, because a signed None has two causes.
- **Cheatsheet output notation.**
  - Explain tree spellings: `old(x)`, `clip(T, …)`, `0 - x` for `-x`, decimal literals (`18446744073709551616` is 2^64), and `tmp%%` for chained comparisons.
  - `✗ overflow` is shorthand for Verus's "possible arithmetic underflow/overflow". When the tree shows `0 <= d - m`, call it an underflow in the prose.
- **Avoid (from the learner).** When a postcondition fails, the ✔/✘ tree can mark every `ensures` clause ✘, including ones that hold (round-half-up in M021). Every "How to read" row and every checkpoint must say to fix the clause under `failed this postcondition`, not every ✘. Do not write a bare "look at the ✘ part only".
- **Catalog drift to fix before the batches.**
  - E082 is now i64 with an i128 checked chain (the catalog says u64, 1-3 min).
  - E083 is now `mul_add_wide(a, b, c, d)` with `a * b + c + d`, the H008 milestone-1 shape (the catalog says `mul_wide(a, b)`).
  - M021 needs no `lemma_mod_pos_bound`.
  - References use current IDs (E001, E030, E040, E043, E044, E046, E047, E048, M019).

Files read:
- /home/leobwang/code/learn/fv-mini-ex/verus/easy/E081_magnitude_of_any_i64/
- /home/leobwang/code/learn/fv-mini-ex/verus/easy/E082_checked_multiply_add/
- /home/leobwang/code/learn/fv-mini-ex/verus/easy/E083_widening_multiply_hi_lo/
- /home/leobwang/code/learn/fv-mini-ex/verus/easy/E084_wraparound_timer_comparison/
- /home/leobwang/code/learn/fv-mini-ex/verus/medium/02_machine_arithmetic_and_overflow/M021_rounding_division_modes/
- /home/leobwang/code/learn/fv-mini-ex/plan/catalog/verus/02_machine_arithmetic_and_overflow.md
- /home/leobwang/code/learn/fv-mini-ex/plan/BUILD_SPEC.md (§8, §13)


**Scope:** Verus 02 teaches how fixed-width machine arithmetic relates to unbounded int specs. It covers overflow obligations and bounds, the std checked/wrapping/saturating specs, signed asymmetry, truncating vs Euclidean division, u128 widening and multi-word carries, bridging bits and arithmetic with `by (bit_vector)` and vstd::bits, fixed-point saturation, and the classic division-free modular algorithms (multiply-shift, Barrett, Montgomery, Newton–Hensel). Boundary: bit encodings, popcount and CRC belong to 10_bits_bytes_encodings. Gate-level adders and multipliers belong to 11_hardware_arithmetic. Fixed-limb field arithmetic (2^255−19) and constant-time code belong to 15. Sorting and searching belong to 03. Everything here concerns one word or a little-endian limb vector, with a value spec over int.

**Libraries and features:** vstd::prelude. vstd::arithmetic::div_mod: lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse (needs d > 0), lemma_add_mod_noop, lemma_sub_mod_noop, lemma_mul_mod_noop_left/right/general, lemma_mod_bound, lemma_mod_pos_bound, lemma_mod_twice, lemma_mod_mod(x, a, b), lemma_mod_multiples_basic, lemma_mod_multiples_vanish, lemma_small_mod, lemma_div_is_ordered, lemma_div_is_ordered_by_denominator, lemma_div_pos_is_pos, lemma_div_plus_one, lemma_div_multiples_vanish, lemma_mod_breakdown, lemma_div_denominator, broadcast group_div_basics. vstd::arithmetic::mul: lemma_mul_inequality, lemma_mul_strict_inequality, lemma_mul_is_distributive_add, lemma_mul_is_associative, lemma_mul_is_commutative, lemma_mul_nonnegative. vstd::arithmetic::power2: pow2, lemma2_to64, lemma_pow2_adds, lemma_pow2_pos, lemma_pow2_strictly_increases. vstd::bits: lemma_u64_shr_is_div, lemma_u64_shl_is_mul, lemma_u64_pow2_no_overflow, lemma_u64_low_bits_mask_is_mod, low_bits_mask (spec only). vstd std specs: checked_add/sub/mul/div/rem, wrapping_add/sub/mul and saturating_add/sub/mul on u32/u64/u128; checked_next_multiple_of on u64 (value specified); i64 checked_add/mul/div/rem/rem_euclid and wrapping_add/mul; checked_div_euclid (Some value unspecified); leading_zeros, trailing_zeros, min, max. Language: u128/i128, `by (nonlinear_arith)` with `requires`, `by (bit_vector)` on unsigned and signed types, `by (compute)`, Ghost<T> parameters, `?` on Option in exec fns.

**Modeling rules** (every problem in this topic states these):

- Machine words are Rust fixed-width types (u16/u32/u64/u128, i16/i32/i64). Every spec states the intended value over unbounded int/nat with `as int` casts, and the postcondition relates the exec result to that value. No floats anywhere. Fixed-point formats (Q15) are integers with a stated scale.
- Overflow is a verification obligation, not a behaviour. Every exec +, -, *, /, % and shift must be proved in range. Trapping inputs (division by zero, i64::MIN / -1) are either excluded by a frozen precondition or reported as None. Problems never depend on panics.
- Wrapping semantics are frozen as modular arithmetic with a literal modulus. Unsigned: x.wrapping_op(y) == (x op y) % 2^w. Signed: a frozen spec fn wrapN(v) gives the unique value in [-2^(w-1), 2^(w-1)) congruent to v mod 2^w, written either by cases or by `%` and one correction. Both forms match the vstd specs (probed for i64 add and mul).
- Division semantics are stated explicitly. Spec int `/` and `%` are Euclidean: the remainder is always in [0, |b|), which is floor division only for b > 0 (7 / -2 == -3 in spec). Exec `/` and `%` on signed types truncate. Exec signed division is used only with a positive divisor, either a literal or a variable proved > 0. With a variable negative divisor, Verus derives no usable fact about the result (probed), so such problems go through u64 magnitudes.
- Narrowing and reinterpreting casts (u128 -> u64 truncation, i64 -> u64 of a negative, u32 -> i32 of a value >= 2^31) have unknown values in Verus. Specs and intended solutions never rely on them. Reduce into range with % or / by a literal first, or reinterpret by explicit arithmetic.
- Bits are bridged to arithmetic only through `by (bit_vector)` facts on fixed-width operands, or through the vstd::bits lemmas for shifts by a variable amount. A shift result is never assumed equal to a division without one of these. bit_vector blocks cannot mention int or spec fns, so a bridge is a bit fact about sign or range predicates, followed by int reasoning outside.
- Fixed small instances first, frozen in the spec: 16-bit Q15 lanes; a 32-bit modulus with R = 2^32 for Montgomery and Hensel; k = 64 for Barrett (mu = floor(2^64/n)); 64-bit limbs, little-endian, B = 2^64; 32-bit dividends for multiply-shift division. Other widths are out of scope or optional extensions.
- A hardware counter of width w is modeled as (true time) mod 2^w, with the true time as a Ghost<int> parameter. Every comparison of counter values states its window bound (|ta - tb| < 2^(w-1)) in the frozen precondition.
- Algorithm pinning applies when an exec fn could be replaced by a direct `%`, `/`, a wider type or a std helper. Use one of these: (a) put the essential theorem in the spec as a frozen proof fn (Barrett bounds, Newton step lemmas); (b) make the forbidden operand a Ghost parameter (the divisor in multiply-shift); (c) return a witness that ties the result to the algorithm (Barrett's correction count c); (d) put the wider type or helper on the BANNED line. The GOAL says which.
- Named subsets of real standards are frozen in the GOAL: ARM SQRDMULH on one 16-bit lane; Linux time_after on a 32-bit jiffies counter; GMP mpn_add_n / mpn_addmul_1 (equal lengths, no aliasing); Granlund–Montgomery round-up multiply-shift with magic m < 2^32; Barrett 1986 with k = 64 and one correction step; Montgomery 1985 REDC with R = 2^32, n odd, n < 2^31, and N' = -n^{-1} mod R as a precondition; Hacker's Delight §2-13 sign-bit overflow tests.
- Spec literals wider than i64 that meet a variable in `/` or `%` need an explicit `int` suffix in frozen specs (`0x1_0000_0000_0000_0000int / n`). Without it, Verus reports 'type annotations needed' (probed).

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E081 | Magnitude of any i64 | easy | 2-3 min |  |
| E082 | Checked multiply-add | easy | 1-3 min |  |
| E083 | Widening multiply into high and low words | easy | 2-3 min |  |
| E084 | Wraparound-safe timer comparison | easy | 2-3 min |  |
| M014 | Sum 0..n by a loop | medium | 5-10 min | M01 |
| M015 | Powers-of-two table | medium | 10-15 min | M24 |
| M016 | Digit sum | medium | 10-15 min | M34 |
| M017 | Fibonacci, iterative | medium | 15-20 min | M08 |
| M018 | Checked sum of a Vec | medium | 15-20 min | M39 |
| M019 | Integer square root | medium | 10-15 min | M10 |
| M020 | Integer log2 | medium | 10-15 min | M35 |
| M021 | Ceiling and round-half-even division | medium | 15-20 min |  |
| M022 | Euclidean division for i64 | medium | 15-20 min |  |
| M023 | Q15 rounding doubling multiply-high (SQRDMULH) | medium | 15-20 min |  |
| M024 | 64×64→128 multiply from 32-bit halves | medium | 15-20 min |  |
| M025 | Multi-limb addition with carry (mpn_add_n) | medium | 15-20 min |  |
| M026 | Division by a constant via multiply and shift | medium | 15-20 min |  |
| M027 | GCD by Euclid | medium | 15-20 min | M11 |
| M028 | Fast modular exponentiation | medium | 15-20 min | M09 |
| H008 | Multiply-accumulate a limb vector by a word (mpn_addmul_1) | hard | 1-2 h |  |
| H009 | Newton integer square root for every u64 | hard | 1-1.5 h |  |
| H010 | Modular multiplication for any 64-bit modulus without wider types | hard | 30-60 min |  |
| H011 | Barrett reduction for a 64-bit word | hard | 40-70 min |  |
| H012 | Inverse mod 2^32 by Newton–Hensel lifting | hard | 1-1.5 h |  |
| H013 | Montgomery reduction and multiplication (R = 2^32) | hard | 1-2 h |  |

#### E081 · Magnitude of any i64

`magnitude_of_any_i64` · easy · 2-3 min

- **Spec:** fn magnitude(x: i64) -> (r: u64), with no precondition, ensures r == if x >= 0 { x as int } else { -(x as int) }. Unlike E01, x == i64::MIN is allowed, so the result 2^63 must be produced in u64.
- **Constructs:** i64::MIN asymmetry, signed-to-unsigned cast only when nonnegative, -(x + 1) trick
- **Notes:** Trap: `-x` overflows at MIN, and `x as u64` for negative x has an unknown value (probed). x.abs(), unsigned_abs() and wrapping_neg() are unsupported at the pin (compile error), so no ban is needed. The Euclidean-division medium reuses this helper.

#### E082 · Checked multiply-add

`checked_multiply_add` · easy · 1-3 min

- **Spec:** fn mul_add(a: u64, b: u64, c: u64) -> (r: Option<u64>) ensures r is Some <==> a * b + c <= u64::MAX, and r is Some ==> r->0 == a * b + c, with spec arithmetic over int. A None result means exactly that the mathematical result does not fit.
- **Constructs:** vstd specs of std checked_mul / checked_add, `?` on Option
- **Notes:** E20 builds checked subtraction by hand; this one introduces the std methods' specs and `?` (re-probed: verifies with no proof). The guide should explain that chaining is exact because c >= 0: an overflowing product implies an overflowing total.

#### E083 · Widening multiply into high and low words

`widening_multiply_hi_lo` · easy · 2-3 min

- **Spec:** fn mul_wide(a: u64, b: u64) -> (r: (u64, u64)) ensures r.0 * 0x1_0000_0000_0000_0000 + r.1 == a * b. The full 128-bit product is returned as a (high, low) pair of u64 words.
- **Constructs:** u128 widening casts, u128 overflow obligation, splitting by / and % with the literal 2^64
- **Notes:** Probed: the u128 multiply needs assert(a*b <= (2^64-1)^2) by (nonlinear_arith) before it, otherwise Verus reports overflow. `(p >> 64) as u64` and `p as u64` have unknown values, while / and % by the literal are exact. The medium 'from 32-bit halves' bans u128 and redoes this by hand.

#### E084 · Wraparound-safe timer comparison

`wraparound_timer_comparison` · easy · 2-3 min

- **Spec:** Linux time_after on a 32-bit jiffies counter. fn time_after(a: u32, b: u32, Ghost(ta): Ghost<int>, Ghost(tb): Ghost<int>) -> (r: bool) requires a == ta % 0x1_0000_0000, b == tb % 0x1_0000_0000 and -0x8000_0000 < ta - tb < 0x8000_0000, and ensures r <==> ta > tb. The ghost ints are the true (unwrapped) times, and the window precondition is frozen.
- **Constructs:** modeling a w-bit hardware counter as true time mod 2^w with Ghost parameters, wrapping_sub as a modular difference
- **Notes:** Re-probed: the one-line body b.wrapping_sub(a) >= 0x8000_0000 verifies with no proof, so this is a modeling warm-up and correctly easy. Linux writes (long)(b - a) < 0, but the u32 -> i32 reinterpretation cast is unknown in Verus, so the guide shows the comparison against 2^31. The naive `a > b` fails.

#### M014 · Sum 0..n by a loop

`sum_to_n` · medium · 5-10 min, was M01

- **Spec:** fn sum_to_n(n: u64) -> (r: u64) requires n <= 1_000_000 ensures r == n * (n + 1) / 2. The sum is computed by a loop, with no closed formula in the code.
- **Constructs:** while + invariant 2*s == i*(i+1), by (nonlinear_arith) step, overflow bound restated in the invariant
- **Notes:** Existing (R03). Moves unchanged.

#### M015 · Powers-of-two table

`pow2_table` · medium · 10-15 min, was M24

- **Spec:** With frozen spec fn pow2(n: nat) and the given lemma_pow2_mono (a <= b ==> pow2(a) <= pow2(b)): fn pow2_table(n: usize) -> (t: Vec<u64>) requires n <= 64 ensures t.len() == n and forall i < n, t[i] == pow2(i). The table is built by doubling, and no doubling may overflow.
- **Constructs:** lemma call from exec via proof { }, by (compute) for pow2(62), conditional invariant i < n ==> p == pow2(i)
- **Notes:** Existing. Trap: the doubling after the last push (2^63 * 2) overflows.

#### M016 · Digit sum

`digit_sum` · medium · 10-15 min, was M34

- **Spec:** With frozen spec fn digit_sum(n: nat) defined as n % 10 + digit_sum(n / 10): fn digit_sum_loop(n: u64) -> (r: u64) ensures r == digit_sum(n). The accumulator's no-overflow argument is the learner's own lemma.
- **Constructs:** recursion on n / 10, done + todo == total invariant, own bounding lemma digit_sum(n) <= n
- **Notes:** Existing. The overflow bound comes from a lemma, not a precondition.

#### M017 · Fibonacci, iterative

`fibonacci` · medium · 15-20 min, was M08

- **Spec:** With frozen spec fn fib(n: nat): fn fib_iter(n: u64) -> (r: u64) requires fib(n) <= u64::MAX ensures r == fib(n). Only the final value is promised to fit, so every intermediate value must be shown to fit.
- **Constructs:** monotonicity lemma by induction, lemma call before each addition, stopping one step early
- **Notes:** Existing (R10). Trap: a loop that computes one step ahead overflows on the last iteration.

#### M018 · Checked sum of a Vec

`checked_sum` · medium · 15-20 min, was M39

- **Spec:** With frozen spec fn sum(s: Seq<u64>) -> int (defined by drop_last): fn checked_sum(v: &Vec<u64>) -> (r: Option<u64>) ensures Some(t) ==> t == sum(v@) and None ==> sum(v@) > u64::MAX. A None result must mean the whole sum overflows, not merely some prefix.
- **Constructs:** Option result, prefix-sum invariant with subrange and =~=, prefix <= whole monotonicity lemma
- **Notes:** Existing. The 'honest None' lesson.

#### M019 · Integer square root

`integer_sqrt` · medium · 10-15 min, was M10

- **Spec:** fn isqrt(n: u32) -> (r: u32) ensures r * r <= n and n < (r + 1) * (r + 1), over unbounded int. The code must not overflow, so squares are computed in u64.
- **Constructs:** widening to u64, by (nonlinear_arith) with requires, contradiction-style bound r < 2^16, decreases 0x1_0000 - r
- **Notes:** Existing (R12). A linear search. The hard Newton isqrt for every u64 builds on it.

#### M020 · Integer log2

`integer_log2` · medium · 10-15 min, was M35

- **Spec:** With frozen spec fn pow2(n: nat): fn ilog2(n: u64) -> (r: u64) requires n >= 1 ensures pow2(r) <= n < pow2(r + 1). The result is computed by a halving loop.
- **Constructs:** sandwich invariant pow2(r)*m <= n < pow2(r)*(m+1), nonlinear steps with explicit requires, let ghost
- **Notes:** Existing. leading_zeros is supported at the pin, but its spec is not stated in pow2 terms. If the pilot finds that it closes the problem, add it to BANNED.

#### M021 · Ceiling and round-half-even division

`rounding_division_modes` · medium · 15-20 min

- **Spec:** Two functions on u64 with b > 0, each specified by a characterization that pins the result uniquely without using `/`. fn div_ceil(a: u64, b: u64) -> (r: u64) ensures r * b >= a and r * b < a + b. fn div_round_half_even(a: u64, b: u64) -> (r: u64) ensures 2 * abs(a - r*b) <= b and (2 * abs(a - r*b) == b ==> r % 2 == 0), with a frozen spec fn abs(x: int) -> int. The second is IEEE 754 roundTiesToEven applied to an integer quotient.
- **Constructs:** characterization specs, variable-divisor div lemmas (lemma_fundamental_div_mod, lemma_mod_pos_bound), overflow-safe rounding (a/b plus 1 when a%b != 0), comparing rem with b - rem instead of 2*rem
- **Notes:** BANNED: checked_next_multiple_of. It is supported at the pin and its spec gives a rounded up to a multiple of b (probed), so it would nearly hand over div_ceil. u64::div_ceil and next_multiple_of are unsupported (compile error). Traps for the guide: `(a + b - 1) / b` overflows; `2 * rem` overflows when b > 2^63, so test `rem > b - rem`; on a tie, an odd q rounds up. The naive ceil body fails (postcondition and the +1 overflow). Distinct from E37 (literal divisor 2) and E04.

#### M022 · Euclidean division for i64

`euclidean_division_i64` · medium · 15-20 min

- **Spec:** fn div_rem_euclid(a: i64, b: i64) -> (r: Option<(i64, i64)>) ensures r is None <==> (b == 0 || (a == i64::MIN && b == -1)), and match r { Some((q, m)) => q == a / b && m == a % b, None => true }. Here spec int `/` and `%` are Euclidean (0 <= m < |b|, a == q*b + m), and the frozen card states this. The learner must exclude exactly the two cases whose result is undefined or does not fit (q = 2^63 for MIN / -1).
- **Constructs:** u64 magnitudes (reusing the easy magnitude trick), unsigned / and % on magnitudes, sign case split with -(uq + 1) corrections, Euclidean uniqueness lemma for a negative divisor by nonlinear_arith, building an i64 from a u64 up to 2^63 without a reinterpreting cast
- **Notes:** BANNED: checked_div_euclid, checked_rem_euclid (re-probed: checked_rem_euclid's spec gives m == a % b and the exact None condition). div_euclid and rem_euclid are unsupported. Feasibility caveat (probed): exec `a / b` and `a % b` with a variable negative b get no usable fact from Verus, even with MIN excluded and lemma hints, and lemma_fundamental_div_mod_converse requires d > 0. So the intended route is |a| / |b| and |a| % |b| in u64, then fix signs: a >= 0 gives (sign(b)*uq, ur); a < 0 with ur == 0 gives (-sign(b)*uq, 0); a < 0 with ur != 0 gives (-sign(b)*(uq+1), |b| - ur). The spec side for b < 0 needs one nonlinear_arith uniqueness step (probed OK). The guide should show the failing signed-division probe as an experiment. q = -2^63 (a = MIN, b = 1) needs -((uq - 1) as i64) - 1.

#### M023 · Q15 rounding doubling multiply-high (SQRDMULH)

`q15_rounding_doubling_multiply` · medium · 15-20 min

- **Spec:** ARM SQRDMULH on one 16-bit lane. Frozen spec fn sat16(x: int) -> int clamps to [-32768, 32767]. fn sqrdmulh16(a: i16, b: i16) -> (r: i16) ensures r == sat16((2 * a * b + 0x8000) / 0x1_0000), where spec `/` by the positive literal is floor. All arithmetic must stay in i16/i32, and the code may not widen to i64.
- **Constructs:** Q15 fixed point, saturation as a single special case, signed arithmetic shift bridged by a by (bit_vector) bracket, tight nonlinear product bound
- **Notes:** BANNED: i64, i128. Re-probed: the i32 path verifies in about 12 lines. a == b == -32768 is the only saturating case and must be handled first. Then |a*b| <= 0x3FFF_8000 by nonlinear_arith (the loose bound 2^30 leaves 2*p + 0x8000 'possible overflow'). r = t >> 16i32 is bracketed by r*65536 <= t < r*65536 + 65536 by (bit_vector), which needs the requires t >= -0x7FFF_0000. One more step is 2*a*b == 2*(ai*bi). Trap: exec `/` on a negative value truncates (wrong rounding), and `>>` outside bit_vector is opaque.

#### M024 · 64×64→128 multiply from 32-bit halves

`multiply_64x64_from_32bit_halves` · medium · 15-20 min

- **Spec:** fn mul_wide_halves(a: u64, b: u64) -> (r: (u64, u64)) ensures r.0 * 0x1_0000_0000_0000_0000 + r.1 == a * b. It uses u64 operations only: the four 32x32 partial products and column carries (Hacker's Delight mulhu, Knuth Algorithm M on 2-digit numbers).
- **Constructs:** splitting a word by % and / 2^32, partial-product bound lemma (x*y <= 0xFFFF_FFFE_0000_0001), column carry propagation, one nonlinear_arith expansion of a*b
- **Notes:** BANNED: u128, i128. ENFORCEMENT GAP (probed): `let mut p = 0u128; p = a as _;` contains no token the ban regex matches, so this ban holds only after the checker tweak in the open questions. The draft reports a ~20-line solution at rlimit 10. SKELETON gives the column layout (mid = p00/2^32 + p01%2^32 + p10%2^32 < 3*2^32).

#### M025 · Multi-limb addition with carry (mpn_add_n)

`multi_limb_addition_with_carry` · medium · 15-20 min

- **Spec:** Frozen spec fn base_pow(k: nat) -> int, defined recursively as (2^64)^k. Frozen spec fn value(s: Seq<u64>) -> int, little-endian, defined by drop_last: value(s) = value(s.drop_last()) + s.last() * base_pow(len - 1). fn add_n(a: &Vec<u64>, b: &Vec<u64>) -> (r: (Vec<u64>, u64)) requires a.len() == b.len() ensures r.0.len() == a.len(), r.1 <= 1 and value(r.0@) + r.1 * base_pow(a.len()) == value(a@) + value(b@). This is the GMP mpn_add_n subset: equal lengths, fresh output, no aliasing.
- **Constructs:** carry chain with wrapping_add and carry detection (s < x), value-of-prefix invariant with subrange and =~=, unfolding base_pow(i + 1) == 2^64 * base_pow(i) with nonlinear_arith
- **Notes:** u128 is allowed but not needed. SKELETON gives the invariant value(r@) + c * base_pow(i) == value(a@.subrange(0,i)) + value(b@.subrange(0,i)). Trap: the two carries in one limb cannot both be 1, which the proof needs for c <= 1. value is defined by drop_last so that the prefix step is definitional (the M15 pattern). It is the prerequisite for the hard mpn_addmul_1.

#### M026 · Division by a constant via multiply and shift

`division_by_constant_multiply_shift` · medium · 15-20 min

- **Spec:** Granlund–Montgomery round-up method for 32-bit dividends. Frozen spec fn magic_ok(d: int, m: int, s: nat) := d > 0 && 0 < m < 2^32 && s < 32 && 0 <= m*d - pow2(32 + s) <= pow2(s), using vstd pow2. The learner proves frozen proof fn lemma_magic(x: int, d: int, m: int, s: nat) requires magic_ok(d, m, s), 0 <= x < 2^32 ensures x / d == (x * m) / pow2(32 + s). They write fn div_magic(x: u32, m: u64, s: u64, Ghost(d): Ghost<int>) -> (q: u32) requires magic_ok(d, m, s) ensures q == x / d; the divisor is ghost, so the code must multiply and shift. They also prove proof fn magic_10() ensures magic_ok(10, 0xCCCC_CCCD, 3) and proof fn magic_3() ensures magic_ok(3, 0xAAAA_AAAB, 1).
- **Constructs:** vstd::arithmetic::power2 (lemma_pow2_adds, lemma2_to64), vstd::bits::lemma_u64_shr_is_div for a variable shift, Ghost divisor, nonlinear_arith with exactly the right hypotheses, by (compute) for the instances
- **Notes:** Checked by hand: the two instances satisfy the condition (10*0xCCCCCCCD - 2^35 = 2 <= 8; 3*0xAAAAAAAB - 2^33 = 1 <= 2), and the condition e <= 2^s is sufficient for every x < 2^32. The draft probed lemma_magic in one nonlinear_arith call once pow2(32+s) = 2^32 * pow2(s) is in hand, and the full path in about 25 lines, so this is medium. Exec: x as u64 * m < 2^64, and the shift 32 + s < 64. The d = 7 33-bit-magic fixup is an optional HINTS extension (excluded by m < 2^32).

#### M027 · GCD by Euclid

`gcd` · medium · 15-20 min, was M11

- **Spec:** With frozen spec fn gcd(a: nat, b: nat) (Euclid recursion): fn gcd_iter(a: u64, b: u64) -> (r: u64) requires a > 0 ensures r == gcd(a, b), r > 0, a % r == 0 and b % r == 0.
- **Constructs:** loop invariant gcd(x, y) == gcd(a, b), divisibility lemma by induction following the spec recursion, vstd div_mod lemmas
- **Notes:** Existing (R13). Moves unchanged. It is number theory more than machine arithmetic (see open questions).

#### M028 · Fast modular exponentiation

`fast_pow_mod` · medium · 15-20 min, was M09

- **Spec:** With frozen spec fn pow(x: int, k: nat): fn pow_mod(b: u64, e: u64, m: u64) -> (r: u64) requires 1 < m <= 0xFFFF_FFFF ensures r == pow(b, e) % m. It runs in O(log e) multiplications by repeated squaring; the modulus bound keeps residue products inside u64.
- **Constructs:** squaring loop, congruence invariant (r * base^k) % m == b^e % m, mul_mod_noop lemmas, own pow lemmas
- **Notes:** Existing (R11). The hard full-range mulmod removes the m <= 2^32 - 1 restriction.

#### H008 · Multiply-accumulate a limb vector by a word (mpn_addmul_1)

`limb_vector_multiply_accumulate` · hard · 1-2 h

- **Spec:** With the frozen base_pow and value specs of the multi-limb addition problem (repeated in this spec): fn addmul_1(r: &mut Vec<u64>, a: &Vec<u64>, w: u64) -> (c: u64) requires old(r).len() == a.len() ensures final(r).len() == a.len() and value(final(r)@) + c * base_pow(a.len()) == value(old(r)@) + value(a@) * w. This is the GMP mpn_addmul_1 subset: in place on r, a not aliased (guaranteed by &mut/&), little-endian 64-bit limbs. u128 is allowed for the per-limb product.
- **Constructs:** u128 multiply-accumulate with the never-overflows bound, in-place &mut Vec update with old/final, prefix-value invariant over two sequences, nonlinear invariant step
- **Milestones:**
  1. proof fn lemma_mac_fits(x: int, y: int, z: int, c: int) requires all in [0, 2^64) ensures x*y + z + c <= 2^128 - 1 and (x*y + z + c) / 2^64 <= 2^64 - 1
  2. proof fn lemma_value_prefix_step(s: Seq<u64>, i: int) requires 0 <= i < s.len() ensures value(s.subrange(0, i+1)) == value(s.subrange(0, i)) + s[i] * base_pow(i)
  3. proof fn lemma_value_ignores_tail(s: Seq<u64>, t: Seq<u64>, i: int) requires 0 <= i <= s.len(), i <= t.len(), forall j < i, s[j] == t[j] ensures value(s.subrange(0, i)) == value(t.subrange(0, i))
  4. proof fn lemma_mac_step(V: int, A: int, R: int, ai: int, ri: int, w: int, c: int, hi: int, lo: int, P: int) requires V + c*P == R + A*w, ai*w + ri + c == hi*2^64 + lo ensures (V + lo*P) + hi*(2^64*P) == (R + ri*P) + (A + ai*P)*w
- **Notes:** Solution path (30 min-2 h): loop i in 0..n with invariant value(r@[0..i]) + c*base_pow(i) == value(old(r)@[0..i]) + value(a@[0..i])*w and r@[i..] == old(r)@[i..]. Each step computes t: u128 = a[i]*w + r[i] + c (milestone 1), sets r[i] = (t % 2^64) as u64 and c = (t / 2^64) as u64, and closes the algebra with milestone 4 (one nonlinear_arith). Distinct from the medium add_n: the carry is a full word and the step is nonlinear.

#### H009 · Newton integer square root for every u64

`newton_isqrt_u64` · hard · 1-1.5 h

- **Spec:** Frozen spec fn newton_step(n: int, r: int) -> int { (r + n / r) / 2 }. The learner proves two frozen lemmas. lemma_newton_upper(n: int, r: int) requires n >= 0, r > 0 ensures (newton_step(n, r) + 1) * (newton_step(n, r) + 1) > n. lemma_newton_descends(n: int, r: int) requires n >= 0, r > 0, r * r > n ensures newton_step(n, r) < r. The learner also implements fn isqrt_newton(n: u64) -> (r: u64) ensures r * r <= n < (r + 1) * (r + 1), by Newton iteration from above, with no overflow for any n including u64::MAX.
- **Constructs:** integer AM-GM by nonlinear_arith, floor-division brackets with a variable divisor, decreasing loop measure, overflow bound for r + n/r
- **Milestones:**
  1. proof fn lemma_div_bracket(n: int, r: int) requires n >= 0, r > 0 ensures r * (n / r) <= n < r * (n / r + 1)
  2. proof fn lemma_amgm(r: int, q: int) requires r >= 0, q >= 0 ensures (r + q + 1) * (r + q + 1) >= 4 * r * (q + 1)
  3. proof fn lemma_quot_bound(n: int, r: int) requires n >= 0, r > 0, (r + 1) * (r + 1) > n ensures n / r <= r + 2 (so r + n/r cannot overflow while r <= 2^32)
  4. proof fn lemma_stop(n: int, r: int) requires n >= 0, r > 0, newton_step(n, r) >= r ensures r * r <= n
- **Notes:** Solution path: start at r = 2^32, since (2^32 + 1)^2 > u64::MAX >= n. Keep the invariant 0 < r <= 2^32 and (r+1)^2 > n. Each step computes s = (r + n/r)/2; if s >= r, break (lemma_stop), else set r = s (lemma_newton_upper keeps the invariant; lemma_newton_descends gives decreases r). The draft probed lemma_newton_upper in 4 nonlinear_arith asserts. Trap: starting at r = n overflows r + n/r at u64::MAX. A binary-search exec would pass, but the frozen lemmas carry the Newton content. Distinct from M10 (u32, linear search).

#### H010 · Modular multiplication for any 64-bit modulus without wider types

`full_range_mulmod_double_and_add` · hard · 30-60 min

- **Spec:** fn add_mod(x: u64, y: u64, m: u64) -> (r: u64) requires x < m, y < m ensures r == (x + y) % m. fn mul_mod(a: u64, b: u64, m: u64) -> (r: u64) requires m > 0 ensures r == (a * b) % m. Every m up to u64::MAX is allowed, and the code may use only u64 arithmetic: double-and-add over the bits of b, as in Miller–Rabin for 64-bit moduli without u128.
- **Constructs:** overflow-safe modular addition (x >= m - y), bit loop with halving counter, additive congruence invariant, add_mod_noop / mul_mod_noop lemmas, nonlinear split x*k == 2x*(k/2) + x*(k%2)
- **Milestones:**
  1. fn add_mod as above (itself spec'd; per the draft's probe it needs lemma_fundamental_div_mod_converse in the wrap branch and lemma_small_mod in the other)
  2. proof fn lemma_halve(x: int, k: int) requires k >= 0 ensures x * k == (2 * x) * (k / 2) + x * (k % 2)
  3. proof fn lemma_absorb(r: int, x: int, k: int, m: int) requires m > 0, k >= 0 ensures (r % m + (x % m) * k) % m == (r + x * k) % m
- **Notes:** BANNED: u128, i128 (enforcement needs the checker tweak; see open questions). Solution path: set x = a % m and r = 0, then loop on k = b with invariant r < m, x < m and (r + x*k) % m == (a*b) % m. If k is odd, set r = add_mod(r, x); then x = add_mod(x, x) and k = k / 2. Each step closes with milestones 2 and 3. Trap: x + y and 2x overflow when m > 2^63, which is why add_mod exists. Retimed from 45-75 to 30-60 min: the loop has the shape of M09, so the low end of hard is the honest tier. Distinct from M09, which needs m <= 2^32 - 1.

#### H011 · Barrett reduction for a 64-bit word

`barrett_reduction` · hard · 40-70 min

- **Spec:** Barrett 1986 with k = 64. Frozen spec fn barrett_q(x: int, mu: int) -> int { (x * mu) / 0x1_0000_0000_0000_0000int }. fn barrett_mu(n: u64) -> (mu: u64) requires n > 1 ensures mu == 0x1_0000_0000_0000_0000int / n. Frozen proof fn lemma_barrett_bounds(x: int, n: int, mu: int) requires 0 <= x < 2^64, n > 1, mu == 2^64 / n ensures barrett_q(x, mu) * n <= x and x - barrett_q(x, mu) * n < 2 * n. fn barrett_reduce(x: u64, n: u64, mu: u64) -> (rc: (u64, u64)) requires n > 1, mu == 2^64 / n ensures rc.0 == x % n, rc.1 <= 1, x == (barrett_q(x, mu) + rc.1) * n + rc.0. The returned correction count rc.1 ties the result to Barrett's quotient estimate. fn mulmod_barrett(a: u64, b: u64, n: u64, mu: u64) -> (r: u64) requires 1 < n < 2^32, a < n, b < n, mu == 2^64 / n ensures r == (a * b) % n. u128 is allowed for x * mu and for computing mu.
- **Constructs:** floor-division brackets for a variable divisor and for 2^64, nonlinear_arith chains with exact hypotheses, u128 intermediate and exact narrowing, remainder uniqueness via lemma_fundamental_div_mod_converse
- **Milestones:**
  1. proof fn lemma_mu_bracket(n: int, mu: int) requires n > 1, mu == 2^64 / n ensures mu * n <= 2^64 < (mu + 1) * n and mu <= 2^63
  2. proof fn lemma_q_bracket(x: int, mu: int, q: int) requires x >= 0, mu >= 0, q == (x * mu) / 2^64 ensures q * 2^64 <= x * mu < (q + 1) * 2^64
  3. proof fn lemma_unique_rem(x: int, n: int, q: int, r: int) requires n > 0, x == q * n + r, 0 <= r < n ensures r == x % n
- **Notes:** Reshaped: barrett_reduce now returns the correction count, so an exec `x % n` alone cannot satisfy the spec; the code must compute q from mu (resolves the draft's open question). Probed: lemma_barrett_bounds takes about 12 lines (the div-mod identity for 2^64 and x*mu, then three nonlinear_arith asserts; R < (mu+1)*n must be derived first). The spec literal needs the `int` suffix (otherwise 'type annotations needed'). Solution path: mu = (2^64 as u128 / n as u128) as u64 (cast exact by milestone 1); q = ((x as u128 * mu as u128) / 2^64) as u64; r = x - q*n (fits by the lemma); if r >= n then r -= n and c = 1; finish with milestone 3.

#### H012 · Inverse mod 2^32 by Newton–Hensel lifting

`inverse_mod_2_32_newton_hensel` · hard · 1-1.5 h

- **Spec:** fn inv_mod_2_32(n: u32) -> (x: u32) requires n % 2 == 1 ensures (n * x) % 0x1_0000_0000 == 1. fn mont_neg_inv(n: u32) -> (ninv: u32) requires n % 2 == 1 ensures (n * ninv) % 0x1_0000_0000 == 0xFFFF_FFFF, which is Montgomery's N' = -n^{-1} mod 2^32. The intended code is x0 = n followed by 4 iterations of x = x.wrapping_mul(2u32.wrapping_sub(n.wrapping_mul(x))). The number of correct low bits doubles each step: 3 -> 6 -> 12 -> 24 -> 48 (capped at 32).
- **Constructs:** wrapping_mul / wrapping_sub specs as exact mod-2^32 values, Hensel lifting lemma in int, lemma_mod_mod to drop from mod 2^48 to mod 2^32, a bit_vector base case
- **Milestones:**
  1. proof fn lemma_odd_square(n: u32) requires n % 2 == 1 ensures (n * n) % 8 == 1 (draft probe: by (bit_vector) proves (n*n) & 7 == 1)
  2. proof fn lemma_hensel(nx: int, pk: int) requires pk > 1, nx % pk == 1 ensures (nx * (2 - nx)) % (pk * pk) == 1
  3. proof fn lemma_iter(n: int, x: int, x2: int, pk: int, t: int) requires pk > 1, t > 1, (pk * pk) % t == 0, 0x1_0000_0000 % t == 0, (n * x) % pk == 1, x2 == (x * ((2 - (n * x) % 0x1_0000_0000) % 0x1_0000_0000)) % 0x1_0000_0000 ensures (n * x2) % t == 1 (used with (pk, t) = (8, 64), (64, 4096), (4096, 2^24), (2^24, 2^32))
- **Notes:** Solution path: milestone 1 gives correctness mod 8 for x0 = n. Each unrolled iteration matches the wrapping specs to the x2 form of milestone 3, which is proved from milestone 2 plus lemma_mul_mod_noop and lemma_mod_mod. mont_neg_inv = 0u32.wrapping_sub(inv) plus one mod lemma (wrapping_neg is unsupported, probed). The draft's milestone 4 was replaced by a concrete lemma_iter, because the last step (2^48 -> 2^32) needs a target t that divides 2^32 rather than pk*pk. Per the draft, bit_vector cannot prove the whole claim or a single step at rlimit 10, so the int route is required. It feeds the REDC precondition.

#### H013 · Montgomery reduction and multiplication (R = 2^32)

`montgomery_redc` · hard · 1-2 h

- **Spec:** Montgomery 1985 REDC with R = 2^32. fn redc(t: u64, n: u32, ninv: u32) -> (r: u32) requires n % 2 == 1, 1 < n < 0x8000_0000, (n * ninv) % 2^32 == 2^32 - 1, t < n * 2^32 ensures r < n and (r * 2^32) % n == t % n. fn mont_mul(a: u32, b: u32, n: u32, ninv: u32) -> (r: u32) has the same requires on n and ninv plus a < n and b < n, and ensures r < n and (r * 2^32) % n == (a * b) % n. All arithmetic is in u32/u64. Because 2^32 is invertible mod odd n, the ensures pin r uniquely.
- **Constructs:** chained mod lemmas for (t + m*n) % R == 0, exact division by R via literal / and %, bound t' < 2n from t < nR and m < R, congruence transfer mod n, overflow budget from n < 2^31
- **Milestones:**
  1. proof fn lemma_redc_divisible(t: int, n: int, ninv: int, m: int) requires n > 0, ninv >= 0, t >= 0, (n * ninv) % 2^32 == 2^32 - 1, m == ((t % 2^32) * ninv) % 2^32 ensures (t + m * n) % 2^32 == 0
  2. proof fn lemma_redc_bound(t: int, n: int, m: int) requires 0 <= t < n * 2^32, 0 <= m < 2^32, 0 < n < 2^31 ensures (t + m * n) / 2^32 < 2 * n and t + m * n < 2^64
  3. proof fn lemma_redc_congruent(t: int, n: int, m: int, u: int) requires n > 0, u * 2^32 == t + m * n ensures (u * 2^32) % n == t % n
  4. proof fn lemma_sub_keeps(u: int, n: int, k: int) requires n > 0 ensures ((u - n) * k) % n == (u * k) % n
- **Notes:** BANNED: u128, i128. The overflow budget from n < 2^31 is the lesson; enforcement needs the checker tweak. Solution path: m = ((t % 2^32) as u32).wrapping_mul(ninv), reducing first because `t as u32` truncation is unknown; u = (t + m as u64 * n as u64) / 2^32; subtract n once if u >= n; milestones 1-4 close it. mont_mul = redc(a as u64 * b as u64) with a*b < n^2 < n*2^32 by nonlinear_arith. Per the draft, milestone 1 as a single nonlinear_arith call exceeds the rlimit, and an ~12-line hint chain verifies. Cheating needs R^{-1} mod n, which is harder than REDC.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| std checked_mul / checked_add specs and `?` on Option (u64) | yes | re-probed: fn ma(a,b,c: u64) -> (r: Option<u64>) ensures r is Some <==> a*b+c <= u64::MAX, r is Some ==> r->0 == a*b+c { let p = a.checked_mul(b)?; p.checked_add(c) } verified with no proof |
| i64 checked_rem_euclid fully specified | yes | re-probed: ensures r is Some ==> r->0 == a % b, r is None <==> b == 0 \|\| (a == i64::MIN && b == -1) { a.checked_rem_euclid(b) } verified. It must be BANNED in the Euclidean-division problem |
| i64 checked_div_euclid Some value | **no** | re-probed: ensures r is Some ==> r->0 == a / b { a.checked_div_euclid(b) }: postcondition not satisfied. It compiles, so it is still banned for safety |
| u64 checked_next_multiple_of (draft missed this) | yes | supported and value-specified: ensures r is Some ==> r->0 == if a % b == 0 { a } else { a + (b - a % b) } { a.checked_next_multiple_of(b) } verified. It nearly gives div_ceil, so it is BANNED in the rounding problem. next_multiple_of (unchecked) is unsupported |
| unsupported std integer methods at the pin | **no** | re-probed compile error 'is not supported ... assume_specification' for i64 unsigned_abs, saturating_add, saturating_sub; u64 div_ceil, abs_diff, wrapping_neg, overflowing_add, isqrt, carrying_add, next_multiple_of. widening_mul: E0658 unstable feature. leading_zeros, trailing_zeros: verified (supported) |
| wrapping_add on i64 with the 3-case spec; wrapping_mul on i64 with a mod-based wrap64 | yes | re-probed: a.wrapping_add(b) ensures (in range ==> r == a+b), (a+b > MAX ==> r == a+b-2^64), (a+b < MIN ==> r == a+b+2^64) verified. spec fn wrap64(v) { let m = v % 2^64; if m > i64::MAX { m - 2^64 } else { m } } with a.wrapping_mul(b) ensures r == wrap64(a*b) verified |
| Ghost<int> parameters; time_after tier | yes | re-probed: fn time_after(a: u32, b: u32, Ghost(ta): Ghost<int>, Ghost(tb): Ghost<int>) requires a == ta % 2^32, b == tb % 2^32, -2^31 < ta - tb < 2^31 ensures r <==> ta > tb { b.wrapping_sub(a) >= 0x8000_0000 } verified with no proof, so it is an easy warm-up |
| i64 magnitude with no precondition | yes | re-probed: { if x >= 0 { x as u64 } else { (-(x + 1)) as u64 + 1 } } ensures r == if x >= 0 { x } else { -x } verified |
| exec signed division with a variable NEGATIVE divisor | **no** | fn g1(p,a: i64) requires p >= 0, a < -1, a > i64::MIN ensures q == -(p / -a) { p / a } fails, as do q == p / a (spec), the p < 0 case, and p % a. Adding lemma_fundamental_div_mod(p, -a) does not help, and even assert(q <= 0) fails. In contrast, a > 0 (p < 0 or p >= 0), literal divisors (p / -3, 7 / -2 concrete) and concrete values all verify. Consequence: the Euclidean-division problem goes through u64 magnitudes |
| lemma_fundamental_div_mod_converse with a negative divisor | **no** | lemma_fundamental_div_mod_converse(x, d, q, r) with d < 0: 'precondition not satisfied'. The converse needs d > 0 |
| Euclidean uniqueness for a negative divisor (spec side) | yes | proof: lemma_fundamental_div_mod(a, b); assert(0 <= a % b < -b) automatic; assert(q == a / b) by (nonlinear_arith) requires a == q*b + m, a == b*q2 + m2, 0 <= m < -b, 0 <= m2 < -b, b < 0 verified. m == a % b then needs one commutativity step |
| BANNED u128 matching and its loophole | **no** | tools/check.py banned_hits uses (?<![\w'])u128(?![\w']). This probe verifies and contains no matching token: let mut p = 0u128; p = a as _; let mut q = 0u128; q = b as _; let p = p * q; (re.findall returned []). So `BANNED: u128` alone does not enforce the ban. A checker tweak is required (also match a literal suffix [0-9_]u128 and ban `as _`) |
| u128 widening multiply and split by / and % 2^64 | yes | verified with assert(a*b <= 0xFFFF_FFFF_FFFF_FFFE_0000_0000_0000_0001) by (nonlinear_arith) requires a <= u64::MAX, b <= u64::MAX before the multiply. hi = (p / 2^64) as u64, lo = (p % 2^64) as u64 |
| by (bit_vector) on signed i64 sign tests; tier of the overflow-test lemma | yes | lemma_add_test (requires s == wrap64(a+b) ensures ((a^s)&(b^s)) < 0 <==> !(MIN <= a+b <= MAX)) verified with ONE line: assert(((a^s)&(b^s)) < 0 <==> ((a<0)==(b<0) && (s<0)!=(a<0))) by (bit_vector). The same holds for lemma_sub_test. The empty body fails. Since the problem is short once the bridge is seen, a saturating client was added to keep it medium |
| Q15 SQRDMULH in i32 only (not i64) | yes | verified: special-case a == b == -32768 -> 32767. Then assert(-0x3FFF_8000 <= ai*bi <= 0x3FFF_8000) by (nonlinear_arith) requires ranges and !(both MIN); t = 2*p + 0x8000; r = t >> 16i32; assert(r*65536 <= t && t < r*65536 + 65536) by (bit_vector) requires r == t >> 16i32, -0x7FFF_0000i32 <= t; assert(2*a*b == 2*(ai*bi)) by (nonlinear_arith); r as i16. The bound 0x4000_0000 is too loose and gives overflow (probed) |
| Barrett bounds lemma effort | yes | lemma_barrett_bounds needs lemma_fundamental_div_mod(2^64, n), lemma_mod_bound, lemma_fundamental_div_mod(x*mu, 2^64), nonnegativity asserts and three nonlinear_arith asserts (q*n <= x; R < (mu+1)*n derived from the div-mod identity; x - q*n < 2n), about 12 lines. With R < (mu+1)*n not derived first: 'requires not satisfied'. The spec literal needed the `int` suffix |
| vstd::arithmetic::{div_mod,mul,power2} and vstd::bits names | yes | re-probed: lemma_mod_mod(x, 3, 5); lemma2_to64(); assert(pow2(64) == 0x1_0000_0000_0000_0000); lemma_pow2_adds(3, 4); lemma_u64_shr_is_div(y, k) with k < 64; lemma_u64_low_bits_mask_is_mod(y, 32); lemma_mul_inequality(1, 2, 3); broadcast use group_div_basics all compiled and verified, with use vstd::arithmetic::div_mod::*; use vstd::arithmetic::mul::*; use vstd::arithmetic::power2::*; use vstd::bits::* |
| tier probes reported by the draft (not re-run) | yes | The draft reports: Granlund–Montgomery general lemma in one nonlinear_arith call; Montgomery divisibility needs about 12 lines of lemma hints, since a single nonlinear_arith call exceeds the rlimit; Hensel int lemma verified while bit_vector on a Hensel step exceeds the rlimit; Newton upper lemma in 4 nonlinear asserts; 64x64 from halves in about 20 lines; absorbed solutions pass at rlimit 5. These were accepted after spot-checking the related claims above |

**Open questions for the topic pilot:**

- CHECKER (blocking for 4 entries): `BANNED: u128` is not enforced. This verifies with no matching token: `let mut p = 0u128; p = a as _;`. The left word boundary skips suffixed literals, and `as _` infers the type. The 64x64 halves, full-range mulmod and Montgomery problems depend on this ban, and i64/i128 bans in SQRDMULH and the overflow tests have the same hole. Proposed coordinator fix: for a banned primitive type name, also match a digit/underscore-prefixed suffix ([0-9_]u128) and ban `as _` in those problems. Until then, the bans are honor-system only.
- H07 (sieve) and M11 (GCD) are number theory rather than machine arithmetic. They were absorbed as instructed, but H07 fits 03 and M11 fits a number-theory topic better. Keep them here?
- E37's card says spec `/` 'rounds toward -infinity'. That holds for its divisor 2 but not in general: Verus int division is Euclidean (7 / -2 == -3). Fix the wording in E37 and verus/ANNOTATION_EFFECTS.md when E37 is converted. The Euclidean-division medium relies on the correct statement.
- Exec signed `/` and `%` with a variable negative divisor get no usable fact in Verus at this pin (probed). The Euclidean-division medium is therefore routed through u64 magnitudes. If the pilot finds a hint that makes signed exec division usable, the card could offer both routes.
- The medium count is 16 (9 absorbed plus 7 new) against a target of about 12. M01, M24, M34 and M08 overlap in lesson (bound an accumulator by an invariant or a lemma). If the topic should be tighter, one or two could move to 01 or 03; none of the 7 new mediums duplicates another.
- The easy count is 4 against a target of 3. The timer warm-up verifies with a one-line body and no proof; it is kept for Ghost-modeled counters. The pilot may merge it into the tour.
- Montgomery bounds: n < 2^31 keeps t + m*n inside u64 without u128. The alternative is full 32-bit odd n with u128 allowed. The catalog assumes n < 2^31 with u128 banned.
- Newton–Hensel: the spec is result-only, so extended Euclid would also pass (harder, acceptable). Confirm at the pilot that 4 unrolled iterations with lemma_iter stay within rlimit 5.
- Newton isqrt: the exec part could be a binary search; the frozen step lemmas carry the Newton content. Should the spec also return the iteration count (for example <= 33 from r = 2^32) to pin the algorithm?
- M35 (integer log2): leading_zeros is supported at the pin. Check at the pilot whether its vstd spec closes ilog2 directly. If it does, add `BANNED: leading_zeros` (this is a frozen-spec change to an existing problem).

<details><summary>Reviewer's changes to the draft</summary>

- rounding_division_modes: added BANNED checked_next_multiple_of. The draft said no ban was needed, but it is supported and its spec gives a rounded up to a multiple of b (probed), which nearly hands over div_ceil. Added the probe to features_checked.
- euclidean_division_i64: reshaped the solution route. Exec signed `/` and `%` with a variable negative divisor are not usable (probed: they fail even with MIN excluded and lemma hints), and lemma_fundamental_div_mod_converse requires d > 0 (probed). The intended route is now u64 magnitudes plus a nonlinear_arith uniqueness lemma for b < 0 (probed OK). Constructs and notes were rewritten accordingly, and modeling rule 4 now says exec signed division is used only with positive divisors.
- signed_overflow_sign_bit_tests: probed that each frozen lemma closes with one bit_vector line. To keep the medium honest, added a sat_add client with frozen sat64 (i64 saturating_add and saturating_sub are unsupported at the pin, probed), and retitled the entry.
- barrett_reduction: reshaped barrett_reduce to return (r, c) with x == (barrett_q + c)*n + r and c <= 1, so the exec part must compute Barrett's quotient and cannot be a bare `x % n` (resolves the draft's open question). Fixed the spec literal to use the `int` suffix (probed 'type annotations needed' without it). Recorded the ~12-line lemma effort, and retimed to 40-70 min.
- inverse_mod_2_32_newton_hensel: replaced the vague milestone 4 (min(pk*pk, 2^32), 'divides or >=') with a concrete lemma_iter(n, x, x2, pk, t) that takes a target t dividing 2^32, including the 2^24 -> 2^32 final step.
- full_range_mulmod_double_and_add: retimed from 45-75 to 30-60 min; the loop shares M09's shape, so it is the low end of hard.
- q15_rounding_doubling_multiply: verified the i32-only path myself (the draft had probed only an i64 variant). Recorded the tight bound 0x3FFF_8000; the loose 2^30 bound gives an overflow error.
- multiply_64x64_from_32bit_halves, full_range_mulmod, montgomery_redc: flagged that `BANNED: u128` is bypassable via `0u128` plus `as _` (probed). Moved this to the first open question as a blocking checker issue, and added a modeling-rule note on algorithm pinning.
- features_checked: re-ran checked_rem_euclid, checked_div_euclid, time_after, magnitude, checked mul_add with `?`, the i64 wrapping_add and wrapping_mul specs, the unsupported-method list (added saturating_sub, carrying_add, next_multiple_of, widening_mul) and the vstd lemma names. Added the negative-divisor division, converse-precondition, u128-loophole, SQRDMULH-i32, sign-bit-lemma-tier and Barrett-lemma probes.
- Modeling rules: rewrote the division rule (positive divisors only for exec signed division), extended the bit_vector bridge rule (bridge via sign predicates), added witness return as a fourth pinning method, added the Hacker's Delight subset, and added a rule on the `int` suffix for wide spec literals.
- Absorbed entries M01 M08 M09 M10 M11 M24 M34 M35 M39 H07 were checked against their spec regions; titles and statements match. Added a pilot check note on leading_zeros for M35.
- Open questions: removed the resolved Barrett exec-bypass question, and added the checker loophole, signed-division, M11 placement and M35 leading_zeros questions.

</details>
