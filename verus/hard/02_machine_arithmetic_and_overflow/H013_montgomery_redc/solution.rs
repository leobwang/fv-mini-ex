// H013 | Montgomery reduction and multiplication (R = 2^64) | 45-90 min | Montgomery REDC, reduce-then-narrow cast, wrapping_mul spec, chained mod lemmas, associativity, overflow budget, exact division by a literal, congruence transfer, milestones
// GOAL
//   Montgomery reduction (Montgomery 1985, REDC) computes modulo an odd n without dividing by n;
//   bignum and crypto libraries use it with 64-bit words. Notation: x mod k is x % k, the
//   remainder in [0, k); x ≡ y (mod k) means x % k == y % k. Write R = 2^64
//   (0x1_0000_0000_0000_0000 in code; `^` is XOR) and take 1 < n < 2^63 odd. The caller supplies
//   ninv = N' with n * ninv ≡ -1 (mod R), i.e. (n * ninv) % R == R - 1 == 0xFFFF_FFFF_FFFF_FFFF.
//   redc(t), for t < n * R, returns t * R^-1 mod n (R^-1 is R's inverse mod n), the r < n with
//   r * R ≡ t (mod n); the spec says it without R^-1, and since R is invertible mod odd n it
//   pins r. REDC: m = (t mod R) * ninv mod R makes t + m * n divisible by R; u = (t + m * n) / R
//   is below 2n; subtract n once if u >= n. mont_mul(a, b), for a, b < n, is redc(a * b): with
//   a = x * R mod n and b = y * R mod n (Montgomery form) it returns x * y * R mod n.
//   The words are u64; t and the sum t + m * n are u128, Rust's widest integer, so there is no
//   wider type to fall back on: n < 2^63 is the overflow budget that keeps t + m * n below 2^128.
//   Finish with the conditional subtraction. The spec states only the value, so `u % n` would
//   pass too, but that is the division by n that REDC exists to avoid.
//   Banned: the `nonlinear` attribute, which turns on nonlinear reasoning for a whole function:
//   the products are the lesson.
// BANNED: nonlinear
//
// GUIDE
//   Entries R1–R8: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_mod_multiples_vanish;
use vstd::arithmetic::div_mod::lemma_mul_mod_noop_left;
use vstd::arithmetic::div_mod::lemma_mul_mod_noop_right;
use vstd::arithmetic::mul::lemma_mul_is_associative;

verus! {

// MILESTONE (optional: change or delete)
// t + m * n is a multiple of R: m * n ≡ (t mod R) * ninv * n ≡ (t mod R) * (-1) (mod R).
proof fn lemma_redc_divisible(t: int, n: int, ninv: int, m: int)
    requires
        (n * ninv) % 0x1_0000_0000_0000_0000 == 0xFFFF_FFFF_FFFF_FFFF,
        m == ((t % 0x1_0000_0000_0000_0000) * ninv) % 0x1_0000_0000_0000_0000,
    ensures
        (t + m * n) % 0x1_0000_0000_0000_0000 == 0,
{
    // WHY: W1's chain. (m * n) % R becomes (tl * (ninv * n)) % R, then (ninv * n) % R is the
    // literal R - 1, and (tl * (R - 1) + t) % R == 0 is linear.
    let tl = t % 0x1_0000_0000_0000_0000;
    lemma_mul_mod_noop_left(tl * ninv, n, 0x1_0000_0000_0000_0000);
    lemma_mul_is_associative(tl, ninv, n);
    lemma_mul_mod_noop_right(tl, ninv * n, 0x1_0000_0000_0000_0000);
}

// MILESTONE (optional: change or delete)
// The overflow budget: t + m * n < 2 * n * R, which is below 2^128 because n < 2^63.
proof fn lemma_redc_bound(t: int, n: int, m: int)
    requires
        0 <= t < n * 0x1_0000_0000_0000_0000,
        0 <= m < 0x1_0000_0000_0000_0000,
        0 < n < 0x8000_0000_0000_0000,
    ensures
        (t + m * n) / 0x1_0000_0000_0000_0000 < 2 * n,
        t + m * n < 0x1_0000_0000_0000_0000_0000_0000_0000_0000,
{
    // WHY: Verus does not multiply bounds; with m * n < R * n (linear in n) it adds t < n * R
    // and uses n < 2^63 and the literal division by itself.
    assert(m * n < 0x1_0000_0000_0000_0000 * n) by (nonlinear_arith)
        requires 0 <= m < 0x1_0000_0000_0000_0000, 0 < n;
}

// MILESTONE (optional: change or delete)
// Adding m * n does not change the class mod n.
proof fn lemma_redc_congruent(t: int, n: int, m: int, u: int)
    requires
        n > 0,
        u * 0x1_0000_0000_0000_0000 == t + m * n,
    ensures
        (u * 0x1_0000_0000_0000_0000) % n == t % n,
{
    // WHY: t + m * n is a named value (u * R), so the lemma's (n * m + t) % n matches it.
    lemma_mod_multiples_vanish(m, t, n);
}

// MILESTONE (optional: change or delete)
// Subtracting n before scaling does not change the class mod n.
proof fn lemma_sub_keeps(u: int, n: int, k: int)
    requires
        n > 0,
    ensures
        ((u - n) * k) % n == (u * k) % n,
{
    // WHY: subtracting n is adding the multiple n * (-k) after multiplying out.
    assert((u - n) * k == n * (-k) + u * k) by (nonlinear_arith);
    lemma_mod_multiples_vanish(-k, u * k, n);
}

/* SKELETON · redc
  R is 2^64, 0x1_0000_0000_0000_0000 in code. The four milestones above carry the proof; prove
  them first (each is a few lines), then the body is exec code plus four lemma calls.
  1. The low word of t: tl = (t % R) as u64. Reduce first, then cast: `t as u64` (truncation)
     has an unknown value.                                                                    R1
  2. m = tl.wrapping_mul(ninv). Verus knows m == (tl * ninv) % 2^64 by itself.                R2
  3. lemma_redc_divisible (milestone): W1's three-call chain, with t % R in the role of x and
     ninv * n ≡ -1 in place of 1. Once (ninv * n) % R is the literal R - 1, Verus finishes.   R3 R4
  4. lemma_redc_bound (milestone): one step,                                                  R5
       assert(m * n < 0x1_0000_0000_0000_0000 * n) by (nonlinear_arith)
           requires 0 <= m < 0x1_0000_0000_0000_0000, 0 < n;
  5. Call both in a proof block (casts: t as int, …). Then s = t + m as u128 * n as u128 fits,
     and u = s / R: Verus knows u * 2^64 == s, since s % 2^64 == 0.                           R6
  6. lemma_redc_congruent (milestone): one vstd call that drops a multiple of n. Call it on u. R7
  7. u < 2n. If u >= n: lemma_sub_keeps (milestone: R8 with n subtracted instead of added) on
     (u, n, R), and return (u - n as u128) as u64; else u as u64. Both casts keep the value,
     since the result is below 2n < 2^64 (R1).                                                R8
  Checkpoints. Without the lemma_redc_bound call: "possible arithmetic underflow/overflow" twice
  on let s = t + m as u128 * n as u128 (the product and the sum), after the note "function body
  check: not all errors may have been reported" (Verus stopped listing errors in redc: fix the
  listed ones and rerun). Without the lemma_redc_divisible call: "precondition not satisfied" on
  lemma_redc_congruent's u * 0x1_0000_0000_0000_0000 == t + m * n (u * 2^64 == s needs
  s % 2^64 == 0). Without the lemma_redc_congruent call, or the lemma_sub_keeps call:
  "postcondition not satisfied" on (r * 0x1_0000_0000_0000_0000) % (n as int) == (t as int) %
  (n as int). With the naive `t as u64` in step 1: "precondition not satisfied" on
  lemma_redc_divisible's m == ((t % 0x1_0000_0000_0000_0000) * ninv) % 0x1_0000_0000_0000_0000,
  and the note "value may be out of range of the target type" at the cast. With the naive
  `s >> 64` in step 5 (u's value is then unknown), in this order: the note "not all errors may
  have been reported"; "postcondition not satisfied" with `failed this postcondition` under
  r < n and a second span, "at the end of the function body", under the whole if/else;
  "precondition not satisfied" on lemma_redc_congruent's u * 0x1_0000_0000_0000_0000 ==
  t + m * n; and the out-of-range note at (u - n as u128) as u64. When a postcondition fails,
  the tree can mark every ensures ✘: fix the clause under `failed this postcondition`, not
  every ✘.
*/
// BEGIN SPEC
fn redc(t: u128, n: u64, ninv: u64) -> (r: u64)
    requires
        n % 2 == 1,
        1 < n < 0x8000_0000_0000_0000,
        (n * ninv) % 0x1_0000_0000_0000_0000 == 0xFFFF_FFFF_FFFF_FFFF,
        t < n * 0x1_0000_0000_0000_0000,
    ensures
        r < n,
        (r * 0x1_0000_0000_0000_0000) % (n as int) == (t as int) % (n as int),
// END SPEC
{
    // WHY: reduce before narrowing; `t as u64` would have an unknown value.
    let tl = (t % 0x1_0000_0000_0000_0000) as u64;
    let m = tl.wrapping_mul(ninv);
    proof {
        lemma_redc_divisible(t as int, n as int, ninv as int, m as int);
        // WHY: the overflow budget for the u128 sum; there is no wider type.
        lemma_redc_bound(t as int, n as int, m as int);
    }
    let s = t + m as u128 * n as u128;
    // WHY: `/` by the literal, not `s >> 64`: Verus knows nothing about a shift's value.
    let u = s / 0x1_0000_0000_0000_0000;
    proof {
        lemma_redc_congruent(t as int, n as int, m as int, u as int);
    }
    // WHY: one conditional subtraction, not `u % n`: no division by n.
    if u >= n as u128 {
        proof {
            lemma_sub_keeps(u as int, n as int, 0x1_0000_0000_0000_0000);
        }
        (u - n as u128) as u64
    } else {
        u as u64
    }
}

/* SKELETON · mont_mul
  1. Bound the product for redc's `requires` t < n * 2^64 (and for the u128 multiply):       R5
       assert(a * b < n * 0x1_0000_0000_0000_0000) by (nonlinear_arith)
           requires a < n, b < n, n < 0x8000_0000_0000_0000;
  2. Return redc on the u128 product of a and b. Its ensures is this function's.
  Checkpoints. Without step 1: "precondition not satisfied" on redc's
  t < n * 0x1_0000_0000_0000_0000 (at the call) and "possible arithmetic underflow/overflow" on
  a as u128 * b as u128 (Verus does not multiply the u64 bounds by itself), after the note "not
  all errors may have been reported".
*/
// BEGIN SPEC
fn mont_mul(a: u64, b: u64, n: u64, ninv: u64) -> (r: u64)
    requires
        n % 2 == 1,
        1 < n < 0x8000_0000_0000_0000,
        (n * ninv) % 0x1_0000_0000_0000_0000 == 0xFFFF_FFFF_FFFF_FFFF,
        a < n,
        b < n,
    ensures
        r < n,
        (r * 0x1_0000_0000_0000_0000) % (n as int) == (a * b) % (n as int),
// END SPEC
{
    // WHY: redc's `requires` t < n * R, and the u128 multiply's overflow goal.
    assert(a * b < n * 0x1_0000_0000_0000_0000) by (nonlinear_arith)
        requires a < n, b < n, n < 0x8000_0000_0000_0000;
    redc(a as u128 * b as u128, n, ninv)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Work bottom-up: prove the four milestones first. lemma_redc_divisible is a chain of three
    vstd calls (R3, R4, R3: W1), lemma_redc_congruent one vstd call (R7), lemma_sub_keeps a
    multiply-out step and one vstd call (R8), lemma_redc_bound the one R5 step. The exec body of
    redc is then five lines: the low word (R1), m (R2), the sum, the exact division (R6), and one
    conditional subtraction.
H2. lemma_redc_divisible: with tl = t % R, rewrite (m * n) % R as ((tl * ninv) * n) % R
    (mul_mod_noop_left on tl * ninv and n), regroup to tl * (ninv * n) (associativity on tl, ninv,
    n), then (tl * ((ninv * n) % R)) % R (mul_mod_noop_right on tl and ninv * n); (ninv * n) % R
    is the literal R - 1 and Verus finishes. lemma_redc_congruent is R7 with k = m and x = t.
    lemma_sub_keeps writes (u - n) * k as n * (-k) + u * k, then R7 with -k.
H3. lemma_redc_divisible: let tl = t % 0x1_0000_0000_0000_0000;
      lemma_mul_mod_noop_left(tl * ninv, n, 0x1_0000_0000_0000_0000);
      lemma_mul_is_associative(tl, ninv, n);
      lemma_mul_mod_noop_right(tl, ninv * n, 0x1_0000_0000_0000_0000);
    lemma_redc_congruent: lemma_mod_multiples_vanish(m, t, n);
    lemma_sub_keeps: assert((u - n) * k == n * (-k) + u * k) by (nonlinear_arith);
      lemma_mod_multiples_vanish(-k, u * k, n);
    redc: let tl = (t % 0x1_0000_0000_0000_0000) as u64; let m = tl.wrapping_mul(ninv);
      proof { lemma_redc_divisible(..); lemma_redc_bound(..); }
      let u = (t + m as u128 * n as u128) / 0x1_0000_0000_0000_0000;
      proof { lemma_redc_congruent(..); }
      if u >= n as u128 { proof { lemma_sub_keeps(u as int, n as int, 0x1_0000_0000_0000_0000); }
      (u - n as u128) as u64 } else { u as u64 }
    mont_mul: the step-1 assert, then redc(a as u128 * b as u128, n, ninv).
*/
