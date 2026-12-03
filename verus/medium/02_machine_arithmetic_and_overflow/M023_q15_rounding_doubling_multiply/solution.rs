// M023 | Q15 rounding doubling multiply-high (SQRDMULH) | 15-20 min | Q15 fixed point, saturation special case, tight nonlinear_arith product bound, signed >> bridged by bit_vector, narrowing cast
// GOAL
//   ARM's SQRDMULH (signed saturating rounding doubling multiply returning the high half) on one
//   16-bit lane. A Q15 number is an i16 a standing for a / 2^15, a value in [-1, 1). The doubled
//   product 2 * a * b is the Q31 form of a * b (scale 2^31); its high half, rounded to nearest by
//   adding 2^15 = 0x8000 first, is the Q15 result floor((2 * a * b + 0x8000) / 2^16). In the spec,
//   `/` by the positive literal 0x1_0000 (2^16) is that floor, also for negative values, and
//   sat16(x) clamps x to the i16 range [-32768, 32767]. Over unbounded int:
//   r == sat16((2 * a * b + 0x8000) / 0x1_0000). The code must compute it in i16 and i32 only
//   and never overflow. Banned: the types i64 and i128, in which the overflow question goes away
//   (also as a suffixed literal such as 0i64, which ./check cannot see: honour system), and the
//   `nonlinear` attribute, which turns on nonlinear reasoning for a whole function.
// BANNED: i64, i128, nonlinear
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · sqrdmulh16
  Compute in i32 what the spec says over int: t = 2 * a * b + 0x8000, then r = t >> 16 (an
  arithmetic shift right, which is floor division by 2^16).
  1. Saturation first. One input pair has a result that does not fit: a == b == -32768
     (-1 * -1 = +1 in Q15). There 2 * a * b = 2^31 overflows i32 and the quotient is 32768 >
     i16::MAX. Return 0x7FFF for it with an early return; after it, the pair is excluded.      R1
  2. Bound the product before computing it, with the step-1 fact as the only requires (the i16
     ranges of a and b are known to the block). In exactly this form:
       assert(-0x3FFF_8000 <= a * b <= 0x3FFF_8000) by (nonlinear_arith)
           requires !(a == -0x8000 && b == -0x8000);                                           R2
     0x3FFF_8000 is 32768 * 32767. The looser 0x4000_0000 (= 2^30) leaves 2 * p overflowing.
  3. Exec, widening each factor before multiplying: p = (a as i32) * (b as i32), then
     t = 2 * p + 0x8000 and r = t >> 16, all i32.
  4. Bracket the shift: r * 0x1_0000 <= t < r * 0x1_0000 + 0x1_0000, by bit_vector with
     requires r == t >> 16i32. It makes r the floor of t / 2^16 and keeps r inside the i16
     range, so the cast r as i16 at the end is exact.                                          R3
  5. Regroup: the spec's 2 * a * b is (2 * a) * b, the code's 2 * p is 2 * (a * b).
       assert(2 * a * b == 2 * (a * b)) by (nonlinear_arith);                                  R4
  6. Return r as i16. sat16 unfolds by itself; it changes nothing here, since r is in range.
  Checkpoints. Without the R1 step: "requires not satisfied" on !(a == -0x8000 && b == -0x8000)
  in the R2 step's requires. Without the R2 step: "possible arithmetic underflow/overflow" on
  (a as i32) * (b as i32) and on 2 * p. With the loose bound 0x4000_0000 instead: "possible
  arithmetic underflow/overflow" on 2 * p and on 2 * p + 0x8000. Without the R3 step:
  "postcondition not satisfied", and the note "value may be out of range of the target type" on
  r as i16. Without the R4 step: "postcondition not satisfied". The naive body t / 0x1_0000
  instead of t >> 16 and no bracket (exec `/` on a signed type truncates toward zero, not
  floor): "postcondition not satisfied"; with the bracket kept, "requires not satisfied" on its
  r == t >> 16i32. For a failed postcondition, fix the clause under "failed this postcondition",
  not every ✘.
*/
// BEGIN SPEC
spec fn sat16(x: int) -> int {
    if x < -0x8000 { -0x8000 } else if x > 0x7FFF { 0x7FFF } else { x }
}

fn sqrdmulh16(a: i16, b: i16) -> (r: i16)
    ensures
        r == sat16((2 * a * b + 0x8000) / 0x1_0000),
// END SPEC
{
    if a == -0x8000 && b == -0x8000 {
        return 0x7FFF;  // WHY: 2 * a * b = 2^31 overflows i32; the only input that saturates
    }
    // WHY: on this route (2 * p in i32) 0x4000_0000 is not enough: 2 * p alone could be 2^31.
    assert(-0x3FFF_8000 <= a * b <= 0x3FFF_8000) by (nonlinear_arith)
        requires !(a == -0x8000 && b == -0x8000);
    let p = (a as i32) * (b as i32);
    let t = 2 * p + 0x8000;
    let r = t >> 16;  // WHY: t / 0x1_0000 would truncate toward zero; >> is floor
    assert(r * 0x1_0000 <= t < r * 0x1_0000 + 0x1_0000) by (bit_vector)
        requires r == t >> 16i32;
    assert(2 * a * b == 2 * (a * b)) by (nonlinear_arith);
    r as i16
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Only one input pair saturates; give it its answer first (R1). Every other input fits in i32
    once you have a product bound (R2), and the shift needs a bit_vector bracket before Verus
    knows what it computes (R3).
H2. W2 is the first half at 8 bits (special case, tight bound, regroup) and W1 the second half
    (product, shift, bracket, cast). Here: special case a == b == -0x8000, then the tight bound
    0x3FFF_8000, then p, t = 2 * p + 0x8000 and r = t >> 16 in i32, the bracket, the regrouping
    2 * a * b == 2 * (a * b) (R4), and r as i16.
H3. if a == -0x8000 && b == -0x8000 { return 0x7FFF; }
    assert(-0x3FFF_8000 <= a * b <= 0x3FFF_8000) by (nonlinear_arith)
        requires !(a == -0x8000 && b == -0x8000);
    let p = (a as i32) * (b as i32);
    let t = 2 * p + 0x8000;
    let r = t >> 16;
    assert(r * 0x1_0000 <= t < r * 0x1_0000 + 0x1_0000) by (bit_vector) requires r == t >> 16i32;
    then the R4 regrouping assert, and return r as i16.
*/
