// E125 | Split a wide limb at bit 51 | 2-3 min | u128, & and >> instead of % and /, by (bit_vector) with requires, casts inside bit_vector, radix-2^51 limbs
// GOAL
//   curve25519-dalek's u64 backend stores a field element as five u64 limbs of 51 bits each
//   (radix 2^51). Its carry chains split a wide u128 value x into the low 51 bits (the limb that
//   stays) and the carry x >> 51 (added to the next limb). pow2_51() is 2^51. Given x < 2^115,
//   return r = (lo, hi) as two u64 with lo < 2^51 and x == lo + hi * 2^51 over unbounded
//   integers; the bound on x is what makes hi fit in a u64. Split with the mask 2^51 - 1
//   (0x7_ffff_ffff_ffff) and >> 51, as dalek does. % and / (and checked_rem, checked_div) are
//   banned: with them, ((x % 2^51) as u64, (x / 2^51) as u64) verifies with no proof at all.
// BANNED: %, /, checked_rem, checked_div
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · split51
  1. The limb: the low 51 bits, x & 0x7_ffff_ffff_ffff (the mask 2^51 - 1), cast to u64.       R1
  2. The carry: x >> 51, cast to u64.                                                          R2
  3. The verifier knows nothing about the values of &, >> or these casts. Prove both
     postconditions in ONE bit_vector assert: lo < 2^51 and x == lo + hi * 2^51. Its
     `requires` says what lo and hi are (R1), and restates the function's bound on x (R2):
     inside the assert a cast to u64 keeps only the low 64 bits, and the function's
     `requires` is not visible there.                                                      R1 R2
  4. Return (lo, hi).
  Checkpoints. Without the step 3 assert: "postcondition not satisfied" on both ensures
  clauses. Step 3 without the restated bound on x, or without the clause that says what lo
  is: "bitvector assertion not satisfied".
*/
// BEGIN SPEC
#[verifier::inline]
spec fn pow2_51() -> int { 0x8_0000_0000_0000int }

fn split51(x: u128) -> (r: (u64, u64))
    requires
        x < 0x8_0000_0000_0000_0000_0000_0000_0000,  // 2^115 = 2^51 * 2^64
    ensures
        r.0 < pow2_51(),
        x == r.0 + r.1 * pow2_51(),
// END SPEC
{
    let lo = (x & 0x7_ffff_ffff_ffff) as u64;  // the low 51 bits: mask 2^51 - 1
    let hi = (x >> 51) as u64;  // the carry
    // WHY: inside bit_vector the casts truncate to 64 bits, and the function's `requires` is
    // invisible, so the bound on x is restated: without it, hi could lose high bits.
    assert(lo < pow2_51() && x == lo + hi * pow2_51()) by (bit_vector)
        requires
            lo == (x & 0x7_ffff_ffff_ffff) as u64,
            hi == (x >> 51) as u64,
            x < 0x8_0000_0000_0000_0000_0000_0000_0000,
    ;
    (lo, hi)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three lines and a return: the two parts, then one bit_vector assert (R1). Outside
    `by (bit_vector)` the verifier knows nothing about &, >> or a narrowing cast.
H2. lo = (x & mask) as u64 and hi = (x >> 51) as u64. The assert's `requires` must say what lo
    and hi are (R1), and restate x < 2^115 (R2): without it, hi's cast may cut off high bits.
H3. assert(lo < pow2_51() && x == lo + hi * pow2_51()) by (bit_vector)
        requires
            lo == (x & 0x7_ffff_ffff_ffff) as u64,
            hi == (x >> 51) as u64,
            x < 0x8_0000_0000_0000_0000_0000_0000_0000,
    ;
*/
