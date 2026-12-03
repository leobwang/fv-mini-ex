// E050 | Truncating cast | 2-3 min | #[verifier::truncate], narrowing casts, by (bit_vector) requires
// GOAL
//   Split a 16-bit word x into its high byte r.0 and its low byte r.1: two u8 values with
//   x == 256 * r.0 + r.1 (as r.1 <= 255, that makes r.0 == x / 256 and r.1 == x % 256). Cut each
//   byte out with a truncating cast, as byte encoders do. % and / are banned: with them,
//   ((x / 256) as u8, (x % 256) as u8) verifies without any cast reasoning (E044's trick).
// BANNED: %, /
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · split16
  1. The low byte: a truncating cast of x to u8 keeps its low 8 bits.                          R1
  2. The high byte: shift x right by 8 (x >> 8), then cast that to u8 the same way.            R1
  3. The verifier knows neither byte's value. Prove x == 256 * hi + lo in ONE bit_vector
     assert, with both casts restated in its `requires`.                                      R2
  4. Return (hi, lo).
  Checkpoints. Without the step 3 assert: "postcondition not satisfied" on the ensures. With the
  assert but without its `requires`: "bitvector assertion not satisfied" on the assert. With
  only the low byte's cast in `requires`: the same.
*/
// BEGIN SPEC
fn split16(x: u16) -> (r: (u8, u8))
    ensures x == 256 * r.0 + r.1,
// END SPEC
{
    let hi = #[verifier::truncate] ((x >> 8) as u8);
    let lo = #[verifier::truncate] (x as u8);
    assert(x == 256 * hi + lo) by (bit_vector)
        requires
            hi == #[verifier::truncate] ((x >> 8) as u8),
            lo == #[verifier::truncate] (x as u8),
    ;
    (hi, lo)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both casts compile and verify, but the verifier does not know the values they produce (R1).
H2. Only the bit-vector solver knows what a truncating cast and >> do, and it sees nothing but
    its `requires`. Prove x == 256 * hi + lo there, with the two casts' definitions in
    `requires` (R2; W1 does the same for a u32 and its low u16).
H3. let hi = #[verifier::truncate] ((x >> 8) as u8);  let lo = #[verifier::truncate] (x as u8);
    assert(x == 256 * hi + lo) by (bit_vector)
        requires hi == #[verifier::truncate] ((x >> 8) as u8), lo == #[verifier::truncate] (x as u8);
*/
