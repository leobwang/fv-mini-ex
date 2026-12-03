// E051 | Shift is division | 2-3 min | vstd::bits shift lemmas, vstd::arithmetic::power2, lemma2_to64
// GOAL
//   pow2(n) is 2^n (vstd's, on nat); x >> k shifts the bits of x right by k places. Show that
//   on u64 a right shift is division by a power of two: shr_div returns x / 2^k, and shift_ten
//   proves that shifting a byte count right by 10 gives its count of KiB, x / 1024.
// BANNED: bit_vector
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::power2::{pow2, lemma2_to64};
use vstd::bits::lemma_u64_shr_is_div;

verus! {

/* SKELETON · shr_div
  1. Return x >> k. The verifier knows nothing about what >> computes.
  2. Before it, in a proof { } block, call the shift lemma at (x, k); its requires k < 64 is
     the function's own requires.                                                             R1
  Checkpoints. Without the step: "postcondition not satisfied" on the ensures.
*/
// BEGIN SPEC
fn shr_div(x: u64, k: u64) -> (r: u64)
    requires k < 64,
    ensures r == x as nat / pow2(k as nat),
// END SPEC
{
    proof {
        lemma_u64_shr_is_div(x, k);
    }
    x >> k
}

/* SKELETON · shift_ten
  1. Call the shift lemma at (x, 10): it turns x >> 10 into x / pow2(10).                     R1
  2. pow2(10) is still unknown. Call the lemma that gives the values of pow2 up to 2^32.      R2
  Checkpoints. Without step 1: "postcondition not satisfied" on the ensures. Without step 2:
  the same error.
*/
// BEGIN SPEC
proof fn shift_ten(x: u64)
    ensures x >> 10 == x / 1024,
// END SPEC
{
    lemma_u64_shr_is_div(x, 10);
    lemma2_to64();
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. vstd proves >> correct once, in vstd::bits; each lemma there says what one shift computes
    (R1). Concrete powers of two come from vstd::arithmetic::power2 (R2).
H2. shr_div: the body is x >> k, with lemma_u64_shr_is_div(x, k) in a proof { } block before
    it (R1). shift_ten: the same lemma at shift 10, then lemma2_to64() for pow2(10) == 1024 (R2).
H3. shr_div:   proof { lemma_u64_shr_is_div(x, k); }  x >> k
    shift_ten: lemma_u64_shr_is_div(x, 10); lemma2_to64();
*/
