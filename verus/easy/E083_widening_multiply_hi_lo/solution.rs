// E083 | Widening multiply into high and low words | 2-3 min | u128, tight product bound, split by / and % 2^64, narrowing cast
// GOAL
//   Compute a * b + c + d for a, b, c, d: u64 (the multiply-accumulate step of multi-word
//   arithmetic) exactly, and return it as two u64 words: r.0 the high word and r.1 the low word,
//   so that r.0 * 2^64 + r.1 == a * b + c + d over unbounded integers. The result can need all
//   128 bits; compute it in u128 and split it.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · mul_add_wide
  1. Before any exec arithmetic, one `assert(...) by (nonlinear_arith)` bounding a * b. It must
     leave room for the two additions: E046's bound a * b <= u128::MAX does not. The largest
     product of two u64 is u64::MAX * u64::MAX = 2^128 - 2^65 + 1, and two more u64 fill the
     rest of the range exactly.                                                                R1
  2. Widen all four inputs to u128 and compute p = a * b + c + d there.                        R1
  3. Split p into words: the high word is p / 2^64, the low word p % 2^64, each with the
     literal 0x1_0000_0000_0000_0000, then cast to u64. Both fit, so the casts keep their
     values. Not `p >> 64` and not `p as u64`: the verifier knows nothing about their values.  R2
  Checkpoints. Without step 1: "possible arithmetic underflow/overflow" on the multiplication
  and on the additions. With E046's bound a * b <= u128::MAX instead: the same error on the
  additions only. With `(p >> 64) as u64` or `p as u64` in step 3: "postcondition not
  satisfied".
*/
// BEGIN SPEC
fn mul_add_wide(a: u64, b: u64, c: u64, d: u64) -> (r: (u64, u64))
    ensures r.0 * 0x1_0000_0000_0000_0000 + r.1 == a * b + c + d,
// END SPEC
{
    // WHY: u128::MAX would cover the product but not the `+ c + d` after it.
    assert(a * b <= u64::MAX * u64::MAX) by (nonlinear_arith);
    let p = (a as u128) * (b as u128) + (c as u128) + (d as u128);
    ((p / 0x1_0000_0000_0000_0000) as u64, (p % 0x1_0000_0000_0000_0000) as u64)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three lines: a bound, the u128 computation, the split (R1, then R2).
H2. The bound must cover a * b and both additions: bound the product by u64::MAX * u64::MAX
    (R1), not by u128::MAX. Split with / and % by the literal 2^64, never with >> or a
    truncating cast (R2).
H3. assert(a * b <= u64::MAX * u64::MAX) by (nonlinear_arith);
    let p = (a as u128) * (b as u128) + (c as u128) + (d as u128);
    then return ((p / 0x1_0000_0000_0000_0000) as u64, …).
*/
