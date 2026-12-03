// E007 | Cube is positive | 1-3 min | proof fn, lemma call
// GOAL
//   Prove that x * x * x > 0 for x > 0, using the provided lemma_mul_pos.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · cube_pos
  1. Read the goal x * x * x > 0 as (x * x) * x > 0: a product of x * x and x.                R2
  2. Make x * x > 0 known: one call of lemma_mul_pos. Its requires (x > 0, twice) come from
     cube_pos's own `requires`.                                                               R1
  3. A second call of lemma_mul_pos, on the outer product: one argument is the inner product
     (R2), the other is x; its requires are step 2's fact and x > 0. Its ensures is the goal. R1 R2
  Checkpoints. Without step 2's call: "precondition not satisfied" at the second call, on
  lemma_mul_pos's `requires x > 0`, and the tree shows the first argument's `tmp% > 0 ✘` (the
  verifier does not know x * x > 0). Without step 3's call: "postcondition not satisfied" on
  `ensures x * x * x > 0`.
*/
// BEGIN SPEC
proof fn lemma_mul_pos(x: int, y: int)
    requires x > 0, y > 0,
    ensures x * y > 0,
{
    // Provided. (This proof style is the subject of a later exercise.)
    assert(x * y > 0) by (nonlinear_arith) requires x > 0, y > 0;
}

proof fn cube_pos(x: int)
    requires x > 0,
    ensures x * x * x > 0,
// END SPEC
{
    lemma_mul_pos(x, x);
    lemma_mul_pos(x * x, x);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. x * x * x is (x * x) * x (R2): a product of two positive things, if x * x is positive.
H2. Call the lemma twice (R1): first to learn x * x > 0, then with x * x as one argument,
    as W1 chains its two calls.
H3. lemma_mul_pos(x, x); then a second call whose requires are x * x > 0 and x > 0.
*/
