// E018 | A power of two above n | 1-3 min | assert-by, proving exists
// GOAL
//   Prove that some power of two exceeds n. lemma_pow2_gt (E010) is provided.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · exists_pow2_above
  1. Pick a witness w, a concrete k for which pow2(k) > n holds. The provided lemma names one.  R2
  2. Make pow2(w) > n a known fact: an assert-by whose block calls lemma_pow2_gt at w. Only the
     asserted fact survives the block, so it must mention pow2(w).                              R1
  3. Nothing more: the known term pow2(w) matches the trigger pow2(k) of the exists, and the
     verifier instantiates k := w by itself.                                                    R2
  Checkpoints. Without the step (empty body): "postcondition not satisfied" on the ensures. With
  an assert-by whose asserted fact does not mention pow2(w), such as assert(n >= 0) by { … }
  around the lemma call: the same error, since the lemma's facts stay inside the block.
*/
// BEGIN SPEC
spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

proof fn lemma_pow2_gt(n: nat)
    ensures pow2(n) > n,
    decreases n,
{
    // Provided (this is E10).
    if n > 0 {
        lemma_pow2_gt((n - 1) as nat);
    }
}

proof fn exists_pow2_above(n: nat)
    ensures exists|k: nat| pow2(k) > n,
// END SPEC
{
    assert(pow2(n) > n) by {
        lemma_pow2_gt(n);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Which k works? The provided lemma_pow2_gt suggests one: an exists needs a witness (R2).
H2. Make pow2(w) > n a known fact for your witness w with an assert-by that calls the lemma (R1).
    The exists then follows by itself, because pow2(w) now appears as a term (R2).
H3. assert(pow2(n) > n) by { lemma_pow2_gt(n); }
*/
