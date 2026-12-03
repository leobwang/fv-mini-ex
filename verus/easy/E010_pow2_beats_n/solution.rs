// E010 | pow2 beats n | 2-3 min | induction in a proof fn, decreases
// GOAL
//   Prove pow2(n) > n for every natural n, where pow2(n) = 2^n (pow2(0) = 1,
//   pow2(n) = 2 * pow2(n - 1)), by induction.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_pow2_gt
  1. Below END SPEC, just before the body: a termination measure for the recursion.            R2
  2. Base case n == 0: nothing to write; one unfolding gives pow2(0) == 1 > 0.
  3. Step case, guarded by `if n > 0`: call the lemma itself on (n - 1) as nat. That call is the
     induction hypothesis pow2(n - 1) > n - 1; with one unfolding of pow2(n) the verifier
     finishes the arithmetic.                                                                  R1
  Checkpoints. Without step 1: "recursive function must have a decreases clause" on the lemma's
  name. Without the call: "postcondition not satisfied" on the ensures. With the call but no
  `if n > 0` guard: "could not prove termination" on the call.
*/
// BEGIN SPEC
spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

proof fn lemma_pow2_gt(n: nat)
    ensures pow2(n) > n,
// END SPEC
    decreases n,
{
    if n > 0 {
        lemma_pow2_gt((n - 1) as nat);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The base case n == 0 is automatic; the step needs the fact for n - 1 (R1).
H2. Induction: the lemma calls itself on n - 1, guarded by n > 0 (R1), and carries a measure
    that the call makes smaller (R2).
H3. The measure is n. The step case: if n > 0 { lemma_pow2_gt((n - 1) as nat); }
*/
