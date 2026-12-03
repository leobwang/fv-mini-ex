// E009 | Unfold pow2 by hand | 1-3 min | assert, fuel
// GOAL
//   Prove pow2(4) == 16 with a chain of assert statements.
// BANNED: compute, compute_only, reveal_with_fuel
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · pow2_4
  1. Start at the bottom of the recursion: one assert that states the value of pow2(0).        R1
  2. Climb one level per assert, stopping one level below 4. Each assert needs a single
     unfolding of pow2 plus the value stated on the line above it.                              R2
  3. The ensures pow2(4) == 16 is then one more unfolding: nothing to add after the chain.
  Checkpoints. Without any one link of the chain: "assertion failed" on the next assert (the
  pow2(0) step missing: on the pow2(1) assert). Without the last link (pow2(3)): "postcondition
  not satisfied" on the ensures. With an empty body: "postcondition not satisfied".
*/
// BEGIN SPEC
spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

proof fn pow2_4()
    ensures pow2(4) == 16,
// END SPEC
{
    assert(pow2(0) == 1);
    assert(pow2(1) == 2);
    assert(pow2(2) == 4);
    assert(pow2(3) == 8);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start from the bottom of the recursion: what is pow2(0)? Say it with an assert (R1).
H2. A chain of asserts going up (R2): each one needs one unfolding of pow2 plus the assert above
    it. Stop at pow2(3); the ensures does the last unfolding itself.
H3. assert(pow2(0) == 1); assert(pow2(1) == 2); then the same line for each level up to pow2(3).
*/
