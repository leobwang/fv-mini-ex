// E034 | Sum after push | 1-3 min | drop_last, last, =~= inside arguments
// GOAL
//   Prove sum(s.push(x)) == sum(s) + x.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · sum_push
  1. Nothing to write: Verus unfolds sum(s.push(x)) one level by itself, to the sum of
     s.push(x).drop_last() plus s.push(x).last(), and it knows that last element is x.          R1
  2. After the unfolding, the sum on the left is taken over a sequence built from s, not over s
     itself. Verus does not see by itself that this sequence equals s: make it know that (R2).
  Checkpoints. Without the step: "postcondition not satisfied" on the ensures. With the step
  replaced by assert(sum(s.push(x)) == sum(s.push(x).drop_last()) + x): that assert verifies
  (step 1 is automatic) and the ensures still fails. With the step replaced by an assert that
  the two sums are equal (rather than their sequences): "assertion failed" on that assert.
*/
// BEGIN SPEC
spec fn sum(s: Seq<int>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum(s.drop_last()) + s.last() }
}

proof fn sum_push(s: Seq<int>, x: int)
    ensures sum(s.push(x)) == sum(s) + x,
// END SPEC
{
    assert(s.push(x).drop_last() =~= s);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Verus already unfolds sum(s.push(x)) once (R1). Which sequence is summed after that unfolding,
    and how is it related to s?
H2. s.push(x).drop_last() is s element by element, but sum of it becomes sum(s) only once that
    equality is a known fact: assert it with =~= (R2).
H3. assert(s.push(x).drop_last() =~= s);
*/
