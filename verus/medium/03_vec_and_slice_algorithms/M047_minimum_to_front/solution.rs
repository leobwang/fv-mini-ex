// M047 | Minimum to front | 10-15 min | to_multiset, permutation, swap, index of minimum
// GOAL
//   Move a minimum element to index 0 by finding its index and swapping it with v[0].
//   The result must be a permutation of the input (same multiset) with v[0] <= every element.
//   The check does not see that you did one swap: a body that also moves other elements passes too.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · min_to_front
  1. Enable vstd's multiset facts at the top of the body (`broadcast use` of the group).       R2
  2. Find an index m of a minimum: m: usize starts at 0, then one loop for i in 1..v.len()
     that moves m to i when v[i] is smaller than v[m].                                      R3 R4
  3. Invariants (the loop does not change v, so v needs none):
       m < v.len()                                 m stays a valid index                     R3
       v[m] is <= every element scanned so far:  forall|j: int| 0 <= j < i ==> …            R4
         (the third postcondition, with v[0] replaced by v[m as int] and the bound by i)
  4. Swap v[0] and v[m]: read both into temporaries, then two sets.                          R1
     After the loop the R4 invariant at i = v.len() says v[m] is a minimum of all of v; the
     swap puts it at index 0, and R2's facts about update give the same multiset.
  5. Optional: `assert(v@ == old(v)@.update(0, …).update(m as int, …));` names the final state
     as two updates (R1's probe). With R2's group enabled the verifier finds this by itself.
  Checkpoints. Without the R2 step: "postcondition not satisfied" on the to_multiset
  postcondition. Without `m < v.len()`: "precondition not satisfied" on v[m] in the loop, on
  reading v[m] after it, and on v.set(m, …). Without the R4 invariant: "postcondition not
  satisfied" on the forall postcondition. Without the second set (and the step-5 assert):
  "postcondition not satisfied" on the to_multiset postcondition. Without the step-5 assert
  alone: still verifies.
*/
// BEGIN SPEC
fn min_to_front(v: &mut Vec<i64>)
    requires v.len() > 0,
    ensures
        final(v).len() == old(v).len(),
        final(v)@.to_multiset() == old(v)@.to_multiset(),
        forall|i: int| 0 <= i < final(v).len() ==> final(v)[0] <= #[trigger] final(v)[i],
// END SPEC
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    let mut m: usize = 0;
    for i in 1..v.len()
        invariant
            m < v.len(),
            forall|j: int| 0 <= j < i ==> v[m as int] <= v[j],
    {
        if v[i] < v[m] {
            m = i;
        }
    }
    let a = v[0];
    let b = v[m];
    v.set(0, b);
    v.set(m, a);
    assert(v@ == old(v)@.update(0, b).update(m as int, a));
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two phases: a loop that finds an index m of a minimum (W1's loop, with R3 + R4), then one
    swap of v[0] and v[m] by two sets (R1).
H2. Invariant: m stays a valid index (R3) and v[m] is <= every element scanned so far (R4). For
    the multiset, enable the to_multiset facts with `broadcast use` (R2): after the two sets
    the verifier knows v@ as two updates of old(v)@ (R1), and the group's update fact gives
    the same multiset.
H3. broadcast use vstd::seq_lib::group_to_multiset_ensures;
    for i in 1..v.len() invariant m < v.len(), forall|j: int| 0 <= j < i ==> v[m as int] <= v[j]
*/
