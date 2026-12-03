// E025 | Clamp all in place | 2-3 min | v.set, old(v) in invariants
// GOAL
//   Replace every element greater than hi by hi, in place. old(v) / final(v) are v at entry /
//   at exit.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · clamp_all
  1. Take n = v.len() before the loop, then one loop: for i in 0..n.                           R2
  2. Invariants. The loop forgets every fact about v that the invariant does not restate (R2):
       v.len() == n                                the length is kept                          R2
       n == old(v).len()                           links n to the entry value (optional here:
                                                   after the loop it is known again)           R2
       the finished part:   forall|j: int| 0 <= j < i ==> v[j] == …    clamped old(v)[j]       W1
       the untouched part:  forall|j: int| i <= j < n ==> v[j] == …    still old(v)[j]         R3
  3. In the body: if v[i] > hi, write hi into entry i; otherwise write nothing.                R1
  4. After the loop the invariants at i = n are the postconditions: nothing more to add.
  Checkpoints. Without the length invariant: "postcondition not satisfied" on the length clause,
  and "precondition not satisfied" on the read v[i] and on v.set. Without the finished part:
  "postcondition not satisfied" on the last clause. Without the untouched part, or without the
  write: "invariant not satisfied at end of loop body" on the finished part. Without
  n == old(v).len(): it still verifies.
*/
// BEGIN SPEC
fn clamp_all(v: &mut Vec<u64>, hi: u64)
    ensures
        final(v).len() == old(v).len(),
        forall|i: int| 0 <= i < old(v).len() ==>
            final(v)[i] == if old(v)[i] > hi { hi } else { old(v)[i] },
// END SPEC
{
    let n = v.len();
    for i in 0..n
        invariant
            v.len() == n,
            n == old(v).len(),
            forall|j: int| 0 <= j < i ==> v[j] == if old(v)[j] > hi { hi } else { old(v)[j] },
            forall|j: int| i <= j < n ==> v[j] == old(v)[j],
    {
        if v[i] > hi {
            v.set(i, hi);
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One loop over 0..n with n = v.len() taken first; write with v.set(i, hi) (R1) only where
    v[i] > hi. W1 has the same shape with a condition on the index instead of the value.
H2. Three invariants: the length is unchanged (R2), the finished part (j < i) holds the clamped
    old value (W1), the untouched part (j >= i) still holds the old value (R3). n == old(v).len()
    may be added but is not needed.
H3. invariant v.len() == n,
        forall|j: int| 0 <= j < i ==> v[j] == if old(v)[j] > hi { hi } else { old(v)[j] },
        forall|j: int| i <= j < n ==> v[j] == old(v)[j],
*/
