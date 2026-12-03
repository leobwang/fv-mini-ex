// E013 | All below a bound | 2-3 min | for loop, invariant, forall
// GOAL
//   Return whether every element of v is strictly below b.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · all_below
  1. One loop: for i in 0..v.len().                                                            R2
  2. Invariant: the scanned prefix v[0..i) is all below b. Its shape is the postcondition's
     forall (R1) with the bound v.len() replaced by i: forall|j: int| 0 <= j < i ==> …        R2
  3. In the body: if v[i] is not below b, return false right there.                            R3
  4. After the loop the invariant at i = v.len() is the forall: return true.
  Checkpoints. Without the invariant: "postcondition not satisfied" at the final `true`, with
  ✘ on `old(v).view().index(i) < old(b)` in the tree. Without the early return (an empty
  `if`): "invariant not satisfied at end of loop body".
*/
// BEGIN SPEC
fn all_below(v: &Vec<u64>, b: u64) -> (r: bool)
    ensures r == (forall|i: int| 0 <= i < v.len() ==> v[i] < b),
// END SPEC
{
    for i in 0..v.len()
        invariant forall|j: int| 0 <= j < i ==> v[j] < b,
    {
        if v[i] >= b {
            return false;
        }
    }
    true
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Scan left to right with a for loop (R2); stop with `return false` as soon as an element is
    too big (R3).
H2. The invariant says every index scanned so far holds a value below b: R2's "scanned so far
    is fine" forall, over the half-open range 0 <= j < i (R1). At `return false` the verifier
    sees v[i] >= b itself; after the loop the invariant at i = v.len() gives `true`.
H3. invariant forall|j: int| 0 <= j < i ==> v[j] < b,
*/
