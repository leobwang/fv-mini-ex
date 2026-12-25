// E092 | Loop over v.iter() with its ghost index | 2-3 min | for x in it: v.iter(), it.index@, *x, invariant through the ghost index
// GOAL
//   Return whether every element of v is strictly below k (E013's task), but loop with
//   `for x in it: v.iter()`: x is a reference to the current element, it names the iterator, and
//   it.index@ is the ghost position of x in v. State the invariant through it.index@, not an
//   exec index. (An index loop also verifies; this exercise is about the iterator form.)
//   E066 is the same loop over a Vec<u8>: if you have solved it, this one is optional practice.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · all_below
  1. One loop over the elements: for x in it: v.iter(). In the body x is &u64 and
     *x == v@[it.index@] is known by itself.                                                  R1
  2. Invariant: the elements scanned so far are all below k. Its shape is E013's "scanned so
     far" forall with the bound i replaced by the ghost position:
     forall|j: int| 0 <= j < it.index@ ==> …                                                   R2
  3. In the body: if *x is not below k, return false right there.                              R3
  4. After the loop the invariant holds at it.index@ == v.len(), which is the forall: return
     true.
  Checkpoints. Without the invariant: "postcondition not satisfied" at the final `true`, with
  ✘ on `old(v).view().index(i) < old(k)` in the tree. Without the early return (an empty
  `if`): "invariant not satisfied at end of loop body".
*/
// BEGIN SPEC
fn all_below(v: &Vec<u64>, k: u64) -> (b: bool)
    ensures
        b <==> forall|i: int| 0 <= i < v.len() ==> v[i] < k,
// END SPEC
{
    for x in it: v.iter()
        invariant
            forall|j: int| 0 <= j < it.index@ ==> v[j] < k,
    {
        if *x >= k {
            return false;
        }
    }
    true
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Scan with `for x in it: v.iter()` (R1) and leave with `return false` at the first element
    that is not below k (R3).
H2. The invariant is R2's "scanned so far is fine" forall over the half-open range
    0 <= j < it.index@. At `return false` the verifier sees *x == v@[it.index@] >= k by itself;
    after the loop the invariant at it.index@ == v.len() gives `true`.
H3. invariant forall|j: int| 0 <= j < it.index@ ==> v[j] < k,
    body: if *x >= k { return false; }
*/
