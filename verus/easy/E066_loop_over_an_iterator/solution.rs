// E066 | Loop over an iterator | 2-3 min | for x in it: v.iter(), ghost loop index it.index@
// GOAL
//   Return whether every element of v is strictly below k (E013's question), written as an
//   iterator loop `for x in it: v.iter()`: x is a reference to the current element, and it.index@
//   is a ghost (proof-only) count of the elements visited before x. `len` and `get` are banned
//   outside the spec, so E013's index loop `for i in 0..v.len()` is not available.
// BANNED: len, get
//
// GUIDE
//   Entry R1 (the one new construct) and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · all_below
  1. One loop: for x in it: v.iter(). In the body x: &u8 is the current element, and the
     verifier knows *x == v@[it.index@ as int].                                                R1
  2. Invariant, in terms of the ghost index: every element visited so far is below k,
       forall|j: int| 0 <= j < it.index@ ==> …     (E013's invariant, with it.index@ for i)   R1
  3. In the body: if *x is not below k, return false at once.
  4. After the loop it.index@ has reached the end of v, so the invariant is the postcondition:
     return true.
  Checkpoints. Without the invariant: "postcondition not satisfied" on the ensures, at the
  final `true`. Without the early return: "invariant not satisfied at end of loop body".
*/
// BEGIN SPEC
fn all_below(v: &Vec<u8>, k: u8) -> (r: bool)
    ensures r <==> forall|i: int| 0 <= i < v@.len() ==> v@[i] < k,
// END SPEC
{
    for x in it: v.iter()
        invariant
            forall|j: int| 0 <= j < it.index@ ==> v@[j] < k,
    {
        if *x >= k {
            return false;
        }
    }
    true
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. E013's loop, with the index i replaced by the iterator's ghost index it.index@ (R1).
H2. One invariant: the elements before it.index@ are all below k (R1, W1). In the body return
    false when *x >= k; after the loop return true.
H3. for x in it: v.iter()
        invariant forall|j: int| 0 <= j < it.index@ ==> v@[j] < k,
*/
