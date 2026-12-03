// E012 | Last element | 1-2 min | Vec, v.len(), v[i], v@ view
// GOAL
//   Return the last element of a non-empty Vec.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · last
  1. The index of the last element, computed from v.len() in exec code. That is a usize
     subtraction, checked for underflow; the `requires` puts the fact that covers it in the
     context.                                                                                R2
  2. Read v at that index: the exec index needs the index below v.len(), and the value it
     gives is v@ at that index, which is what the ensures names.                             R1
  Checkpoints. Returning 0 (the stub), or indexing at 0: "postcondition not satisfied" on the
  ensures. Indexing at v.len(): "precondition not satisfied" on the index, plus the
  postcondition error. Subtracting 2 instead of 1: "possible arithmetic underflow/overflow" on
  the subtraction, plus the postcondition error.
*/
// BEGIN SPEC
fn last(v: &Vec<i64>) -> (r: i64)
    requires v.len() > 0,
    ensures r == v@[v@.len() - 1],
// END SPEC
{
    v[v.len() - 1]
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The last element sits at the last index. Which exec construct reads one element of a Vec (R1)?
H2. Compute the last index from v.len() (R2): a usize subtraction, safe because the `requires`
    says v.len() > 0. Then index v there (R1): the index is below v.len(), and the value read is
    v@ at that index, which is what the ensures asks for.
H3. The body is the one expression v[v.len() - 1].
*/
