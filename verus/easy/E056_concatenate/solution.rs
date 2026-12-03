// E056 | Concatenate | 1 min | Vec clone, extend_from_slice
// GOAL
//   Return a new Vec r holding the elements of a followed by those of b: r@ == a@ + b@, where
//   v@ is the Seq view of a Vec or slice and + joins two Seqs. No loop: copy a with clone, then
//   append all of b in one library call.
// BANNED: while, for, loop
//
// GUIDE
//   Entry R1: the one new construct, an experiment (toggle its step, see the error it fixes).
//   W1–W2 (optional) use it with three more bulk operations.
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · concat
  1. A mutable copy of a: let mut r = a.clone(); (now r@ == a@).                               R1
  2. Append all of b to it: r.extend_from_slice(b); (now r@ == a@ + b@). Return r.             R1
  Checkpoints. Without step 2: "postcondition not satisfied" on the ensures. Starting from
  Vec::new() instead of the copy in step 1: the same error.
*/
// BEGIN SPEC
fn concat(a: &Vec<u64>, b: &[u64]) -> (r: Vec<u64>)
    ensures r@ == a@ + b@,
// END SPEC
{
    let mut r = a.clone();
    r.extend_from_slice(b);
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Loops are banned: vstd gives Vec's bulk operations specs in terms of the view (R1).
H2. clone gives a Vec whose view is a@; extend_from_slice(b) turns a view w@ into w@ + b@ (R1).
H3. let mut r = a.clone(); then one extend_from_slice call on r, and return r.
*/
