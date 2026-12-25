// E054 | Middle of a slice | 1 min | slices &[T], sub-slices &s[a..b]
// GOAL
//   s: &[u64] is a slice: a borrowed run of u64 values, with s@ its Seq view. Return the part of
//   s without its first and last element, as a piece of s itself (no copy, no loop):
//   r@ == s@.subrange(1, s@.len() - 1), where q.subrange(a, b) is the elements of q at indices
//   a <= i < b.
//   The check does not see where the piece lies, only its elements: on [1, 1, 3] the piece &s[0..1]
//   has the right view too, although it is not the middle of s.
//
// GUIDE
//   Entry R1: the one construct, as an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · interior
  1. One expression: the sub-slice of s from index 1 up to, not including, index s.len() - 1.
     Its view is exactly the subrange the ensures names, and `requires` gives the bounds it
     needs (and keeps the exec `s.len() - 1` from underflowing).                              R1
  Checkpoints. Returning s itself (the stub): "postcondition not satisfied" on the ensures.
  Bounds off by one (`1..s.len()`, or `0..s.len() - 1`): the same error.
*/
// BEGIN SPEC
fn interior(s: &[u64]) -> (r: &[u64])
    requires s.len() >= 2,
    ensures r@ == s@.subrange(1, s@.len() - 1),
// END SPEC
{
    &s[1..s.len() - 1]
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The result borrows from s, so there is no Vec to build: which expression gives a piece of a
    slice (R1)?
H2. `&s[a..b]` has the view s@.subrange(a, b), and needs a <= b <= s.len() (R1). Here a is 1 and
    b drops the last index.
H3. The body is the one expression &s[1..s.len() - 1].
*/
