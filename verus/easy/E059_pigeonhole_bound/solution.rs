// E059 | Pigeonhole bound | 1-2 min | Set<int>, vstd::set_lib, lemma_len_subset, set_int_range
// GOAL
//   s: Set<int> is a set of integers (every vstd Set is finite) and s.len() is its number of
//   elements. If every element of s lies in 0 .. n - 1 (the n "holes"), then s has at most n
//   elements. Prove it with one call of the library lemma lemma_len_subset, comparing s with
//   the range set set_int_range(0, n) = {0, 1, …, n - 1}. This is the counting step behind
//   "a visited set can grow only n times" termination arguments.
//
// GUIDE
//   Entries R1–R2 (one per construct) and W1, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::set_lib::{set_int_range, lemma_len_subset};

verus! {

/* SKELETON · bounded_set_len
  1. Pick the bigger set to compare s with: the range set of the holes, whose size is n
     because n >= 0.                                                                            R2
  2. One lemma call: s is a subset of that range set (the requires give this), so its length
     is at most the range set's length. The smaller set comes first.                           R1
  Checkpoints. Without the call: "postcondition not satisfied" on the ensures. With the two
  arguments swapped: "precondition not satisfied" on the call (and the postcondition again).
*/
// BEGIN SPEC
proof fn bounded_set_len(s: Set<int>, n: int)
    requires
        n >= 0,
        forall|x: int| s.contains(x) ==> 0 <= x < n,
    ensures
        s.len() <= n,
// END SPEC
{
    lemma_len_subset(s, set_int_range(0, n));
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A set inside a bigger set is no larger than it (R1). Which set of size n contains s?
H2. set_int_range(0, n) holds exactly 0 .. n - 1 and has n elements when n >= 0 (R2). s is a
    subset of it: the verifier proves that from the second requires by itself (R1).
H3. lemma_len_subset(s, set_int_range(0, n)); is the whole proof.
*/
