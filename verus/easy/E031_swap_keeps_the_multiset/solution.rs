// E031 | Swap keeps the multiset | 1-2 min | broadcast use, to_multiset
// GOAL
//   Prove that swapping two positions of a Seq keeps its multiset of elements.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · swap_multiset
  1. Background, no code: the swap is two updates, position i gets s[j], then position j gets
     s[i]. Each update puts one copy into the multiset and takes one out. Why one update's
     lemma is not enough and the whole group (R1) is needed: see R2.                         R2
  2. One line in the body: switch on vstd's to_multiset lemma group. It fires on both updates
     and also says that s holds a copy of each value an update takes out.                     R1
  Checkpoints. Without step 2 (the empty body): "postcondition not satisfied" on the ensures.
  With only the single lemma `broadcast use vstd::seq_lib::to_multiset_update;` as the body:
  the same error, since nothing then says s holds a copy of the value taken out.
*/
// BEGIN SPEC
proof fn swap_multiset(s: Seq<int>, i: int, j: int)
    requires
        0 <= i < s.len(),
        0 <= j < s.len(),
    ensures s.update(i, s[j]).update(j, s[i]).to_multiset() == s.to_multiset(),
// END SPEC
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. vstd already knows how one update changes a multiset (R2); the fact is just not switched on.
H2. One update's lemma is not enough: taking s[i] out also needs "s contains s[i]". Switch on the
    whole group group_to_multiset_ensures of vstd::seq_lib (R1); it fires on both updates.
H3. broadcast use vstd::seq_lib::group_to_multiset_ensures;   (the body's only line)
*/
