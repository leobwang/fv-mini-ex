// E087 | Multiset of a split | 2-3 min | Seq subrange and +, =~=, to_multiset, Multiset add, lemma_multiset_commutative
// GOAL
//   Cut s at position k into a front s.subrange(0, k) (positions 0..k-1) and a back
//   s.subrange(k, s.len()) (positions k..len-1). Prove that the two pieces together hold the
//   same multiset of elements as s: s.to_multiset() is the bag of s's elements (order ignored,
//   copies counted), and m.add(n) is the bag with the copies of both (counts add up).
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_split_multiset
  1. Say that s IS its front glued to its back: an `=~=` assert between s and
     front + back, so the verifier compares them element by element.                      R1
  2. Call vstd's concatenation lemma on the two pieces: the multiset of front + back is
     the add of the two pieces' multisets.                                                  R2
  Step 2 gives the ensures for front + back, and step 1 turns front + back into s.
  Checkpoints. Without step 1, or without step 2: "postcondition not satisfied" on the
  ensures. The empty body fails the same way, even with
  `broadcast use vstd::seq_lib::group_to_multiset_ensures;`: that group says nothing about +.
*/
// BEGIN SPEC
proof fn lemma_split_multiset(s: Seq<u64>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        s.subrange(0, k).to_multiset().add(s.subrange(k, s.len() as int).to_multiset()) == s.to_multiset(),
// END SPEC
{
    assert(s =~= s.subrange(0, k) + s.subrange(k, s.len() as int));
    vstd::seq_lib::lemma_multiset_commutative(s.subrange(0, k), s.subrange(k, s.len() as int));
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. vstd has a lemma for the multiset of a concatenation a + b (R2). The ensures is about the
    two pieces, not about a concatenation, so first connect s to one (R1).
H2. Two lines: assert with `=~=` that s equals the front + the back (R1), then call
    vstd::seq_lib::lemma_multiset_commutative with the front and the back (R2).
H3. assert(s =~= s.subrange(0, k) + s.subrange(k, s.len() as int));
    then lemma_multiset_commutative(…, …) on those two subranges, in that order.
*/
