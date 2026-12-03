// M048 | Insert into sorted Vec | 15-20 min | sorted + multiset, Vec::insert, index shifting
// GOAL
//   Insert x into a sorted Vec so that it stays sorted. The new contents must be the old
//   multiset plus x.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · insert_sorted
  Find the position first (one loop), then insert once.
  1. Make vstd's multiset facts known: broadcast use vstd::seq_lib::group_to_multiset_ensures;  R1
  2. A position i: usize (start 0) and one loop: while i < v.len() && v[i] <= x, with            R5
     decreases v.len() - i. The right side of && runs only when i < v.len(), so v[i] is safe.
  3. Invariants:
       i <= v.len()                          i stays a valid position after the loop: it is     R5
                                             insert's precondition                              R2
       everything scanned is <= x:  forall|k: int| 0 <= k < i ==> …                            R5
     After the loop the negated guard is known: i == v.len() or v[i] > x. With sorted(v@),
     every entry from i on is > x (the verifier finds this by itself; to see it, snapshot
     let ghost s = v@; and assert it).
  4. Insert once: v.insert(i, x);                                                             R2
  5. Sortedness of the result: below i the old entries (<= x), at i x itself, above i the old
     entries shifted up by one (> x) (R3). The verifier combines these for every pair by itself,
     so the reference proof ends with the insert; only if it does not, prove the pairs with
     assert forall|a: int, b: int| … (R4).
  Checkpoints. Without the invariant i <= v.len(): "precondition not satisfied" on
  v.insert(i, x) (a postcondition fails with it). Without the scanned-part invariant:
  "postcondition not satisfied" on sorted(final(v)@). Without the R1 line: "postcondition not
  satisfied" on the multiset clause ("datatype is opaque here" in the tree). Without decreases:
  "loop must have a decreases clause".
*/
// BEGIN SPEC
spec fn sorted(s: Seq<u64>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] <= s[j]
}

fn insert_sorted(v: &mut Vec<u64>, x: u64)
    requires sorted(v@),
    ensures
        sorted(final(v)@),
        final(v)@.to_multiset() == old(v)@.to_multiset().insert(x),
// END SPEC
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    let mut i: usize = 0;
    while i < v.len() && v[i] <= x
        invariant
            i <= v.len(),
            forall|k: int| 0 <= k < i ==> v[k] <= x,
        decreases v.len() - i,
    {
        i += 1;
    }
    v.insert(i, x);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Scan i forward while v[i] <= x (R5, like W1's scan for zeros); then everything before i is
    <= x and, by sortedness, everything from i on is > x. Insert at i (R2), once.
H2. The multiset part comes from the to_multiset broadcast group (R1). The loop needs two
    invariants: i <= v.len() (R5; it is insert's precondition, R2) and "every scanned entry is
    <= x". Sortedness of the result then follows from the index shift of insert (R3), and the
    verifier finds it by itself; only if it does not, prove it pair by pair with assert forall (R4).
H3. loop: while i < v.len() && v[i] <= x
          invariant i <= v.len(), forall|k: int| 0 <= k < i ==> v[k] <= x
          decreases v.len() - i
    then v.insert(i, x); and nothing more. Fallback (not needed by the reference proof), with
    let ghost s = v@;  before the insert:
    assert forall|a: int, b: int| 0 <= a < b < v.len() implies v[a] <= v[b] by { assert(v@ == s.insert(i as int, x)); }
*/
