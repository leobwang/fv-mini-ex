// H004 | Sum is permutation-invariant | 45-75 min | to_multiset, group_to_multiset_ensures, trigger terms, choose, Seq::remove, induction on one Seq, =~=, milestones
// GOAL
//   sum(s) adds the integers of s, peeling off the LAST element. s.to_multiset() is the multiset
//   (bag) of s: each value with the number of times it occurs, order forgotten. Two sequences with
//   the same multiset are permutations of each other. Prove that a permutation has the same sum
//   (lemma_sum_perm), then the corollary that reversing keeps the sum (lemma_sum_reverse). vstd
//   proves a general fold version; its two lemmas are banned, so the induction is yours.
// BANNED: lemma_fold_left_permutation, lemma_fold_right_permutation, rlimit
//
// GUIDE
//   Entries R1–R8 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two lemmas below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_sum_perm
  Induct on s alone: peel off its last element x, find a copy of x in t at some index j, and
  recurse on (s.drop_last(), t.remove(j)); t.remove(j) is t without its element at index j.
  The milestones below the spec are the three facts that step needs; prove them first
  (bottom-up).
  1. lemma_sum_concat (M004's lemma; the guide's lemma_count_concat is the same proof for
     count): `decreases b.len(),`; if b is non-empty, call it on (a, b.drop_last()) and
     assert((a + b).drop_last() =~= a + b.drop_last()) so that sum(a + b) unfolds onto
     the recursive call's sum. The empty case needs nothing.                            M004
  2. lemma_sum_remove: split t around j as l + seq![t[j]] + r with one `=~=` (R5), call
     lemma_sum_concat three times (W1), and unfold sum on the one-element sequence (R6).   W1
  3. lemma_remove_multiset: `broadcast use` the multiset facts (R1), then show that s is
     s.drop_last() with s.last() pushed (R4); the push and remove facts then fire.          W2
  4. lemma_sum_perm, after `// END SPEC`, before `{`: decreases on the length of s only.
     The recursive call's second argument is t.remove(j): any value is allowed there.       R7
  5. In the body: `broadcast use` the multiset facts.                                       R1
  6. s empty: then t is empty too. The fact "len of a multiset == len of the sequence" fires
     only on a term t.to_multiset().len(): assert that it is 0.                              R2
  7. s not empty, x = s.last(): assert that x's count in s's multiset is > 0. That term
     fires "contains <==> count > 0", for s and (the multisets being equal) for t.          R2
  8. Name the index: j = choose|j: int| … with the range 0 <= j < t.len() in its condition. R3
  9. Call lemma_remove_multiset(s, t, j), the induction hypothesis on (s.drop_last(),
     t.remove(j)), and lemma_sum_remove(t, j).                                              R7
  Checkpoints. Several errors at once: the default `./check verus H004` prints the last
  25 lines and only the message and location of each earlier error; `./check -v verus H004`
  prints all.
  Without the `decreases` line: "recursive function must have a decreases clause" (nothing
  is verified). Without the `broadcast use`: "assertion failed" on both asserts,
  "precondition not satisfied" on the lemma_remove_multiset call. Without the base-case
  assert of step 6: "postcondition not satisfied" on sum(s) == sum(t). Without the assert of
  step 7, or with the range dropped from the choose condition: "precondition not satisfied"
  on the lemma_remove_multiset and lemma_sum_remove calls (0 <= j < t.len() is unknown).
  Without the lemma_remove_multiset call: "precondition not satisfied" on the recursive
  call. Without the recursive call or the lemma_sum_remove call: "postcondition not
  satisfied". In lemma_sum_concat, without the recursive call or the `=~=` assert:
  "postcondition not satisfied" there. In lemma_sum_remove, without the `=~=` split, any
  concat call or the R6 assert: "postcondition not satisfied" there. In
  lemma_remove_multiset, without the `broadcast use` or the R4 assert: "postcondition not
  satisfied" there.
*/
// BEGIN SPEC
spec fn sum(s: Seq<int>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum(s.drop_last()) + s.last() }
}

proof fn lemma_sum_perm(s: Seq<int>, t: Seq<int>)
    requires
        s.to_multiset() == t.to_multiset(),
    ensures
        sum(s) == sum(t),
// END SPEC
    decreases s.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    if s.len() == 0 {
        // WHY: len(multiset) == len(sequence) fires only on the term t.to_multiset().len().
        assert(t.to_multiset().len() == 0);
    } else {
        let x = s.last();
        // WHY: this term fires `contains <==> count > 0` for s and, the multisets being equal, for t.
        assert(s.to_multiset().count(x) > 0);
        let j = choose|j: int| 0 <= j < t.len() && t[j] == x;
        lemma_remove_multiset(s, t, j);
        lemma_sum_perm(s.drop_last(), t.remove(j));
        lemma_sum_remove(t, j);
    }
}


/* SKELETON · lemma_sum_reverse
  1. vstd's s.lemma_reverse_to_multiset() gives s.reverse() the same multiset as s.         R8
  2. That is lemma_sum_perm's `requires` for (s.reverse(), s): call it.
  Checkpoints. Without step 1: "precondition not satisfied" on the lemma_sum_perm call.
  Without step 2: "postcondition not satisfied" on sum(s.reverse()) == sum(s).
*/
// BEGIN SPEC
proof fn lemma_sum_reverse(s: Seq<int>)
    ensures
        sum(s.reverse()) == sum(s),
// END SPEC
{
    s.lemma_reverse_to_multiset();
    lemma_sum_perm(s.reverse(), s);
}


// MILESTONE (optional: change or delete)
proof fn lemma_sum_concat(a: Seq<int>, b: Seq<int>)
    ensures
        sum(a + b) == sum(a) + sum(b),
    decreases b.len(),
{
    if b.len() > 0 {
        lemma_sum_concat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}


// MILESTONE (optional: change or delete)
proof fn lemma_sum_remove(t: Seq<int>, j: int)
    requires
        0 <= j < t.len(),
    ensures
        sum(t) == sum(t.remove(j)) + t[j],
{
    let l = t.subrange(0, j);
    let r = t.subrange(j + 1, t.len() as int);
    assert(t =~= l + seq![t[j]] + r);
    lemma_sum_concat(l + seq![t[j]], r);
    lemma_sum_concat(l, seq![t[j]]);
    lemma_sum_concat(l, r);
    // WHY: fuel 1 unfolds sum(seq![v]) once; the inner sum on the empty drop_last needs its own term.
    assert(sum(seq![t[j]].drop_last()) == 0);
}


// MILESTONE (optional: change or delete)
proof fn lemma_remove_multiset(s: Seq<int>, t: Seq<int>, j: int)
    requires
        s.len() > 0,
        s.to_multiset() == t.to_multiset(),
        0 <= j < t.len(),
        t[j] == s.last(),
    ensures
        s.drop_last().to_multiset() == t.remove(j).to_multiset(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    // WHY: the push fact's trigger is s.drop_last().push(s.last()).to_multiset(); this links it to s.
    assert(s =~= s.drop_last().push(s.last()));
}


} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Induct on s only (R7): take x = s.last(), find x somewhere in t, delete it there
    (t.remove(j)), and apply the induction hypothesis to the two shorter sequences. The
    milestones are the facts about sum and multisets that step needs.
H2. Multiset facts come from `broadcast use vstd::seq_lib::group_to_multiset_ensures;` (R1), and
    each fires only on its trigger term, so assert the term you need (R2): the count of x in s's
    multiset is > 0, or the base case's t.to_multiset().len() == 0. Then choose j (R3).
    lemma_sum_remove is W1 after an R5 split; lemma_remove_multiset is W2's shape after R4.
    lemma_sum_reverse: R8 plus one call.
H3. The key lines. In lemma_sum_perm, with x = s.last():
      decreases s.len(),
      let j = choose|j: int| 0 <= j < t.len() && t[j] == x;
      lemma_sum_perm(s.drop_last(), t.remove(j));
    In lemma_sum_remove, with l = t.subrange(0, j) and r = t.subrange(j + 1, t.len() as int):
      assert(t =~= l + seq![t[j]] + r);
    then lemma_sum_concat on the pairs (l + seq![t[j]], r), (l, seq![t[j]]) and (l, r).
*/
