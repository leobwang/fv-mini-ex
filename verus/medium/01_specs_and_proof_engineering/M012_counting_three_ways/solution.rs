// M012 | Counting three ways | 10-15 min | induction on Seq, vstd lemmas as methods, broadcast use, =~= to rebuild a push, transport through the multiset
// GOAL
//   count(s, x) is the number of times the integer x occurs in the sequence s (E078's definition:
//   it peels off the last element). vstd counts in two other ways. s.filter(p) keeps the elements
//   y of s with p(y), in order, so s.filter(|y: int| y == x).len() counts x. s.to_multiset() is
//   the multiset (bag) of s's elements, and its .count(x) is the number of copies of x in it.
//   Prove that count agrees with both. Then prove that s.reverse() (s back to front) has the same
//   count as s. An induction is awkward there, since count peels the last element of s.reverse(),
//   which is the first element of s. The multiset view makes it unnecessary: vstd knows that
//   reversing does not change the multiset.
// BANNED: rlimit, reveal, reveal_with_fuel
//
// GUIDE
//   Entries R1–R4 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The three lemmas below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn count(s: Seq<int>, x: int) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { count(s.drop_last(), x) + if s.last() == x { 1nat } else { 0nat } }
}
// END SPEC

/* SKELETON · lemma_count_filter
  An induction on s that peels the last element, as count does.
  1. After END SPEC, before `{`: decreases s.len(), — the recursive call below needs it.
  2. s.len() == 0: nothing to write (vstd's default lemmas say a filter is no longer than the
     sequence, so an empty filter has length <= 0, hence 0).
  3. s.len() > 0: write t for s.drop_last(). The call lemma_count_filter(t, x) is the induction
     hypothesis: count(t, x) == t.filter(…).len().                                             W1
  4. count(s, x) unfolds to count(t, x) + …, but s.filter(…) does not unfold by itself (filter
     is opaque, and reveal is banned here). vstd's lemma_filter_push says what filter does to
     t.push(e). It is a method: call it on t, with e = s.last() and the closure written exactly
     as in the ensures.                                                                        R1
  5. That fact is about t.push(s.last()), not about s: identify the two with one =~= assert.   R3
  Checkpoints. Without step 1: "recursive function must have a decreases clause" (nothing is
  verified). Without step 3, 4 or 5: "postcondition not satisfied" on the ensures. With the
  closure written |y: int| x == y in step 4: the same error (a different closure is a different
  function to the verifier).
*/
// BEGIN SPEC
proof fn lemma_count_filter(s: Seq<int>, x: int)
    ensures count(s, x) == s.filter(|y: int| y == x).len(),
// END SPEC
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_filter(s.drop_last(), x);
        // WHY: the closure must be the ensures' closure; |y: int| x == y is another function.
        s.drop_last().lemma_filter_push(s.last(), |y: int| y == x);
        // WHY: lemma_filter_push speaks of s.drop_last().push(s.last()); this makes it about s.
        assert(s.drop_last().push(s.last()) =~= s);
    }
}

/* SKELETON · lemma_count_multiset
  The same induction, with the multiset in place of the filter.
  1. After END SPEC, before `{`: decreases s.len(),
  2. At the top of the body, switch on vstd's to_multiset lemma group (E031). Among others it
     says t.push(e).to_multiset() == t.to_multiset().insert(e).                                R2
  3. s.len() > 0: the induction hypothesis at s.drop_last(), then the =~= assert of step 5
     above, so that the push fact applies to s.                                                R3
  Checkpoints. Without step 2, without the call, or without the =~= assert: "postcondition not
  satisfied" on the ensures.
*/
// BEGIN SPEC
proof fn lemma_count_multiset(s: Seq<int>, x: int)
    ensures count(s, x) == s.to_multiset().count(x),
// END SPEC
    decreases s.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    if s.len() > 0 {
        lemma_count_multiset(s.drop_last(), x);
        assert(s.drop_last().push(s.last()) =~= s);
    }
}

/* SKELETON · lemma_count_reverse
  No induction: transport the fact through the multiset view.
  1. lemma_count_multiset at s and at s.reverse(): each count equals its multiset count.       W2
  2. vstd's lemma_reverse_to_multiset, a method on s: the two multisets are equal.             R4
  Checkpoints. Without any one of the three calls: "postcondition not satisfied" on the ensures.
*/
// BEGIN SPEC
proof fn lemma_count_reverse(s: Seq<int>, x: int)
    ensures count(s.reverse(), x) == count(s, x),
// END SPEC
{
    // WHY: an induction on s would meet count(s.reverse()) peeling s's FIRST element; the
    // multiset view sidesteps that.
    lemma_count_multiset(s, x);
    lemma_count_multiset(s.reverse(), x);
    s.lemma_reverse_to_multiset();
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. vstd states its filter and multiset facts for a sequence built by push, t.push(e), and count
    peels the last element: the first two lemmas are inductions on s.len() that call themselves at
    s.drop_last() and then see s as s.drop_last().push(s.last()) (R3). The third needs no
    induction: compare both counts with the multisets (W2).
H2. lemma_count_filter: the induction hypothesis, then vstd's lemma_filter_push called on
    s.drop_last() (R1), then the =~= assert (W1 has the same shape on total). lemma_count_multiset:
    `broadcast use vstd::seq_lib::group_to_multiset_ensures;` (R2), the hypothesis, the assert.
    lemma_count_reverse: lemma_count_multiset twice and s.lemma_reverse_to_multiset() (R4).
H3. Both inductions: decreases s.len(), then
      if s.len() > 0 {
          lemma_count_filter(s.drop_last(), x);
          s.drop_last().lemma_filter_push(s.last(), |y: int| y == x);
          assert(s.drop_last().push(s.last()) =~= s);
      }
    (the multiset one: the broadcast use line first, and no lemma_filter_push call).
    Reverse: lemma_count_multiset(s, x); lemma_count_multiset(s.reverse(), x);
             s.lemma_reverse_to_multiset();
*/
