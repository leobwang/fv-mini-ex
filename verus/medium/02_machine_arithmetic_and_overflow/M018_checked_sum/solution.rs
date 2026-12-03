// M018 | Checked sum of a Vec | 15-20 min | Option, prefix-sum invariant, monotonicity lemma
// GOAL
//   Sum v in a u64, or return None if the true (mathematical) sum does not fit.
//   None must be honest: the WHOLE sum exceeds u64::MAX, not just some prefix of it.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · checked_sum
  1. A running total acc: u64 (start 0) and one loop: for i in 0..v.len(). One invariant:
       acc == sum(v@.subrange(0, i as int))     acc is the sum of the scanned part             W1
     No bound on acc is needed: the overflow test of step 3 stops the loop before any overflow.
  2. Body first: unfold sum one element on the prefix of length i + 1 (sum peels the LAST
     element, like count in the guide).                                                        R1
  3. Before adding v[i], test whether acc + v[i] would overflow, with a test that cannot itself
     overflow. When the test is false, `acc = acc + v[i]` is safe.                             R2
  4. When the test fires, return None, honestly. Known there: the prefix of length i + 1 has a
     sum above u64::MAX. The ensures needs: the WHOLE sum is above u64::MAX. The bridge is a
     helper lemma (step 6) called in a proof block just before `return None`.                  R4
  5. After the loop the invariant holds at i = v.len(): turn the full-length prefix into v@,
     then return Some(acc).                                                                    R6
  6. The helper lemma, which you write outside the spec regions: a prefix's sum is at most the
     whole sum, sum(s.subrange(0, k)) <= sum(s) for 0 <= k <= s.len() (true because elements
     are u64, so never negative). Prove it by induction on s.len() (R3, decreases s.len()):
       k == s.len(): the prefix is s itself.                                                   R6
       k < s.len():  the prefix is also a prefix of s.drop_last() (R5); the lemma at
                     s.drop_last() and sum's one-step unfolding of sum(s) finish.              R5 R3
     W2 has this two-case shape on another statement.
  Checkpoints. Without the R1 step: "invariant not satisfied at end of loop body" on the acc
  invariant, and "postcondition not satisfied" at `return None` (✘ on the None arm). Without
  the overflow test: "possible arithmetic underflow/overflow" on `acc + v[i]`; testing
  `acc + v[i] > u64::MAX` instead gives the same error on the test itself. Without the lemma
  call: "postcondition not satisfied" at `return None`, ✘ `sum(old(v).view()) > 18446744073709551615`.
  Without the R6 step after the loop: "postcondition not satisfied" at `Some(acc)`, ✘ on
  `t == sum(old(v).view())`. In the lemma, without either assert or without the recursive call:
  "postcondition not satisfied" on the lemma's ensures.
*/
// BEGIN SPEC
spec fn sum(s: Seq<u64>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum(s.drop_last()) + s.last() }
}

fn checked_sum(v: &Vec<u64>) -> (r: Option<u64>)
    ensures
        match r {
            Some(t) => t == sum(v@),
            None => sum(v@) > u64::MAX,
        },
// END SPEC
{
    let mut acc: u64 = 0;
    for i in 0..v.len()
        invariant acc == sum(v@.subrange(0, i as int)),
    {
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));
        if acc > u64::MAX - v[i] {
            proof { lemma_prefix_le(v@, i + 1); }
            return None;
        }
        acc = acc + v[i];
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);
    Some(acc)
}

proof fn lemma_prefix_le(s: Seq<u64>, k: int)
    requires 0 <= k <= s.len(),
    ensures sum(s.subrange(0, k)) <= sum(s),
    decreases s.len(),
{
    if k == s.len() {
        assert(s.subrange(0, k) =~= s);
    } else {
        assert(s.subrange(0, k) =~= s.drop_last().subrange(0, k));
        lemma_prefix_le(s.drop_last(), k);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep acc == sum of the prefix v[0..i) (W1's loop shape, with R1 to unfold sum). Before adding
    v[i], test for overflow with R2's test, which cannot overflow itself.
H2. When the test fires you know sum(v@.subrange(0, i + 1)) > u64::MAX, but the ensures wants
    sum(v@) > u64::MAX. Write a lemma "a prefix's sum is at most the whole sum" and call it in a
    proof block (R4). Prove it by induction on s.len() (R3), as W2 does: if k == s.len() the
    prefix is s (R6); otherwise it is a prefix of s.drop_last() (R5), and you recurse on that.
H3. proof fn lemma_prefix_le(s: Seq<u64>, k: int) requires 0 <= k <= s.len(),
        ensures sum(s.subrange(0, k)) <= sum(s), decreases s.len()
    loop: invariant acc == sum(v@.subrange(0, i as int)); the body starts with
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));
    and the overflow branch is
        if acc > u64::MAX - v[i] { proof { lemma_prefix_le(v@, i + 1); } return None; }
*/
