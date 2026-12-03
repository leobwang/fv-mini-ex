// M005 | Reverse is an involution | 15-20 min | recursive Seq spec, helper lemma, induction
// GOAL
//   rev is defined by peeling off the last element. Prove rev(rev(s)) == s.
//   You will need a helper lemma about rev of a sequence with a new FIRST element.
// BANNED: rlimit
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_rev_rev
  1. Invent a helper lemma, outside the spec block: what rev does to a sequence with a NEW FIRST
     element, seq![x] + t, in terms of rev(t). Make x and t free parameters, so the helper can
     call itself on t.drop_last() (the exact statement is in H3).                               W1
  2. Prove the helper by induction on t.len(): `decreases t.len()`, and for nonempty t a call
     on t.drop_last() (R1). Two sequence facts close the two cases, each as an `=~=` assert:
       t empty:     seq![x].drop_last() is t                                                   R3
       t nonempty:  (seq![x] + t).drop_last() is seq![x] + t.drop_last()                       R2
  3. lemma_rev_rev is an induction on s.len(): add `decreases s.len(),` after END SPEC, and for
     nonempty s call lemma_rev_rev(s.drop_last()).                                              R1
  4. For nonempty s, rev(s) unfolds to seq![s.last()] + rev(s.drop_last()): a sequence with a new
     first element. Call the helper at x = s.last(), t = rev(s.drop_last()).                    W2
     The last link, s.drop_last().push(s.last()) == s, the verifier sees by itself.
  Checkpoints. Without a `decreases`: "recursive function must have a decreases clause" on that
  lemma. Without the helper's recursive call, or without either sequence fact of step 2:
  "postcondition not satisfied" on the helper's ensures. Without the recursive call of step 3, or
  without the helper call of step 4: "postcondition not satisfied" on rev(rev(s)) == s.
*/
// BEGIN SPEC
spec fn rev(s: Seq<int>) -> Seq<int>
    decreases s.len(),
{
    if s.len() == 0 { s } else { seq![s.last()] + rev(s.drop_last()) }
}

proof fn lemma_rev_rev(s: Seq<int>)
    ensures rev(rev(s)) == s,
// END SPEC
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_rev_rev(s.drop_last());
        lemma_rev_cons(s.last(), rev(s.drop_last()));
    }
}

proof fn lemma_rev_cons(x: int, t: Seq<int>)
    ensures rev(seq![x] + t) == rev(t).push(x),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(seq![x].drop_last() =~= t);
    } else {
        lemma_rev_cons(x, t.drop_last());
        assert((seq![x] + t).drop_last() =~= seq![x] + t.drop_last());
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. rev(rev(s)) for nonempty s is rev(seq![s.last()] + rev(s.drop_last())): rev of a sequence
    with a new first element. State what rev does to such a sequence as its own lemma (W1, W2).
H2. Helper: rev(seq![x] + t) in terms of rev(t) and x, by induction on t.len() (R1), closed by
    R3 when t is empty and by R2 when it is not, as W1 does for total. Main lemma: induction on
    s.len() (R1): the call on s.drop_last(), then the helper at x = s.last(),
    t = rev(s.drop_last()) (W2).
H3. proof fn lemma_rev_cons(x: int, t: Seq<int>)
        ensures rev(seq![x] + t) == rev(t).push(x), decreases t.len(),
    its step:  lemma_rev_cons(x, t.drop_last());
               assert((seq![x] + t).drop_last() =~= seq![x] + t.drop_last());
    Main step: lemma_rev_rev(s.drop_last()); lemma_rev_cons(s.last(), rev(s.drop_last()));
*/
