// E085 | Split a slice into halves | 1-2 min | split_at, open ranges &s[..m] and &s[m..], tuple result, Seq concatenation +
// GOAL
//   s: &[u64] is a slice with Seq view s@. Return a pair r of two pieces of s itself (no copy,
//   no loop): the first half r.0 and the second half r.1. Together they are all of s, in order:
//   r.0@ + r.1@ == s@, where a + b is the sequence a followed by b. The first half has
//   s.len() / 2 elements (rounded down), so for an odd length the second half is the longer one.
//   The check does not see where the pieces lie, only their elements: on [1, 1] the pair
//   (&s[..1], &s[..1]) has the right views too.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · halves
  1. The cut point m: the length the first half must have, s.len() / 2. It is at most
     s.len(), which is the bound every cut needs.
  2. Cut s at m into two pieces that borrow from s: one call s.split_at(m) (R1), or the pair
     of open ranges (&s[..m], &s[m..]) (R2). Either way the pieces have the views
     s@.subrange(0, m) and s@.subrange(m, s.len()).
  3. Nothing to prove by hand: two adjacent subranges concatenate back to the whole sequence
     (R3), and an `==` between two Seqs written in an ensures is compared element by element.
  Checkpoints. Without step 2 (returning (s, s), the stub): "postcondition not satisfied" on
  both clauses. The halves swapped ((&s[m..], &s[..m])): the same two errors, since + keeps
  the order. The cut rounded up (m = (s.len() + 1) / 2): "possible arithmetic
  underflow/overflow" on s.len() + 1, and "postcondition not satisfied" on the length clause.
*/
// BEGIN SPEC
fn halves(s: &[u64]) -> (r: (&[u64], &[u64]))
    ensures
        r.0@ + r.1@ == s@,
        r.0.len() == s.len() / 2,
// END SPEC
{
    s.split_at(s.len() / 2)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both halves borrow from s, so there is nothing to build: which call cuts a slice in two
    (R1)? Where must it cut, given the second ensures?
H2. Cut at m = s.len() / 2 with s.split_at(m) (R1) or with (&s[..m], &s[m..]) (R2). The
    concatenation of the two pieces is s@ by itself (R3).
H3. The body is the one expression s.split_at(s.len() / 2).
*/
