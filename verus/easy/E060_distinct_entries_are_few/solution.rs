// E060 | Distinct entries are few | 2-3 min | Seq::no_duplicates, unique_seq_to_set, Seq::to_set, lemma_len_subset, set_int_range
// GOAL
//   s is a sequence of integers with no value appearing twice (s.no_duplicates()), and every entry
//   lies in 0..n, that is 0 <= s[i] < n. Prove s.len() <= n: n slots hold at most n distinct
//   values. This is the count behind "a search that visits each node once stops".
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::set_lib::{lemma_int_range, lemma_len_subset, set_int_range};

verus! {

/* SKELETON · distinct_bounded
  1. Lengths of sequences have no size lemmas, sizes of sets do. Move from s to its set of
     values: one lemma call gives s.len() == s.to_set().len().                                 R1
  2. Nothing to write: s.to_set() is a subset of set_int_range(0, n) by itself (R2), and that
     range has size n because n >= 0 is in the requires (R4).                               R2 R4
  3. One lemma call: a subset is no larger than the set containing it.                         R3
  Checkpoints. Without step 1: "postcondition not satisfied" on the ensures. Without step 3:
  the same error.
*/
// BEGIN SPEC
proof fn distinct_bounded(s: Seq<int>, n: int)
    requires
        n >= 0,
        s.no_duplicates(),
        forall|i: int| 0 <= i < s.len() ==> 0 <= #[trigger] s[i] < n,
    ensures
        s.len() <= n,
// END SPEC
{
    s.unique_seq_to_set();
    lemma_len_subset(s.to_set(), set_int_range(0, n));
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Sets have a size lemma (R3) and sequences do not: turn s.len() into the size of s.to_set()
    first (R1).
H2. s.to_set() is a subset of set_int_range(0, n) without any step (R2), and set_int_range(0, n)
    has size n (R4). W1 in the guide is the same argument with an alphabet set in place of the
    range.
H3. s.unique_seq_to_set(); gives s.len() == s.to_set().len(). Then call lemma_len_subset with
    s.to_set() as the smaller set and set_int_range(0, n) as the larger one.
*/
