// M004 | Sum distributes over concat | 10 min | induction on Seq, =~= in arguments
// GOAL
//   Prove sum(a + b) == sum(a) + sum(b), where a + b is the concatenation of a and b (a's
//   elements, then b's) and sum adds up a sequence by peeling off its last element.
// BANNED: rlimit
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_sum_concat
  sum peels off the LAST element, and the last element of a + b is b's (when b is not empty):
  induct on b, the right operand.
  1. Between `// END SPEC` and the body, write the termination measure: `decreases` on the
     length of b. The recursive call in step 4 needs it.                                      R1
  2. Split on whether b is empty.
  3. Base case, b empty: a + b is the same sequence as a, so sum(a + b) == sum(a), and
     sum(b) == 0. Verus finds this case by itself; saying a + b =~= a is harmless.           R2
  4. Step case: call the lemma on (a, b.drop_last()): the induction hypothesis, for a shorter b. R1
  5. sum(a + b) unfolds to sum((a + b).drop_last()) + (a + b).last(). Verus knows the last
     element is b.last(), but not that (a + b).drop_last() is the sequence the hypothesis talks
     about: one `=~=` assert between those two sequences.                                     R2
  Checkpoints. Without the `decreases` clause: "recursive function must have a decreases
  clause" (nothing else is checked). Without the recursive call, or without the step-5 assert:
  "postcondition not satisfied" on the ensures. Without the base-case assert it still verifies.
*/
// BEGIN SPEC
spec fn sum(s: Seq<int>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum(s.drop_last()) + s.last() }
}

proof fn lemma_sum_concat(a: Seq<int>, b: Seq<int>)
    ensures sum(a + b) == sum(a) + sum(b),
// END SPEC
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_sum_concat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. sum peels elements off the right end, so induct on b, the right operand (R1). The
    `decreases` clause is yours to write, after the spec block.
H2. Base case: a + b is a (Verus sees it; `=~=` makes it explicit, R2). Step: the induction
    hypothesis for (a, b.drop_last()) (R1), then one `=~=` saying what (a + b).drop_last() is (R2),
    as W1 does for map_values and W2 for a prefix.
H3. step case: lemma_sum_concat(a, b.drop_last());
               assert((a + b).drop_last() =~= a + b.drop_last());
*/
