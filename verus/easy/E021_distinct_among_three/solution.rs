// E021 | Distinct among three | 1-3 min | Set, set![], len
// GOAL
//   Return how many distinct values are among a, b, c: the size of the set literal set![a, b, c].
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · distinct3
  1. The answer is 1, 2 or 3. The size of set![a, b, c] is known once the verifier knows which
     of a, b, c are equal: no lemma, no assert.                                               R1
  2. One if / else if / else expression, one case per answer, so that each branch's condition
     (and the negation of the earlier ones) tells R1 which elements coincide:                R2
       first branch     all three equal (a condition with &&)                          -> 1  R3
       else-if branch   some pair equal (a condition with ||; not all three, from R2)  -> 2  R3
       else             no pair equal                                                  -> 3
  Checkpoints. Without the all-equal branch (only the pair test and the else): "postcondition
  not satisfied" on the ensures. With one of the three pairs left out of the || test: the same
  error. With the pair test before the all-equal test: the same error.
*/
// BEGIN SPEC
fn distinct3(a: u64, b: u64, c: u64) -> (r: u64)
    ensures r == set![a, b, c].len(),
// END SPEC
{
    if a == b && b == c {
        1
    } else if a == b || b == c || a == c {
        2
    } else {
        3
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three possible answers: 1, 2 or 3. The verifier counts set![a, b, c] by itself once it knows
    which elements are equal (R1); your branches have to tell it.
H2. Test "all equal" first (R3's &&), then "some pair equal" (R3's ||): that branch also knows
    not all three are equal (R2), so exactly two values are distinct. The else knows no pair is
    equal.
H3. The two tests, in this order: a == b && b == c (answer 1), then a == b || b == c || a == c
    (answer 2); the else answers 3.
*/
