// E027 | Make the trigger fire | 1-3 min | #[trigger], trigger terms
// GOAL
//   Prove s[0] + s[1] > 0 from a quantified precondition whose trigger is is_pos(s[i]).
//   A forall in the context is used only at terms that match its trigger: the goal's terms
//   s[0], s[1] do not, so its instances (the body with i replaced by one index k) have to be
//   brought in by hand.
//
// GUIDE
//   Entries R1–R1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · sum_two
  1. The goal mentions s[0] and s[1], but no term of the trigger's shape, so the quantified
     `requires` is never used. Write a term of the trigger's shape at index 0 (in an assert):
     that fires the instance at index 0, which gives s[0] > 0.                                  R1
  2. The same at index 1: one term fires one instance, so index 0 says nothing about index 1.  R1
  3. Then the goal is linear arithmetic over s[0] > 0 and s[1] > 0: nothing more to add.
  Checkpoints. Without the step at index 0, or without the step at index 1, or without both:
  "postcondition not satisfied" on the ensures.
*/
// BEGIN SPEC
spec fn is_pos(x: int) -> bool {
    x > 0
}

proof fn sum_two(s: Seq<int>)
    requires
        s.len() >= 2,
        forall|i: int| 0 <= i < s.len() ==> #[trigger] is_pos(s[i]),
    ensures s[0] + s[1] > 0,
// END SPEC
{
    assert(is_pos(s[0]));
    assert(is_pos(s[1]));
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The goal mentions s[0] and s[1], but never a term is_pos(s[k]) that matches the trigger (R1).
H2. Each term of the trigger's shape, written in an assert, fires one instance of the quantified
    requires (R1). You need two instances, one per index.
H3. assert(is_pos(s[0])); gives s[0] > 0. The second line is the same at index 1.
*/
