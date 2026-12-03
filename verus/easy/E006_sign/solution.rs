// E006 | Sign | 1-2 min | match, guards, ==>
// GOAL
//   Return 1, 0 or -1 according to the sign of x, using a match.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · sign
  1. One match on x, arms tried top to bottom (R1): a literal arm for 0, a guarded arm
     `y if y > 0` for the positive values, and a wildcard arm `_` last, which then knows x < 0
     (Verus rejects a guard on the last arm). Each arm returns its i8 value.                   R1
  2. Nothing else: each postcondition is an implication (R2), so in each arm only the clause
     whose left side holds there has to be shown; the other two hold because their left side
     is false.                                                                                 R2
  Checkpoints. Without the guarded arm: "postcondition not satisfied" on x > 0 ==> r == 1,
  with r == 1 marked ✘. Without the literal arm: the same on x == 0 ==> r == 0.
*/
// BEGIN SPEC
fn sign(x: i64) -> (r: i8)
    ensures
        x > 0 ==> r == 1,
        x == 0 ==> r == 0,
        x < 0 ==> r == -1,
// END SPEC
{
    match x {
        0 => 0,
        y if y > 0 => 1,
        _ => -1,
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three cases, three arms of one match (R1); the ensures clauses are implications, one per
    case (R2).
H2. Order the arms literal, guarded, wildcard: the wildcard arm knows every earlier arm failed,
    so there x != 0 and !(x > 0) (R1). The guard cannot go on the last arm.
H3. match x { 0 => 0, y if y > 0 => 1, _ => … }: the last arm is the case x < 0.
*/
