// E037 | Floor division of signed ints | 2-3 min | exec vs spec division
// GOAL
//   Compute floor(x / 2) for an i64. The spec uses mathematical division.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · half_floor
  1. Find where exec x / 2 (rounds toward zero) already equals the spec's x / 2 (rounds down):
     for x >= 0 (R1), and for even x, an exact division, whatever the sign (R2). Test evenness
     in exec code with x % 2, which is 0 for exactly the same x as the spec's x % 2.       R1 R2
  2. Return x / 2 there.                                                                      R1
  3. Otherwise x is negative and odd, and exec x / 2 is one above the floor: correct it by
     one. This cannot overflow: x / 2 is far above i64::MIN.                                  R1
  4. No proof lines: the verifier knows both meanings of / and % by a literal by itself.
  Checkpoints. Returning x / 2 alone: "postcondition not satisfied" on the ensures. Without the
  evenness test (correcting every negative x), or without the x >= 0 test (correcting every
  odd x): the same error.
*/
// BEGIN SPEC
fn half_floor(x: i64) -> (r: i64)
    ensures r == x / 2,
// END SPEC
{
    if x >= 0 || x % 2 == 0 {
        x / 2
    } else {
        x / 2 - 1
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Try x = -7: exec -7 / 2 rounds toward zero (R1), the spec's -7 / 2 rounds down. What does
    each side give?
H2. Exec x / 2 is right when x >= 0 (R1) or when x is even (R2), and one too large for negative
    odd x. Test evenness with exec x % 2 == 0: for negative odd x, exec x % 2 is -1, not 1 (R2).
H3. if x >= 0 || x % 2 == 0 { x / 2 } else { x / 2 - 1 }
*/
