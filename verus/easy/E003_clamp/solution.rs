// E003 | Clamp | 1-2 min | pub open spec fn, as int
// GOAL
//   Clamp x into [lo, hi]. The spec is written as a spec function, clamp_spec.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · clamp
  1. Read the goal: Verus unfolds clamp_spec by itself, so the goal is its body with x, lo, hi
     put in. Exec code cannot call clamp_spec (it is spec code, on int): compute the same value
     with i64 comparisons.                                                                    R1
  2. One branch per case of clamp_spec, as in R1, each giving lo, hi or x. R1 uses an early
     `return`; here an if / else if / else expression is the function's value.                R1
  (`open`, in the spec, lets code outside this module see clamp_spec's body: R2. The exercise
  is in one module, so it does not depend on it.)
  Checkpoints. Without the `x < lo` case (only `if x > hi { hi } else { x }`), or without the
  `x > hi` case: "postcondition not satisfied" on the ensures clause. Testing `x > hi` before
  `x < lo` also verifies: `requires lo <= hi` means at most one of the two tests holds.
*/
// BEGIN SPEC
pub open spec fn clamp_spec(x: int, lo: int, hi: int) -> int {
    if x < lo { lo } else if x > hi { hi } else { x }
}

fn clamp(x: i64, lo: i64, hi: i64) -> (r: i64)
    requires lo <= hi,
    ensures r == clamp_spec(x as int, lo as int, hi as int),
// END SPEC
{
    if x < lo { lo } else if x > hi { hi } else { x }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Verus unfolds clamp_spec by itself (R1): you only need to compute the same value in exec code.
H2. As in R1, one branch per case of clamp_spec; here an if / else-if / else expression on the
    i64 values, in the order clamp_spec tests them.
H3. if x < lo { lo } else if x > hi { hi } else { x }
*/
