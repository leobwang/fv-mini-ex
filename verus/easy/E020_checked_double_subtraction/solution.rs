// E020 | Checked double subtraction | 2-3 min | Option, is, ->
// GOAL
//   Return Some(a - b - c) if it does not underflow, None otherwise.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · checked_sub2
  1. Decide whether a - b - c stays >= 0 with exec tests only. In the ensures b + c is an int;
     the same b + c in exec code is a u64 that can overflow, so do not form it. Every subtraction
     in the test must be safe given what was tested before it: join the tests with &&, whose
     right side is checked knowing the left side (R1).                                        R1
  2. Return Some(a - b - c) when the test holds and None otherwise. The ensures speak about the
     result through `r is None`, `r is Some` and `r->0`.                                       R2
  (R3, match, reads an Option back; this function only builds one. E047 and E048 use it.)
  Checkpoints. Without the test of a against b in front of `a - b`: "possible arithmetic
  underflow/overflow" on `a - b`. Testing `a >= b + c` instead: "possible arithmetic
  underflow/overflow" on `b + c`. Returning None on both branches: "postcondition not satisfied"
  on `r is None <==> a < b + c`.
*/
// BEGIN SPEC
fn checked_sub2(a: u64, b: u64, c: u64) -> (r: Option<u64>)
    ensures
        r is None <==> a < b + c,
        r is Some ==> r->0 == a - b - c,
// END SPEC
{
    // WHY: test a >= b first so a - b is safe, instead of forming b + c.
    if a >= b && a - b >= c {
        Some(a - b - c)
    } else {
        None
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. In the ensures, b + c is an int; in exec code it is a u64 that can overflow. Test with
    subtractions instead, each one guarded by the test before it (R1).
H2. Two comparisons joined by && (R1): a against b first, then a - b against c. The true branch
    returns Some of the difference, the other None (R2).
H3. if a >= b && a - b >= c { … }
*/
