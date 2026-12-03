// E002 | Max of two | 1-2 min | if-else expression, || in ensures [R02]
// GOAL
//   Return the larger of a and b.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · max2
  1. Compare a and b once and return the larger with an `if` expression. It needs no `let` and
     no `return`: the `if` is the value of the function body.                                   R1
  2. Check each branch against all three ensures clauses. They are and-ed, and each branch is
     checked knowing its condition; the third clause is an `||`, so each branch proves the
     side that names the value it returns.                                                      R2
  Checkpoints. Returning just `a`: "postcondition not satisfied" on `r >= b`. The branches
  swapped (b when a >= b): the same error on `r >= a` and on `r >= b`. A branch returning
  neither a nor b (say i64::MAX): the same error on `r == a || r == b`.
*/
// BEGIN SPEC
fn max2(a: i64, b: i64) -> (r: i64)
    ensures r >= a, r >= b, r == a || r == b,
// END SPEC
{
    if a >= b { a } else { b }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compare a and b once. Rust's `if` is an expression, so it can be the whole body (R1).
H2. Each branch is checked with its condition known (R1). The three ensures clauses are three
    goals, and `r == a || r == b` needs only the side that matches the value returned (R2).
H3. if a >= b { a } else { … }: the else branch knows a < b, so it returns the other one.
*/
