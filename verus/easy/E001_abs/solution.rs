// E001 | Absolute value | 1-3 min | verus!, fn, requires, ensures, overflow [R01]
// GOAL
//   Implement abs on i64. Note the precondition: -i64::MIN does not fit in i64.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · abs
  1. Branch on the sign of x with an if-expression `if … { … } else { … }`; as the last line of
     the body its value is the result. In each branch the condition (or its negation) is known.  R2
  2. In the negative branch return -x. This `-x` is exec code (it runs), so it must fit in i64:
     it does, because the `requires` x > i64::MIN is known in the body, so -x <= i64::MAX.       R1
  3. In the other branch return x unchanged. Each branch must meet both `ensures` clauses.
  Checkpoints. Without the branch (the body just `x`, or just `-x`): "postcondition not
  satisfied" on `r >= 0`. There is no overflow error on a bare `-x`: the `requires` covers it.
*/
// BEGIN SPEC
fn abs(x: i64) -> (r: i64)
    requires x > i64::MIN,
    ensures r >= 0, r == x || r == -x,
// END SPEC
{
    if x < 0 { -x } else { x }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Branch on the sign of x (R2): Rust `if` is an expression, so `if c { a } else { b }` can be
    the whole body.
H2. Return x when it is not negative and -x when it is. `-x` overflows only for i64::MIN, and the
    `requires` x > i64::MIN is known in the body (R1), so the negative branch is safe.
H3. The negative branch: there x < 0 (R2) and x > i64::MIN (R1), so -x lies in 1 ..= i64::MAX,
    which gives r >= 0 and r == -x.
*/
