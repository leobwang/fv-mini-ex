// E005 | Saturating add | 1-3 min | u64::MAX, overflow-safe comparison
// GOAL
//   Add a and b, returning u64::MAX instead of overflowing.
//   In the ensures, a + b is an int (spec arithmetic never overflows), so a + b > u64::MAX is a
//   real condition; in the body, an exec a + b that overflows is an error.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · sat_add
  1. Decide whether a + b fits WITHOUT computing a + b in exec code: move b to the other side of
     the comparison, as a subtraction from u64::MAX that can never go below 0.             R1, R2
  2. The branch where it does not fit returns u64::MAX; the other returns a + b, which the
     test has made safe.                                                                       R2
  Checkpoints. Without the test (returning a + b alone): "possible arithmetic
  underflow/overflow" on `a + b`. Testing `a + b > u64::MAX` in exec code instead: the same
  error, on the `a + b` inside the test.
*/
// BEGIN SPEC
fn sat_add(a: u64, b: u64) -> (r: u64)
    ensures
        a + b <= u64::MAX ==> r == a + b,
        a + b > u64::MAX ==> r == u64::MAX,
// END SPEC
{
    if a > u64::MAX - b { u64::MAX } else { a + b }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The test itself must not overflow: `a + b > u64::MAX` in exec code is an overflowing `+`.
    Which subtraction is always safe (R1)?
H2. Rearrange `a + b > u64::MAX` so that the only exec arithmetic is a subtraction from u64::MAX
    (it never underflows, R1's probe), as R2 rearranges `len + n <= cap`; branch on the result.
H3. if a > u64::MAX - b { … } else { … }: the first branch saturates, the second adds.
*/
