// E081 | Magnitude of any i64 | 2-3 min | i64::MIN asymmetry, signed-to-unsigned cast, -(x + 1) trick
// GOAL
//   Return the magnitude of any x: i64 as r: u64: r == x when x >= 0 and r == -x when x < 0
//   (spec arithmetic is over int). Unlike E001 there is no precondition, so x == i64::MIN is
//   allowed: its magnitude 2^63 fits in u64 but not in i64. i128 is banned: widening to it
//   would skip the lesson.
// BANNED: i128
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · magnitude
  1. Branch on the sign of x with an if-expression `if x >= 0 { … } else { … }` (as in E001).
  2. x >= 0: cast x to u64. The branch condition is known there, so the cast is exact.        R1
  3. x < 0: do not negate x itself, since -i64::MIN == 2^63 does not fit in i64. Negate x + 1
     instead: it lies in 0 ..= i64::MAX.                                                     R2
  4. Cast that to u64 (exact, R1), then add the missing 1 in u64, where 2^63 fits.            R3
  Checkpoints. The body `x as u64` alone: "postcondition not satisfied", with the note "value
  may be out of range of the target type". `(-x) as u64` in the negative branch: "possible
  arithmetic underflow/overflow". The 1 added before the cast, `(-(x + 1) + 1) as u64`: "possible
  arithmetic underflow/overflow". No `+ 1` at all: "postcondition not satisfied".
*/
// BEGIN SPEC
fn magnitude(x: i64) -> (r: u64)
    ensures r == if x >= 0 { x as int } else { -(x as int) },
// END SPEC
{
    if x >= 0 {
        x as u64
    } else {
        // WHY: -x overflows at i64::MIN; -(x + 1) is in 0 ..= i64::MAX, and 2^63 fits in u64.
        (-(x + 1)) as u64 + 1
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two cases by the sign of x. For x >= 0 the answer is one cast (R1).
H2. For x < 0, -x overflows exactly at i64::MIN (R2). -(x + 1) never overflows, and the missing 1
    can be added after the cast, in u64, where 2^63 fits (R3).
H3. The negative branch: `(-(x + 1)) as u64 + 1`.
*/
