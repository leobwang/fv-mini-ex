// E147 | Signed tick delta of a wrapping encoder | 2-3 min | wheel encoder counter mod 2^16, Ghost<int> true counts, wrapping_sub, signed value from the half range, widening u16 to i32
// GOAL
//   A wheel encoder drives a 16-bit hardware counter (an STM32 timer in encoder mode; counter
//   value only, no index pulse). It counts up when the wheel turns forward and down when it turns
//   backward, and wraps at both ends of 0 .. 0xFFFF. prev and cur are two readings of it. The
//   ghost ints tp and tc are the true, never-wrapped tick counts at those readings, so
//   prev == tp % 2^16 and cur == tc % 2^16 (2^16 = 0x1_0000). Between the readings the wheel
//   moves less than half a lap of the counter, |tc - tp| < 2^15 (0x8000).
//   Return the signed tick delta d == tc - tp: positive forward, negative backward. Example:
//   prev = 0xFFFE, cur = 3 gives 5, and prev = 3, cur = 0xFFFE gives -5.
//   E084 used this counter model to decide which reading is later; here you recover the exact
//   signed distance, the number that wheel odometry adds up.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · tick_delta
  1. The requires are the model: each reading is its true count mod 2^16. The body cannot read
     tp or tc; it works on prev and cur alone.                                                R1
  2. Subtract the readings, cur minus prev, with a wrapping subtraction. The result m is a u16
     with m == (tc - tp) % 2^16, and there is no overflow goal.                               R2
  3. Under the half-lap window, m determines tc - tp: the lower half of the u16 range is a
     forward move of m ticks, the upper half a backward move, m - 2^16. Branch on it.         R3
  4. Each branch returns an i32. Widen m to i32 first; then subtracting 2^16 cannot overflow. R4
  No assert is needed.
  Checkpoints. These give "postcondition not satisfied" on `d == tc - tp`:
    `cur as i32 - prev as i32` as the whole body (wrong by 2^16 after a wrap);
    `m as i32` in both branches (a backward move comes out as a large positive number);
    `m as i16 as i32` instead of the branch (C's int16_t cast; its value is not known).
  These give "possible arithmetic underflow/overflow":
    a plain `cur - prev` on u16 in step 2;
    `(m as u32 - 0x1_0000) as i32` in step 4 (widened, but still unsigned).
*/
// BEGIN SPEC
fn tick_delta(prev: u16, cur: u16, Ghost(tp): Ghost<int>, Ghost(tc): Ghost<int>) -> (d: i32)
    requires
        prev == tp % 0x1_0000,
        cur == tc % 0x1_0000,
        -0x8000 < tc - tp < 0x8000,
    ensures
        d == tc - tp,
// END SPEC
{
    let m = cur.wrapping_sub(prev);
    // WHY: C code writes (int16_t)(cur - prev); in Verus `m as i16` is unknown for m >= 0x8000.
    if m < 0x8000 { m as i32 } else { m as i32 - 0x1_0000 }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The two readings alone do not say whether the counter wrapped. Their difference mod 2^16 does
    not depend on it (R2): it is (tc - tp) % 2^16.
H2. Compute m = cur - prev with wrapping_sub (R2). Under the window, m < 0x8000 means tc - tp == m,
    and m >= 0x8000 means tc - tp == m - 0x1_0000 (R3). Do that last subtraction in i32 (R4).
H3. With m the wrapped difference, the upper half returns m as i32 - 0x1_0000. The lower half
    needs only the cast.
*/
