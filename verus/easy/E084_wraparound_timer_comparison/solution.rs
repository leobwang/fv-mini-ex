// E084 | Wraparound-safe timer comparison | 2-3 min | counter as true time mod 2^w, Ghost<int> true times, wrapping_sub, window precondition
// GOAL
//   Linux time_after(a, b) on a 32-bit jiffies counter (that one macro, u32 readings only). A
//   reading is the true time modulo 2^32 (0x1_0000_0000): a == ta % 2^32 and b == tb % 2^32,
//   where the ghost ints ta, tb are the true, never-wrapped times of the two readings. The
//   counter may wrap between them, but the true times are less than 2^31 ticks apart. Return
//   true exactly when a was read later than b, that is ta > tb.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · time_after
  1. The requires are the model: each reading is its true time mod 2^32 (R1), and the true
     times lie within a half-range window of each other. The body cannot read ta or tb.
  2. Take the difference of the readings, b minus a, with a wrapping subtraction (R2). By the
     model it is the true difference tb - ta reduced mod 2^32 (R3), with no overflow goal.
  3. Under the window, tb - ta is negative (a is later) exactly when that reduced difference
     lies in the upper half of the u32 range (R4). Return that comparison.
  Checkpoints. Comparing the readings directly (`a > b`): "postcondition not satisfied", with
  both directions of the `<==>` marked ✘ (the counter may wrap between the readings). Without
  step 2's wrapping (a plain `b - a`): "possible arithmetic underflow/overflow", ✘ `0 <= b - a`.
  Step 3 with the operands swapped (`a.wrapping_sub(b) < 0x8000_0000`): "postcondition not
  satisfied", ✘ only on `r ==> ta > tb`: it answers true for equal times.
*/
// BEGIN SPEC
fn time_after(a: u32, b: u32, Ghost(ta): Ghost<int>, Ghost(tb): Ghost<int>) -> (r: bool)
    requires
        a == ta % 0x1_0000_0000,
        b == tb % 0x1_0000_0000,
        -0x8000_0000 < ta - tb < 0x8000_0000,
    ensures r <==> ta > tb,
// END SPEC
{
    let d = b.wrapping_sub(a);
    // WHY: Linux writes (long)(b - a) < 0, but `d as i32` of a value >= 2^31 is unknown in Verus.
    d >= 0x8000_0000
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The raw readings say nothing about order once the counter wraps (R3's probe `b >= a`).
    Their difference does: it is the true difference reduced mod 2^32 (R3).
H2. Compute b - a with wrapping_sub (R2). Then read the sign of tb - ta from where that value
    lies in 0 .. 2^32: under a half-range window, the upper half means negative (R4).
H3. b.wrapping_sub(a) == (tb - ta) % 0x1_0000_0000, and with |tb - ta| < 2^31,
    tb - ta < 0 <==> (tb - ta) % 0x1_0000_0000 >= 0x8000_0000.
*/
