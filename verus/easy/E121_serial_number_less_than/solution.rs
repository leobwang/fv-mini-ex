// E121 | Serial-number comparison | 2-3 min | RFC 1982 serial numbers, wrapping_sub as the mod-2^32 difference, cast to a signed type, widen then narrow
// GOAL
//   TCP sequence numbers are u32 values that wrap modulo 2^32 (0x1_0000_0000). RFC 1982 serial
//   arithmetic, 32-bit, comparison rule only: a is before b, seq_lt(a, b), when b is ahead of a
//   by less than half the space, 0 < (b - a) mod 2^32 < 2^31 (0x8000_0000). Return r, the
//   distance from a to b as a signed 32-bit number (Linux's (s32)(b - a) in before()/after()):
//   r is congruent to b - a modulo 2^32, and r > 0 exactly when seq_lt(a, b). The i32 range
//   makes r unique. Example: a = 0xFFFF_FFF0, b = 5 gives r == 21.
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · seq_diff
  1. The forward distance from a to b around the circle: d = b.wrapping_sub(a), a u32 with
     d == (b - a) mod 2^32 and no overflow goal.                                              R1
  2. Read d as a signed number, one branch per half of the u32 range (W1):
       d < 2^31: b is ahead of a (or equal); d fits in i32 as it is, so cast it.              R2
       d >= 2^31: b is behind a, by 2^32 - d; the signed distance is d - 2^32. Compute it
       in i64, where nothing overflows, then cast to i32, where it now fits.                  R3
  3. Return it. Both postconditions follow with no assert.
  Checkpoints. The one-line cast `b.wrapping_sub(a) as i32` (Linux's code as written):
  "postcondition not satisfied" on the congruence clause, with the note "recommendation not
  met: value may be out of range of the target type". The upper half cast directly (`d as i32`
  in both branches): the same. Without the wrapping, `b - a` on u32: "possible arithmetic
  underflow/overflow".
*/
// BEGIN SPEC
spec fn seq_lt(a: int, b: int) -> bool {
    0 < (b - a) % 0x1_0000_0000 < 0x8000_0000
}

fn seq_diff(a: u32, b: u32) -> (r: i32)
    ensures
        (r - (b - a)) % 0x1_0000_0000 == 0,
        r > 0 <==> seq_lt(a as int, b as int),
// END SPEC
{
    let d = b.wrapping_sub(a);
    // WHY: `d as i32` alone is unknown for d >= 2^31 (Linux relies on two's-complement truncation).
    if d < 0x8000_0000 { d as i32 } else { (d as i64 - 0x1_0000_0000) as i32 }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start from the u32 difference that wraps instead of overflowing (R1). It is right modulo
    2^32; only its reading as a signed number is left.
H2. `d as i32` is known only when d fits in i32 (R2). Split on d < 0x8000_0000: the lower half
    casts as it is; the upper half subtracts 2^32 in i64 first, then casts (R3, W1 at 32 bits).
H3. let d = b.wrapping_sub(a);
    if d < 0x8000_0000 { d as i32 } else { (d as i64 - 0x1_0000_0000) as i32 }
*/
