// E058 | Fixed-size arrays | 2-3 min | [T; N] arrays, a@ view, a[i], a[i] = x on &mut [T; N]
// GOAL
//   b: [u8; 4] is a fixed-size array of 4 bytes (the length 4 is part of its type) and b@ its
//   view as a Seq<u8>. le_u32 reads b as a little-endian number: b[0] is the lowest byte, so
//   r == b[0] + 2^8 * b[1] + 2^16 * b[2] + 2^24 * b[3]. put_last overwrites b[3] with x in place;
//   old(b) / final(b) are b at entry / exit, and s.update(i, x) is s with entry i replaced by x.
// BANNED: from_le_bytes
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · le_u32
  1. Read the four bytes b[0], b[1], b[2], b[3]. A constant index below 4 needs no `requires`:
     the length is in the type.                                                               R1
  2. Widen each byte to u32 BEFORE any arithmetic (u8 arithmetic overflows at 256), multiply
     by the constant 1, 256, 65536 or 16777216, and add. A variable times a literal is linear,
     and the largest total is exactly 2^32 - 1, so nothing overflows.                          W1
  Checkpoints. A term left out: "postcondition not satisfied". `(b[1] as u32) << 8` in place
  of `256 * (b[1] as u32)`: "possible arithmetic underflow/overflow" on the sum, since the
  verifier cannot bound a shift.
*/
// BEGIN SPEC
fn le_u32(b: [u8; 4]) -> (r: u32)
    ensures r == b@[0] + 256 * b@[1] + 65536 * b@[2] + 16777216 * b@[3],
// END SPEC
{
    b[0] as u32 + 256 * (b[1] as u32) + 65536 * (b[2] as u32) + 16777216 * (b[3] as u32)
}

/* SKELETON · put_last
  1. One write through the &mut array: entry 3 becomes x. Afterwards b@ is old(b)@ with entry
     3 replaced, which is the postcondition as it stands.                                     R2
  Checkpoints. Without the write: "postcondition not satisfied".
*/
// BEGIN SPEC
fn put_last(b: &mut [u8; 4], x: u8)
    ensures final(b)@ == old(b)@.update(3, x),
// END SPEC
{
    b[3] = x;
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Arrays read and write like Vecs: b[i] in code, b@[i] in specs (R1, R2). The only new work
    in le_u32 is keeping the arithmetic in u32.
H2. le_u32 is one expression: each b[i] widened with `as u32`, times its constant, summed (W1).
    Do not use shifts: `<<` has no arithmetic meaning for the verifier. put_last is one write
    (R2).
H3. b[0] as u32 + 256 * (b[1] as u32) + 65536 * (b[2] as u32) + 16777216 * (b[3] as u32)
    and, in put_last, b[3] = x;
*/
