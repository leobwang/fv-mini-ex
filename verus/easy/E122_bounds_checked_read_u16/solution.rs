// E122 | Bounds-checked big-endian read | 2-3 min | slice index bound, Option result, is Some <==>, ->Some_0, overflow-safe bounds test, widen then * 256 +, network byte order be16
// GOAL
//   Read the 16-bit field at byte offset off of a packet buf, the way a parser reads a UDP port
//   or the IPv4 total length. Fields are in network byte order (RFC 791, Appendix B: most
//   significant byte first), so with buf@ the bytes of buf as a Seq<u8>, the field's value is
//   be16(buf@, off) = buf@[off] * 256 + buf@[off + 1]. Return Some(that value) exactly when both
//   bytes lie in buf, that is off + 2 <= buf.len() as integers, and None otherwise. off comes
//   from the packet and can be any usize, so the code must not overflow for any off.
//   be16 is this topic's big-endian field; later problems reuse it.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · read_u16_be
  1. Read the ensures: r is Some exactly when off + 2 <= buf.len(), added as integers, and a
     Some carries be16(buf@, off). So a None return must prove the two bytes do not fit, and
     a Some return must prove they do and carry the right value.                           R2
  2. The bounds test, without computing off + 2: test buf.len() >= 2 first, then
     off <= buf.len() - 2, joined by &&.                                                     R3
  3. Inside that test both reads are in bounds: buf[off] and buf[off + 1].                   R1
  4. Widen each byte to u16, then high byte * 256 + low byte. It fits: the widened bytes are
     at most 255, and 255 * 256 + 255 == 0xFFFF.                                             R4
  5. Return Some(that value) when the test holds, None otherwise.                            R2
  Checkpoints. Writing `off + 2 <= buf.len()`: "possible arithmetic underflow/overflow" on
  off + 2. Without the `buf.len() >= 2` test, or with it after the subtraction: the same
  error, on buf.len() - 2. Reading buf[off] before the test: "precondition not met: index in
  bounds for this access". With `<` for `<=`: "postcondition not satisfied" on the
  `r is Some <==>` clause. With the bytes swapped, or `<< 8 |` for `* 256 +`: "postcondition
  not satisfied" on the `r->Some_0` clause. With `buf[off] * 256` left in u8: "integer literal
  out of range U(8)", before verification starts.
*/
// BEGIN SPEC
spec fn be16(b: Seq<u8>, i: int) -> int {
    b[i] * 256 + b[i + 1]
}

fn read_u16_be(buf: &[u8], off: usize) -> (r: Option<u16>)
    ensures
        r is Some <==> off + 2 <= buf.len(),
        r is Some ==> r->Some_0 == be16(buf@, off as int),
// END SPEC
{
    if buf.len() >= 2 && off <= buf.len() - 2 {
        Some((buf[off] as u16) * 256 + buf[off + 1] as u16)
    } else {
        None
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three pieces: a bounds test that cannot overflow (R3), the two reads it protects (R1), and a
    u16 built from them (R4), returned as Some, or None when the test fails (R2).
H2. Move the 2 across the comparison, off <= buf.len() - 2, and put a length test on the left of
    && so the subtraction cannot underflow (R3). Widen both bytes to u16 before the * 256 (R4).
H3. if buf.len() >= 2 && off <= buf.len() - 2 {
        Some((buf[off] as u16) * 256 + buf[off + 1] as u16)
    } else {
        None
    }
*/
