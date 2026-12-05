// E116 | Little-endian page header field | 2-3 min | Vec index, widening cast, % and / by 256, narrowing cast, v.set, old/final, frame clause, little-endian le16
// GOAL
//   A storage page is a Vec<u8> p, and p@ is its bytes as a Seq<u8>. Its header stores 16-bit
//   fields little-endian (least significant byte first), so the field at byte offset off has the
//   value le16(p@, off) = p@[off] + 256 * p@[off + 1]. read_u16 returns that value. write_u16
//   stores x there: afterwards le16 at off is x, the length is the same, and every byte other
//   than off and off + 1 is unchanged (the frame clause), so the page's other fields survive.
//   Both require off + 1 < p.len(). old(p) and final(p) are p at entry and at return.
//   le16 is this topic's field encoding: the slotted-page problems read nslots, free_end and the
//   slot entries through it.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · read_u16
  1. Read the two bytes p[off] and p[off + 1]. The requires puts both in bounds, and it also
     keeps the exec sum off + 1 from overflowing.                                             R1
  2. Widen each byte to u16 before any arithmetic, then low byte + 256 * high byte. It fits:
     255 + 256 * 255 == 0xFFFF.                                                               R2
  Checkpoints. Computing in u8 and casting at the end (`(p[off] + 256 * p[off + 1]) as u16`):
  "integer literal out of range U(8)", before verification starts. With the bytes swapped (`256 * (p[off] as u16) + …`), or
  with `| … << 8` for `+ 256 *`: "postcondition not satisfied" on `r == le16(p@, off as int)`.
*/
// BEGIN SPEC
spec fn le16(p: Seq<u8>, off: int) -> int {
    p[off] + 256 * p[off + 1]
}

fn read_u16(p: &Vec<u8>, off: usize) -> (r: u16)
    requires
        off + 1 < p.len(),
    ensures
        r == le16(p@, off as int),
// END SPEC
{
    p[off] as u16 + 256 * (p[off + 1] as u16)
}

/* SKELETON · write_u16
  1. Split x into its two bytes: the low byte x % 256 and the high byte x / 256. Both are
     below 256, so casting each to u8 is exact.                                               R3
  2. Write the low byte at off and the high byte at off + 1, one p.set each.                  R4
  3. The length clause and the frame clause then hold with no step: each set changes only its
     own byte. The frame clause is what lets a caller write two fields one after the other.   R5
  Checkpoints. Casting x itself for the low byte (`x as u8`), or `(x >> 8) as u8` for the high
  byte: "postcondition not satisfied" on `le16(final(p)@, off as int) == x`, with the note
  "value may be out of range of the target type". With the bytes swapped, or without the
  second set: the same postcondition failure, without the note.
*/
// BEGIN SPEC
fn write_u16(p: &mut Vec<u8>, off: usize, x: u16)
    requires
        off + 1 < old(p).len(),
    ensures
        final(p).len() == old(p).len(),
        le16(final(p)@, off as int) == x,
        forall|i: int| 0 <= i < old(p).len() && i != off && i != off + 1 ==> final(p)[i] == old(p)[i],
// END SPEC
{
    p.set(off, (x % 256) as u8);
    p.set(off + 1, (x / 256) as u8);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. read_u16 is two reads (R1) combined in u16 (R2). write_u16 is two bytes computed with % and /
    by 256 (R3) and two sets (R4); the frame clause needs no work of yours (R5).
H2. Little-endian: p[off] is the LOW byte, so it is added and p[off + 1] is multiplied by 256.
    Widen both bytes before multiplying (R2). W1 is write_u16 in base 10, with the high digit
    first.
H3. read_u16:  p[off] as u16 + 256 * (p[off + 1] as u16)
    write_u16: p.set(off, (x % 256) as u8);  p.set(off + 1, (x / 256) as u8);
*/
