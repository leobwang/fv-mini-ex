// M240 | Bounds-checked ITCH Add Order decode | 10-15 min | usize-safe bounds check, early return None, big-endian u32 assembly, reveal_with_fuel, subrange, Option of a struct
// GOAL
//   Decode one Add Order message of Nasdaq's ITCH 5.0 market-data feed (the form without an MPID,
//   a market participant ID), reduced to 14 bytes: a u32 order ref, and no stock locate, tracking
//   number, timestamp or stock symbol. [a..b) means bytes a to b - 1:
//     [0] type b'A' | [1..5) order_ref | [5] side, b'B' Buy or b'S' Sell | [6..10) shares
//     | [10..14) price, a whole number of price units (in real ITCH one unit is $0.0001)
//   Every number is big-endian (most significant byte first): be(s) is the number the bytes s
//   spell in base 256, and 0 for no bytes. decode_add_order(buf, off) reads the message that
//   starts at byte off of buf: exactly spec_decode of the bytes from off on, so Some(order) when at
//   least 14 bytes remain and the type and side bytes are valid, and None otherwise, also when off
//   is past the end of buf.
//
// GUIDE
//   Entries R1–R6 and a worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · decode_add_order
  1. Bounds first, with no usize overflow: return None when off is past the end of buf or fewer
     than 14 bytes remain. Test off > buf.len() before computing buf.len() - off.             R1
     After this line off + 14 <= buf.len() is known, so every buf[off + k] with k < 14 is in
     bounds.
  2. The type byte buf[off] must be b'A' and the side byte buf[off + 5] b'B' or b'S'. Any other
     byte returns None.                                                                       R2
  3. Each u32 field from its 4 bytes, most significant first, each byte widened to u32 before it
     is multiplied (R3), or with shifts and a bit_vector assert (R4). A helper
     fn read_u32_be(buf, i) called three times keeps this short; its ensures states the value
     as buf[i] * 0x100_0000 + buf[i + 1] * 0x1_0000 + buf[i + 2] * 0x100 + buf[i + 3].        R3
  4. Connect the spec to the bytes. spec_decode reads buf@.subrange(off, buf.len()), whose k-th
     element the verifier knows to be buf[off + k] (R6). But be of 4 bytes is 4 levels above
     be of no bytes, and the verifier unfolds be one level: give it fuel, in a proof block
     before the return.                                                                       R5
  5. Return Some(AddOrder { .. }) with the four fields.
  Checkpoints. Without the fuel: "postcondition not satisfied" on the second ensures, and the
  ✔/✘ tree marks r.0.order_ref, r.0.shares and r.0.price ✘ (r.0.side is ✔). With the check
  written as off + 14 > buf.len(): "possible arithmetic underflow/overflow" (✘ off + 14 <
  4294967296 and ✘ off + 14 < 18446744073709551616). With every side byte other than b'B' read
  as Sell: "postcondition not satisfied", ✘ spec_decode(..) is Some.
*/
// BEGIN SPEC
enum Side {
    Buy,
    Sell,
}

struct AddOrder {
    order_ref: u32,
    side: Side,
    shares: u32,
    price: u32,
}

spec fn be(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { be(s.drop_last()) * 256 + s.last() }
}

spec fn spec_decode(s: Seq<u8>) -> Option<AddOrder> {
    if s.len() >= 14 && s[0] == b'A' && (s[5] == b'B' || s[5] == b'S') {
        Some(AddOrder {
            order_ref: be(s.subrange(1, 5)) as u32,
            side: if s[5] == b'B' { Side::Buy } else { Side::Sell },
            shares: be(s.subrange(6, 10)) as u32,
            price: be(s.subrange(10, 14)) as u32,
        })
    } else {
        None
    }
}

fn decode_add_order(buf: &[u8], off: usize) -> (r: Option<AddOrder>)
    ensures
        off > buf.len() ==> r is None,
        off <= buf.len() ==> r == spec_decode(buf@.subrange(off as int, buf.len() as int)),
// END SPEC
{
    // WHY: `off + 14 > buf.len()` can overflow usize; `buf.len() - off` is safe once off <= buf.len().
    if off > buf.len() || buf.len() - off < 14 {
        return None;
    }
    if buf[off] != b'A' {
        return None;
    }
    let side = if buf[off + 5] == b'B' {
        Side::Buy
    } else if buf[off + 5] == b'S' {
        Side::Sell
    } else {
        return None;
    };
    proof {
        // WHY: be of 4 bytes needs 4 unfoldings to reach be of no bytes, plus 1 for its value.
        reveal_with_fuel(be, 5);
    }
    Some(AddOrder {
        order_ref: read_u32_be(buf, off + 1),
        side,
        shares: read_u32_be(buf, off + 6),
        price: read_u32_be(buf, off + 10),
    })
}

fn read_u32_be(buf: &[u8], i: usize) -> (v: u32)
    requires
        i + 4 <= buf.len(),
    ensures
        v == buf[i as int] * 0x100_0000 + buf[i + 1] * 0x1_0000 + buf[i + 2] * 0x100 + buf[i + 3],
{
    (buf[i] as u32) * 0x100_0000 + (buf[i + 1] as u32) * 0x1_0000 + (buf[i + 2] as u32) * 0x100
        + buf[i + 3] as u32
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three things can go wrong: the bounds check itself (R1), a byte the spec rejects (R2), and
    be not unfolding far enough to reach the bytes (R5). W1 does all three on a 4-byte record.
H2. Order: the bounds check, testing off > buf.len() before buf.len() - off (R1); an early
    return None for a bad type byte and for a bad side byte (R2); each field with every byte
    widened to u32 before it is multiplied (R3); last, fuel for be (R5): a field is 4 bytes deep.
H3. proof { reveal_with_fuel(be, 5); } just before Some(AddOrder { order_ref, side, shares,
    price }): be of 4 bytes unfolds to be of no bytes in 4 steps, and 1 more gives its value 0.
*/
