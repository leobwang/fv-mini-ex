// M241 | Encode/decode identity for Add Order | 20 min | exec >> and as u8, &mut Vec push with old/final, by (bit_vector) both directions, reveal_with_fuel, =~= on a subrange, round-trip lemmas
// GOAL
//   The Add Order message of Nasdaq's ITCH 5.0 market-data feed (the form without an MPID, a
//   market participant ID), reduced to 14 bytes as in M240: a u32 order ref, and no stock locate,
//   tracking number, timestamp or stock symbol. [a..b) means bytes a to b - 1:
//     [0] type b'A' | [1..5) order_ref | [5] side, b'B' Buy or b'S' Sell | [6..10) shares
//     | [10..14) price, a whole number of price units (in real ITCH one unit is $0.0001)
//   Every u32 is big-endian (most significant byte first). spec_decode is M240's decoder: be(s) is
//   the number the bytes s spell in base 256. spec_encode(m) writes m as 14 bytes and cuts each
//   u32 x into (x >> 24) as u8, (x >> 16) as u8, (x >> 8) as u8, x as u8, where x >> k is x shifted
//   right by k bits (x / 2^k rounded down) and `as u8` keeps the low 8 bits (x mod 256).
//   1. encode_add_order(m, out) appends spec_encode(*m) to out and changes nothing else in it.
//   2. decode_encode: decoding the bytes of an encoded order gives that order back.
//   3. encode_decode: a 14-byte message that decodes to m is exactly spec_encode(m), so two
//      different 14-byte messages never decode to the same order.
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W3: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · encode_add_order
  1. Read the ensures: final(out) is old(out) with the 14 bytes of spec_encode(*m) after it, in
     order. Each out.push(b) appends one byte, and the ensures `==` is then compared element by
     element by itself.                                                                       R1
  2. Push the type byte b'A', the 4 bytes of order_ref, the side byte, then shares and price.
     Write each byte exactly as spec_encode does: (x >> 24u32) as u8, …, x as u8. The side byte
     is an exec match: Side::Buy => b'B', Side::Sell => b'S'.                                 W1
  3. Optional: a helper push_u32(out, x) for the 4 bytes of one u32, called three times. Its
     ensures appends those 4 bytes, written as a seq![..] (or as a spec helper u32_bytes(x),
     which the next two parts can use too). Helpers go below the function, outside BEGIN/END
     SPEC.                                                                                    R1
  Checkpoints. With Side::Buy => b'S': "postcondition not satisfied" on
  final(out)@ == old(out)@ + spec_encode(*m). The tree has no ✘ line, only that equality as
  `(mut_ref_future(old(out))).view() =~= …` and "datatype is opaque here". In push_u32, with
  the last byte written (x & 0xff) as u8: the same error, on push_u32's own ensures, then three
  notes "recommendation not met: value may be out of range of the target type" on the other
  three `as u8` casts. Those casts are correct: leave them, and add no #[verifier::truncate].
*/
// BEGIN SPEC
#[derive(Clone, Copy)]
pub enum Side {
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

spec fn spec_encode(m: AddOrder) -> Seq<u8> {
    let (r, q, p) = (m.order_ref, m.shares, m.price);
    seq![
        b'A',
        (r >> 24u32) as u8, (r >> 16u32) as u8, (r >> 8u32) as u8, r as u8,
        match m.side { Side::Buy => b'B', Side::Sell => b'S' },
        (q >> 24u32) as u8, (q >> 16u32) as u8, (q >> 8u32) as u8, q as u8,
        (p >> 24u32) as u8, (p >> 16u32) as u8, (p >> 8u32) as u8, p as u8,
    ]
}

fn encode_add_order(m: &AddOrder, out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + spec_encode(*m),
// END SPEC
{
    out.push(b'A');
    push_u32(out, m.order_ref);
    // WHY: an exec match gives the side byte; the ensures compares it with spec_encode's match.
    out.push(match m.side { Side::Buy => b'B', Side::Sell => b'S' });
    push_u32(out, m.shares);
    push_u32(out, m.price);
}

spec fn u32_bytes(x: u32) -> Seq<u8> {
    seq![(x >> 24u32) as u8, (x >> 16u32) as u8, (x >> 8u32) as u8, x as u8]
}

fn push_u32(out: &mut Vec<u8>, x: u32)
    ensures
        final(out)@ == old(out)@ + u32_bytes(x),
{
    out.push((x >> 24u32) as u8);
    out.push((x >> 16u32) as u8);
    out.push((x >> 8u32) as u8);
    out.push(x as u8);
}

/* SKELETON · decode_encode
  1. Read the goal: spec_decode(spec_encode(m)) == Some(m). The type and side checks pass by
     themselves, and so does the side field. What is left is one goal per u32 field:
     be(spec_encode(m).subrange(1, 5)) as u32 == m.order_ref, and the same for [6..10) shares
     and [10..14) price.
  2. A spec helper u32_bytes(x), the 4 bytes seq![(x >> 24u32) as u8, …, x as u8] (or reuse
     it from part 1). Helpers go below the function, outside BEGIN/END SPEC.
  3. Tell the verifier which 4 bytes be reads, one assert per field:
     spec_encode(m).subrange(1, 5) =~= u32_bytes(m.order_ref). The subrange is an argument of
     be, and there `==` is not compared element by element by itself.                        R2
  4. A helper lemma be_u32_bytes(x) with ensures be(u32_bytes(x)) == x, called on the three
     fields. Its body: fuel for be, which is 4 bytes deep (R3), then one bit_vector assert that
     the 4 cut bytes, widened and weighted 0x100_0000, 0x1_0000, 0x100, 1, add up to x (R4).
     bit_vector reads no field: name it first (let x = m.order_ref) or pass it as x.        W2
  Checkpoints. Without the subrange step for shares: "postcondition not satisfied" on the
  ensures, with ✘ spec_decode(spec_encode(old(m))).0.shares =~= old(m).shares (order_ref, side
  and price are ✔). In be_u32_bytes, without the fuel, or without the bit_vector assert:
  "postcondition not satisfied" on be(u32_bytes(x)) == x, and the tree is that clause alone.
*/
// BEGIN SPEC
proof fn decode_encode(m: AddOrder)
    ensures
        spec_decode(spec_encode(m)) == Some(m),
// END SPEC
{
    let s = spec_encode(m);
    // WHY: be(s.subrange(1, 5)) is a call, so the verifier does not compare the subrange with
    // u32_bytes(..) element by element unless asked to with =~=.
    assert(s.subrange(1, 5) =~= u32_bytes(m.order_ref));
    assert(s.subrange(6, 10) =~= u32_bytes(m.shares));
    assert(s.subrange(10, 14) =~= u32_bytes(m.price));
    be_u32_bytes(m.order_ref);
    be_u32_bytes(m.shares);
    be_u32_bytes(m.price);
}

proof fn be_u32_bytes(x: u32)
    ensures
        be(u32_bytes(x)) == x,
{
    // WHY: be of 4 bytes needs 4 unfoldings to reach be of no bytes, plus 1 for its value 0.
    reveal_with_fuel(be, 5);
    // WHY: >> and `as u8` have no arithmetic meaning for the solver; bit_vector supplies it.
    assert(x == ((x >> 24u32) as u8) as u32 * 0x100_0000 + ((x >> 16u32) as u8) as u32 * 0x1_0000 + ((x >> 8u32) as u8) as u32 * 0x100 + (x as u8) as u32) by (bit_vector);
}

/* SKELETON · encode_decode
  1. Read the goal: spec_encode(m) == s, both 14 bytes, compared element by element by itself.
     Bytes 0 and 5 match by themselves: the requires give s[0] == b'A', and s[5] is b'B' or
     b'S' with m.side the matching side. What is left is the bytes of each u32 field, such as
     (m.order_ref >> 24u32) as u8 == s[1], where m.order_ref == be(s.subrange(1, 5)) as u32.
  2. A helper lemma u32_bytes_be(t) for 4 bytes t (requires t.len() == 4) with ensures
     u32_bytes(be(t) as u32) == t, called on s.subrange(1, 5), s.subrange(6, 10) and
     s.subrange(10, 14). No =~= is needed here: the subrange is the argument of the lemma.
  3. Its body: fuel for be (R3), so be(t) is t[0] * 0x100_0000 + … + t[3]. Name x = be(t) as
     u32 and the 4 bytes with let (bit_vector reads no t[k]). Then one bit_vector assert with a
     requires: from x == b0 as u32 * 0x100_0000 + … + b3 as u32, the cut bytes of x are
     b0, b1, b2, b3 (R5).                                                                     W3
  Checkpoints. Without the lemma call on s.subrange(6, 10): "postcondition not satisfied" on
  spec_encode(m) == s, and the tree has no ✘ line, only spec_encode(old(m)) =~= old(s) and
  "datatype is opaque here". In u32_bytes_be, with the bit_vector assert's `requires …` left
  out: "bitvector assertion not satisfied" on that assert (the only error). Without the fuel
  there: "requires not satisfied" on that requires, which the tree prints as
  x == clip(u32, b0) * 16777216 + … (clip(u32, e) is e as u32), with no ✘ line, then two notes
  "recommendation not met: value may be out of range of the target type" on `be(t) as u32`, in
  the let and in the lemma's ensures. Those casts are correct: leave them, as in part 1.
*/
// BEGIN SPEC
proof fn encode_decode(s: Seq<u8>, m: AddOrder)
    requires
        s.len() == 14,
        spec_decode(s) == Some(m),
    ensures
        spec_encode(m) == s,
// END SPEC
{
    u32_bytes_be(s.subrange(1, 5));
    u32_bytes_be(s.subrange(6, 10));
    u32_bytes_be(s.subrange(10, 14));
}

proof fn u32_bytes_be(t: Seq<u8>)
    requires
        t.len() == 4,
    ensures
        u32_bytes(be(t) as u32) == t,
{
    reveal_with_fuel(be, 5);
    // WHY: bit_vector cannot read t[k] (nor a struct field): name the bytes first.
    let (b0, b1, b2, b3) = (t[0], t[1], t[2], t[3]);
    let x = be(t) as u32;
    // WHY: bit_vector sees only its own requires, not the fuel's facts about be(t).
    assert((x >> 24u32) as u8 == b0 && (x >> 16u32) as u8 == b1 && (x >> 8u32) as u8 == b2 && x as u8 == b3) by (bit_vector) requires x == b0 as u32 * 0x100_0000 + b1 as u32 * 0x1_0000 + b2 as u32 * 0x100 + b3 as u32;
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three parts, one construct each at heart: pushes that mirror spec_encode byte for byte (W1),
    bytes cut by >> and `as u8` that rebuild the number (W2), and a number whose cut bytes are
    the bytes it came from (W3). The two lemmas also need be unfolded 4 bytes deep (R3), and
    decode_encode needs each field's 4 bytes named as a sequence (R2).
H2. Write one spec helper u32_bytes(x) for the 4 bytes of a u32 and two helper lemmas about it,
    be(u32_bytes(x)) == x and, for t.len() == 4, u32_bytes(be(t) as u32) == t. decode_encode:
    assert spec_encode(m).subrange(1, 5) =~= u32_bytes(m.order_ref) (and [6..10), [10..14)),
    then call the first lemma on each field. encode_decode: call the second lemma on the three
    subranges of s. Each lemma body is reveal_with_fuel(be, 5) plus one bit_vector assert.
H3. Lemma be_u32_bytes(x: u32), ensures be(u32_bytes(x)) == x. Body:
        reveal_with_fuel(be, 5);
        assert(x == ((x >> 24u32) as u8) as u32 * 0x100_0000 + ((x >> 16u32) as u8) as u32 * 0x1_0000
            + ((x >> 8u32) as u8) as u32 * 0x100 + (x as u8) as u32) by (bit_vector);
    Lemma u32_bytes_be(t: Seq<u8>), requires t.len() == 4, ensures u32_bytes(be(t) as u32) == t.
    Body: reveal_with_fuel(be, 5); let (b0, b1, b2, b3) = (t[0], t[1], t[2], t[3]);
        let x = be(t) as u32;
        assert((x >> 24u32) as u8 == b0 && (x >> 16u32) as u8 == b1 && (x >> 8u32) as u8 == b2
            && x as u8 == b3) by (bit_vector)
            requires x == b0 as u32 * 0x100_0000 + b1 as u32 * 0x1_0000 + b2 as u32 * 0x100 + b3 as u32;
*/
