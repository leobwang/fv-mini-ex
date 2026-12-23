// H134 | MoldUDP64 packet: parse, sequence numbers, round trip | 1-1.5 h | recursive spec parser, &buf[a..b] sub-slices, ghost Seq accumulator, parsed-prefix-plus-rest loop invariant, =~= on nested subranges, induction on Seq, by (bit_vector) round trip
// GOAL
//   A market-data packet: messages of Nasdaq's ITCH 5.0 feed carried in MoldUDP64, Nasdaq's UDP
//   framing, both reduced to a named subset. [a..b) means bytes a to b - 1. Every number is
//   big-endian (most significant byte first), and be(s) is the number the bytes s spell in base
//   256. A u16 x written as 2 bytes is x / 256, then x % 256.
//     packet   [0..8) seq, a u64 | [8..10) count, a u16 | then count blocks, which fill the rest
//              of the packet exactly (no session field; counts 0 and 0xFFFF are not special)
//     block    [0..2) n, a u16 | then n payload bytes, which must be exactly one message
//     message  Add Order, 14 bytes as in M240: [0] b'A' | [1..5) order_ref | [5] side, b'B' Buy
//              or b'S' Sell | [6..10) shares | [10..14) price, in ticks (in real ITCH one tick
//              is $0.0001).  Order Cancel, 9 bytes: [0] b'X' | [1..5) order_ref | [5..9)
//              shares, the number of shares cancelled. Any other payload is rejected, also an
//              'X' message in a 14-byte block.
//   MoldUDP64 numbers messages implicitly: message i of the packet (from 0) has sequence number
//   seq + i. A packet whose next sequence number seq + count does not fit in a u64 is rejected.
//   parse_packet(s) is Some((seq, ms)) for a packet s that is not rejected, with ms its count
//   messages in order, and None otherwise.
//   1. parse(buf) returns None exactly when parse_packet(buf@) is None, and otherwise a Vec whose
//      entry i is the pair (seq + i, ms[i]).
//   2. round_trip: encode_packet(seq, ms) writes the header and then block(m) for each message m,
//      cutting every number into bytes with >> and `as u8` (x >> k is x shifted right by k bits,
//      x / 2^k rounded down; `as u8` keeps the low 8 bits, x % 256). For at most 0xFFFF
//      messages, with seq + ms.len() in a u64, parsing that packet gives (seq, ms) back.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · parse
  1. Header. Fewer than 10 bytes: return None. seq is be of bytes [0..8): a helper
     read_u64_be(buf) whose ensures is v == be(buf@.subrange(0, 8)). Its body is
     reveal_with_fuel(be, 9), then the sum of the 8 bytes, each widened to u64 before it is
     multiplied by its weight 0x100_0000_0000_0000 … 0x100, 1 (cheatsheet table, "be of n bytes
     in exec code"). count is buf[8] * 256 + buf[9], each byte widened to u64 first. Helpers go
     below the function, outside BEGIN/END SPEC.
  2. The sequence check without overflow: return None when seq > 0xFFFF_FFFF_FFFF_FFFF - count.
  3. State: the result v: Vec<(u64, Msg)>, a ghost sequence acc: Seq<Msg> of the messages read
     so far, and off: usize = 10, where the next block starts. One loop: for i in 0..count.     R3
  4. Invariants, by role (loop isolation: the header facts must be restated):
       bounds        10 <= off <= buf.len()
       header        the bound seq + count <= 0xFFFF_FFFF_FFFF_FFFF, and count's value from
                     buf[8] and buf[9] (the early returns need it)
       lengths       v and acc both have i entries
       numbering     entry k of v is (seq + k, acc[k]): write it as two foralls, one per field
       framing       parse_blocks of the whole body buf@.subrange(10, ..) is "acc followed by
                     parse_blocks of the rest buf@.subrange(off, ..)": a match on the rest's
                     parse, Some(t) => Some(acc + t), None => None                              W1
  5. Each pass, with ghost rest = buf@.subrange(off, buf.len()):
       fewer than 2 bytes left          return None
       n = the block length, from buf[off] and buf[off + 1], widened to usize
       fewer than n bytes after it      return None (test buf.len() - off - 2 < n)
       decode the payload: the milestone decode_msg on the sub-slice
       &buf[off + 2..off + 2 + n]; None => return None. That return needs no =~=:
       spec_decode_msg gives None only through the payload's length and single bytes, and those
       are known element by element; only its Some case reads be of subranges.
       proof: two =~= that line up rest's payload and rest's tail with subranges of buf, then
       acc = acc.push(m)
       v.push((seq + i, m)); off = off + 2 + n                                            R1 R2 R3
  6. After the loop: return None unless off == buf.len() (bytes left over mean more blocks than
     count, or a broken one), else Some(v).
  7. The milestone decode_msg decodes a whole slice p as spec_decode_msg does: test
     p.len() == 14 (then the type byte b'A' and the side byte) or p.len() == 9 with
     p[0] == b'X'. Each u32 field is its 4 bytes, each widened to u32 before it is multiplied
     by its weight 0x100_0000, 0x1_0000, 0x100, 1 (a helper read_u32_be(p, i) saves writing it
     five times). Put reveal_with_fuel(be, 5) at the top of its body, not inside a branch.
  Checkpoints. Without either =~= of step 5: "invariant not satisfied at end of loop body" on
  the framing invariant, the only error. Without the push onto acc: the same error on
  acc.len() == i and on the forall about acc. Without the restated count: "postcondition not
  satisfied" at the return None for fewer than 2 bytes left, whose only ✘ line is the `false`
  under !(r is Some && true). Without the restated seq + count bound: "possible arithmetic
  underflow/overflow" on v.push((seq + i, m)), ✘ seq + i < 18446744073709551616. Without the
  check of step 6: "postcondition not satisfied" at Some(v), ✘ r is None. In decode_msg without
  the fuel: "postcondition not satisfied" on its ensures, with ✘ on each u32 field, such as
  r.0.0.order_ref =~= spec_decode_msg(old(p).view()).0.0.order_ref.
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

enum Msg {
    Add(AddOrder),
    Cancel { order_ref: u32, shares: u32 },
}

spec fn spec_decode_msg(p: Seq<u8>) -> Option<Msg> {
    if p.len() == 14 {
        match spec_decode(p) {
            Some(a) => Some(Msg::Add(a)),
            None => None,
        }
    } else if p.len() == 9 && p[0] == b'X' {
        Some(Msg::Cancel { order_ref: be(p.subrange(1, 5)) as u32, shares: be(p.subrange(5, 9)) as u32 })
    } else {
        None
    }
}

spec fn spec_encode_msg(m: Msg) -> Seq<u8> {
    match m {
        Msg::Add(a) => spec_encode(a),
        Msg::Cancel { order_ref: r, shares: q } => seq![
            b'X',
            (r >> 24u32) as u8, (r >> 16u32) as u8, (r >> 8u32) as u8, r as u8,
            (q >> 24u32) as u8, (q >> 16u32) as u8, (q >> 8u32) as u8, q as u8,
        ],
    }
}

spec fn parse_blocks(s: Seq<u8>) -> Option<Seq<Msg>>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(seq![])
    } else if s.len() < 2 {
        None
    } else {
        let n = s[0] * 256 + s[1];
        if s.len() < 2 + n {
            None
        } else {
            match spec_decode_msg(s.subrange(2, 2 + n)) {
                None => None,
                Some(m) => match parse_blocks(s.subrange(2 + n, s.len() as int)) {
                    None => None,
                    Some(t) => Some(seq![m] + t),
                },
            }
        }
    }
}

spec fn parse_packet(s: Seq<u8>) -> Option<(u64, Seq<Msg>)> {
    if s.len() < 10 {
        None
    } else {
        let seq = be(s.subrange(0, 8));
        let count = s[8] * 256 + s[9];
        if seq + count > 0xFFFF_FFFF_FFFF_FFFF {
            None
        } else {
            match parse_blocks(s.subrange(10, s.len() as int)) {
                Some(ms) if ms.len() == count => Some((seq as u64, ms)),
                _ => None,
            }
        }
    }
}

spec fn u16_bytes(x: u16) -> Seq<u8> {
    seq![(x >> 8u16) as u8, x as u8]
}

spec fn u64_bytes(x: u64) -> Seq<u8> {
    seq![
        (x >> 56u64) as u8, (x >> 48u64) as u8, (x >> 40u64) as u8, (x >> 32u64) as u8,
        (x >> 24u64) as u8, (x >> 16u64) as u8, (x >> 8u64) as u8, x as u8,
    ]
}

spec fn block(m: Msg) -> Seq<u8> {
    u16_bytes(spec_encode_msg(m).len() as u16) + spec_encode_msg(m)
}

spec fn blocks(ms: Seq<Msg>) -> Seq<u8>
    decreases ms.len(),
{
    if ms.len() == 0 { seq![] } else { block(ms[0]) + blocks(ms.drop_first()) }
}

spec fn encode_packet(seq: u64, ms: Seq<Msg>) -> Seq<u8> {
    u64_bytes(seq) + u16_bytes(ms.len() as u16) + blocks(ms)
}

fn parse(buf: &[u8]) -> (r: Option<Vec<(u64, Msg)>>)
    ensures
        match parse_packet(buf@) {
            None => r is None,
            Some((seq, ms)) => r matches Some(v) && v@.len() == ms.len()
                && forall|i: int| 0 <= i < ms.len() ==> v@[i].0 == seq + i && v@[i].1 == ms[i],
        },
// END SPEC
{
    if buf.len() < 10 {
        return None;
    }
    let seq = read_u64_be(buf);
    let count = (buf[8] as u64) * 256 + buf[9] as u64;
    // WHY: seq + count could overflow; 0xFFFF_FFFF_FFFF_FFFF - count cannot.
    if seq > 0xFFFF_FFFF_FFFF_FFFF - count {
        return None;
    }
    let mut v: Vec<(u64, Msg)> = Vec::new();
    let ghost mut acc: Seq<Msg> = seq![];
    let mut off: usize = 10;
    for i in 0..count
        invariant
            10 <= off <= buf.len(),
            seq + count <= 0xFFFF_FFFF_FFFF_FFFF,
            count == buf[8] * 256 + buf[9],
            v@.len() == i,
            acc.len() == i,
            // WHY: two foralls; one forall with both fields gets the trigger acc[k] and fails.
            forall|k: int| 0 <= k < i ==> v@[k].0 == seq + k,
            forall|k: int| 0 <= k < i ==> v@[k].1 == acc[k],
            parse_blocks(buf@.subrange(10, buf.len() as int)) == match parse_blocks(
                buf@.subrange(off as int, buf.len() as int),
            ) {
                Some(t) => Some(acc + t),
                None => None,
            },
    {
        let ghost rest = buf@.subrange(off as int, buf.len() as int);
        if buf.len() - off < 2 {
            return None;
        }
        let n = (buf[off] as usize) * 256 + buf[off + 1] as usize;
        if buf.len() - off - 2 < n {
            return None;
        }
        let m = match decode_msg(&buf[off + 2..off + 2 + n]) {
            Some(m) => m,
            None => return None,
        };
        proof {
            // WHY: parse_blocks(rest) reads rest.subrange(..), while decode_msg and the next
            // pass speak of buf@.subrange(..): as arguments of spec fns they need =~=.
            assert(rest.subrange(2, 2 + n) =~= buf@.subrange(off + 2, off + 2 + n));
            assert(rest.subrange(2 + n, rest.len() as int) =~= buf@.subrange(off + 2 + n, buf.len() as int));
            acc = acc.push(m);
        }
        v.push((seq + i, m));
        off = off + 2 + n;
    }
    // WHY: bytes left over: parse_blocks of them is None or adds messages beyond count.
    if off != buf.len() {
        return None;
    }
    Some(v)
}

fn read_u64_be(buf: &[u8]) -> (v: u64)
    requires
        8 <= buf.len(),
    ensures
        v == be(buf@.subrange(0, 8)),
{
    proof {
        // WHY: be of 8 bytes needs 8 unfoldings to reach be of no bytes, plus 1 for its value.
        reveal_with_fuel(be, 9);
    }
    (buf[0] as u64) * 0x100_0000_0000_0000 + (buf[1] as u64) * 0x1_0000_0000_0000
        + (buf[2] as u64) * 0x100_0000_0000 + (buf[3] as u64) * 0x1_0000_0000
        + (buf[4] as u64) * 0x100_0000 + (buf[5] as u64) * 0x1_0000 + (buf[6] as u64) * 0x100
        + buf[7] as u64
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

// MILESTONE (optional: change or delete)
// Decode one payload p, the whole slice: M240's decoder for both message types.
fn decode_msg(p: &[u8]) -> (r: Option<Msg>)
    ensures
        r == spec_decode_msg(p@),
{
    proof {
        // WHY: at the top level: fuel revealed in one if branch is missing on the other paths.
        reveal_with_fuel(be, 5);
    }
    if p.len() == 14 {
        if p[0] != b'A' {
            return None;
        }
        let side = if p[5] == b'B' {
            Side::Buy
        } else if p[5] == b'S' {
            Side::Sell
        } else {
            return None;
        };
        Some(Msg::Add(AddOrder {
            order_ref: read_u32_be(p, 1),
            side,
            shares: read_u32_be(p, 6),
            price: read_u32_be(p, 10),
        }))
    } else if p.len() == 9 && p[0] == b'X' {
        Some(Msg::Cancel { order_ref: read_u32_be(p, 1), shares: read_u32_be(p, 5) })
    } else {
        None
    }
}

/* SKELETON · round_trip
  1. Read the goal. Let s = encode_packet(seq, ms). parse_packet(s) reads be(s.subrange(0, 8)),
     s[8] * 256 + s[9] and parse_blocks(s.subrange(10, s.len())). Each must be shown to be
     seq, ms.len() and Some(ms).
  2. seq: assert s.subrange(0, 8) =~= u64_bytes(seq) (a subrange of a concatenation, as the
     argument of be), then a helper lemma be_u64_bytes(x) with ensures be(u64_bytes(x)) == x:
     reveal_with_fuel(be, 9) and R6's 8-byte bit_vector fact (x is the sum of its 8 cut bytes,
     each widened to u64 and multiplied by its weight 0x100_0000_0000_0000 … 0x100, 1).
     Helpers go below the function, outside BEGIN/END SPEC.                                  R4 R6
  3. count: the u16 fact for n = ms.len() as u16, by bit_vector. The requires make the cast
     exact.                                                                                     R6
  4. The blocks: assert s.subrange(10, s.len()) =~= blocks(ms), then the milestone
     blocks_round_trip(ms).                                                                     R4
  5. The milestones, bottom up:
       msg_round_trip   a match on m (both message types), then per u32 field one =~= of its
                        subrange with u32_bytes(x), and the lemma be(u32_bytes(x)) == x.
                        Both are yours to write below the function: u32_bytes is a spec fn
                        of the 4 cut bytes, like u64_bytes; the lemma is fuel 5 and R6's
                        u32 bit_vector fact                                                  R4 R6
       frame_lemma      parse_blocks unfolds once at block(m) + rest by itself. It needs the
                        u16 fact for the payload length, the payload and the tail as =~=
                        subranges, and msg_round_trip(m)                                  R4 R6 W2
       blocks_round_trip  induction on ms: the recursive call on ms.drop_first(), then
                        frame_lemma(ms[0], blocks(ms.drop_first()))                             R5
  Checkpoints. Each is "postcondition not satisfied" on the ensures of the lemma it is in, and
  the ✘ lines say which part is missing. Without the count fact: the only ✘ line is
  !(parse_packet(encode_packet(old(seq), old(ms))) is None), marked [rlimit exceeded] on some
  copies and not on others (same failure). Without the =~= for the blocks:
  ✘ parse_packet(encode_packet(old(seq), old(ms))).0.1 =~= old(ms). Without the =~= for the
  bytes [0..8): ✘ parse_packet(encode_packet(old(seq), old(ms))).0.0 =~= old(seq), marked
  [rlimit exceeded]. In blocks_round_trip without the recursive call, or without the
  frame_lemma call: ✘ parse_blocks(blocks(old(ms))).0 =~= old(ms). In frame_lemma, without the
  u16 fact or without either =~=: "postcondition not satisfied" on frame_lemma's ensures.
*/
// BEGIN SPEC
proof fn round_trip(seq: u64, ms: Seq<Msg>)
    requires
        ms.len() <= 0xFFFF,
        seq + ms.len() <= 0xFFFF_FFFF_FFFF_FFFF,
    ensures
        parse_packet(encode_packet(seq, ms)) == Some((seq, ms)),
// END SPEC
{
    let s = encode_packet(seq, ms);
    assert(s.subrange(0, 8) =~= u64_bytes(seq));
    be_u64_bytes(seq);
    let n = ms.len() as u16;
    assert((n >> 8u16) as u8 * 256 + (n as u8) == n) by (bit_vector);
    assert(s.subrange(10, s.len() as int) =~= blocks(ms));
    blocks_round_trip(ms);
}

proof fn be_u64_bytes(x: u64)
    ensures
        be(u64_bytes(x)) == x,
{
    reveal_with_fuel(be, 9);
    // WHY: >> and `as u8` have no arithmetic meaning for the solver; bit_vector supplies it.
    assert(x == ((x >> 56u64) as u8) as u64 * 0x100_0000_0000_0000
        + ((x >> 48u64) as u8) as u64 * 0x1_0000_0000_0000 + ((x >> 40u64) as u8) as u64 * 0x100_0000_0000
        + ((x >> 32u64) as u8) as u64 * 0x1_0000_0000 + ((x >> 24u64) as u8) as u64 * 0x100_0000
        + ((x >> 16u64) as u8) as u64 * 0x1_0000 + ((x >> 8u64) as u8) as u64 * 0x100
        + (x as u8) as u64) by (bit_vector);
}

spec fn u32_bytes(x: u32) -> Seq<u8> {
    seq![(x >> 24u32) as u8, (x >> 16u32) as u8, (x >> 8u32) as u8, x as u8]
}

proof fn be_u32_bytes(x: u32)
    ensures
        be(u32_bytes(x)) == x,
{
    reveal_with_fuel(be, 5);
    assert(x == ((x >> 24u32) as u8) as u32 * 0x100_0000 + ((x >> 16u32) as u8) as u32 * 0x1_0000
        + ((x >> 8u32) as u8) as u32 * 0x100 + (x as u8) as u32) by (bit_vector);
}

// MILESTONE (optional: change or delete)
// Decoding an encoded message gives it back.
proof fn msg_round_trip(m: Msg)
    ensures
        spec_decode_msg(spec_encode_msg(m)) == Some(m),
{
    let s = spec_encode_msg(m);
    match m {
        Msg::Add(a) => {
            assert(s.subrange(1, 5) =~= u32_bytes(a.order_ref));
            assert(s.subrange(6, 10) =~= u32_bytes(a.shares));
            assert(s.subrange(10, 14) =~= u32_bytes(a.price));
            be_u32_bytes(a.order_ref);
            be_u32_bytes(a.shares);
            be_u32_bytes(a.price);
        },
        Msg::Cancel { order_ref, shares } => {
            assert(s.subrange(1, 5) =~= u32_bytes(order_ref));
            assert(s.subrange(5, 9) =~= u32_bytes(shares));
            be_u32_bytes(order_ref);
            be_u32_bytes(shares);
        },
    }
}

// MILESTONE (optional: change or delete)
// One block in front of any bytes: parse_blocks reads the message and goes on with the rest.
proof fn frame_lemma(m: Msg, rest: Seq<u8>)
    ensures
        parse_blocks(block(m) + rest) == match parse_blocks(rest) {
            Some(t) => Some(seq![m] + t),
            None => None,
        },
{
    let p = spec_encode_msg(m);
    let s = block(m) + rest;
    let n = p.len() as u16;
    // WHY: the length bytes are (n >> 8) as u8 and n as u8; bit_vector reads them back as n.
    assert((n >> 8u16) as u8 * 256 + (n as u8) == n) by (bit_vector);
    assert(s.subrange(2, 2 + p.len() as int) =~= p);
    assert(s.subrange(2 + p.len() as int, s.len() as int) =~= rest);
    msg_round_trip(m);
}

// MILESTONE (optional: change or delete)
// The blocks of any messages parse back to those messages.
proof fn blocks_round_trip(ms: Seq<Msg>)
    ensures
        parse_blocks(blocks(ms)) == Some(ms),
    decreases ms.len(),
{
    if ms.len() > 0 {
        blocks_round_trip(ms.drop_first());
        frame_lemma(ms[0], blocks(ms.drop_first()));
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two halves. parse is W1 on the packet's blocks: a loop that keeps "acc, then parse_blocks
    of the rest" (W1), with two =~= per pass (R2) and a ghost push (R3). The header gives seq and
    count, and v numbers the messages from seq. round_trip lines up each part of the encoded
    packet with =~= (R4) and reads the numbers back by bit_vector (R6); the blocks go by
    induction (R5) over frame_lemma (W2).
H2. parse: restate the header facts in the invariant (seq + count <= 0xFFFF_FFFF_FFFF_FFFF and
    count == buf[8] * 256 + buf[9]); number v with two foralls, one per field; after the loop
    return None unless off == buf.len(). decode_msg is M240's decoder with a second message type.
    round_trip: s.subrange(0, 8) =~= u64_bytes(seq) and a lemma be(u64_bytes(x)) == x (fuel 9,
    one bit_vector assert), the u16 fact for ms.len() as u16, s.subrange(10, s.len()) =~=
    blocks(ms), then blocks_round_trip(ms). frame_lemma: the u16 fact for the payload length,
    the =~= of the payload and of the tail, msg_round_trip(m). blocks_round_trip: when
    ms.len() > 0, the recursive call and frame_lemma(ms[0], blocks(ms.drop_first())).
H3. The loop of parse, with ghost rest = buf@.subrange(off as int, buf.len() as int) in the body:
        for i in 0..count
            invariant 10 <= off <= buf.len(), seq + count <= 0xFFFF_FFFF_FFFF_FFFF,
                count == buf[8] * 256 + buf[9], v@.len() == i, acc.len() == i,
                forall|k: int| 0 <= k < i ==> v@[k].0 == seq + k,
                forall|k: int| 0 <= k < i ==> v@[k].1 == acc[k],
                parse_blocks(buf@.subrange(10, buf.len() as int)) == match parse_blocks(
                    buf@.subrange(off as int, buf.len() as int)) {
                    Some(t) => Some(acc + t),
                    None => None,
                },
    and after decode_msg:
        proof {
            assert(rest.subrange(2, 2 + n) =~= buf@.subrange(off + 2, off + 2 + n));
            assert(rest.subrange(2 + n, rest.len() as int)
                =~= buf@.subrange(off + 2 + n, buf.len() as int));
            acc = acc.push(m);
        }
    frame_lemma: let p = spec_encode_msg(m); let s = block(m) + rest; let n = p.len() as u16;
        assert((n >> 8u16) as u8 * 256 + (n as u8) == n) by (bit_vector);
        assert(s.subrange(2, 2 + p.len() as int) =~= p);
        assert(s.subrange(2 + p.len() as int, s.len() as int) =~= rest);
        msg_round_trip(m);
*/
