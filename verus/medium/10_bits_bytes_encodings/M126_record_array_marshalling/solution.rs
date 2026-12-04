// M126 | Marshal an array of records | 15-20 min | big-endian record layout, enum tag, flatten invariant, subrange, drop_last, =~=, let ghost, exists witness
// GOAL
//   A record (Header) is a message kind (Data, Ack or Reset), a 16-bit length len and a 32-bit
//   sequence number seq. On the wire it takes 7 bytes in network byte order (big-endian: the most
//   significant byte first): ser(h) = [tag, len / 256, len % 256, seq / 2^24, (seq / 2^16) % 256,
//   (seq / 256) % 256, seq % 256], where tag is 0, 1, 2 for Data, Ack, Reset. An array of records
//   goes on the wire as the records' encodings back to back: ser_all(v). Check value (given,
//   proved): an Ack with len 0x0102 and seq 0x0A0B0C0D is [0x01, 0x01, 0x02, 0x0A, 0x0B, 0x0C, 0x0D].
//   serialize_all(v) returns ser_all(v). parse_header(s, b) is given (frozen, body included and
//   proved): it reads the record that starts at byte b and returns None exactly when its tag byte
//   s[b] is above 2. parse_all(s) reads a whole buffer: Some(v) only when ser_all(v) == s, and
//   None only when s.len() is not a multiple of 7 or some record i has a bad tag
//   (bad_tag_at(s, i): s[7 * i] > 2). So parse_all accepts exactly the buffers that serialize_all
//   can produce.
// BANNED: to_be_bytes, from_be_bytes, swap_bytes, u16_from_le_bytes, u32_from_le_bytes
//
// GUIDE
//   Entries R1–R7 and worked combinations W1, W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions to write have a SKELETON: the order in which those entries are used. The
//   given parse_header is entry R4 at work; read it, you do not change it.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
enum Kind {
    Data,
    Ack,
    Reset,
}

struct Header {
    kind: Kind,
    len: u16,
    seq: u32,
}

spec fn tag(k: Kind) -> u8 {
    match k {
        Kind::Data => 0,
        Kind::Ack => 1,
        Kind::Reset => 2,
    }
}

spec fn ser(h: Header) -> Seq<u8> {
    seq![
        tag(h.kind),
        (h.len / 256) as u8,
        (h.len % 256) as u8,
        (h.seq / 0x100_0000) as u8,
        ((h.seq / 0x1_0000) % 256) as u8,
        ((h.seq / 256) % 256) as u8,
        (h.seq % 256) as u8,
    ]
}

spec fn ser_all(v: Seq<Header>) -> Seq<u8>
    decreases v.len(),
{
    if v.len() == 0 { Seq::empty() } else { ser_all(v.drop_last()) + ser(v.last()) }
}

proof fn ser_check_value()
    ensures
        ser(Header { kind: Kind::Ack, len: 0x0102, seq: 0x0A0B_0C0D }) == seq![1u8, 0x01u8, 0x02u8, 0x0Au8, 0x0Bu8, 0x0Cu8, 0x0Du8],
{
    assert(ser(Header { kind: Kind::Ack, len: 0x0102, seq: 0x0A0B_0C0D }) == seq![1u8, 0x01u8, 0x02u8, 0x0Au8, 0x0Bu8, 0x0Cu8, 0x0Du8]) by (compute);
}
// END SPEC

/* SKELETON · serialize_all
  1. A new Vec r and one loop: for i in 0..v.len(). Each pass pushes the 7 bytes of ser(v[i]),
     in ser's order (R1). Write each byte exactly as ser writes it: the tag by a match on
     v[i].kind, the six others with ser's own `/`, `%` and `as u8`. They are then the same terms
     as in ser, and need no proof.                                                             R1
  2. The invariant: r holds the records done so far, back to back:
       r@ == ser_all(v@.subrange(0, i as int))                                                 W1
  3. In the body, after the pushes: ser_all peels off the LAST record, so unfold it on the
     longer prefix: the prefix of length i + 1 without its last record is the prefix of
     length i.                                                                                 R2
  4. After the loop the invariant speaks about v@.subrange(0, v.len()); turn that into v@.      R3
  Checkpoints. Without the R2 step: "invariant not satisfied at end of loop body" on the
  invariant. Without the invariant, or without the R3 step: "postcondition not satisfied" on
  r@ == ser_all(v@).
*/
// BEGIN SPEC
fn serialize_all(v: &Vec<Header>) -> (r: Vec<u8>)
    ensures
        r@ == ser_all(v@),
// END SPEC
{
    let mut r: Vec<u8> = Vec::new();
    for i in 0..v.len()
        invariant
            r@ == ser_all(v@.subrange(0, i as int)),
    {
        let h = &v[i];
        let t: u8 = match h.kind {
            Kind::Data => 0,
            Kind::Ack => 1,
            Kind::Reset => 2,
        };
        r.push(t);
        r.push((h.len / 256) as u8);
        r.push((h.len % 256) as u8);
        r.push((h.seq / 0x100_0000) as u8);
        r.push(((h.seq / 0x1_0000) % 256) as u8);
        r.push(((h.seq / 256) % 256) as u8);
        r.push((h.seq % 256) as u8);
        // WHY: ser_all peels the last record; without this the invariant is not maintained.
        assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));
    }
    assert(v@.subrange(0, v.len() as int) =~= v@);
    r
}

// Given: the per-record decoder, body included and frozen. Its proof is entry R4 at work: one
// bit_vector assert whose two requires restate the `let`s of len and seq. parse_all calls it.
// BEGIN SPEC
fn parse_header(s: &[u8], b: usize) -> (r: Option<Header>)
    requires
        b + 7 <= s.len(),
    ensures
        r matches Some(h) ==> ser(h) == s@.subrange(b as int, b + 7),
        r is None ==> s[b as int] > 2,
{
    let kind = if s[b] == 0 {
        Kind::Data
    } else if s[b] == 1 {
        Kind::Ack
    } else if s[b] == 2 {
        Kind::Reset
    } else {
        return None;
    };
    let (b1, b2, b3, b4, b5, b6) = (s[b + 1], s[b + 2], s[b + 3], s[b + 4], s[b + 5], s[b + 6]);
    let len: u16 = ((b1 as u16) << 8) | (b2 as u16);
    let seq: u32 = ((b3 as u32) << 24) | ((b4 as u32) << 16) | ((b5 as u32) << 8) | (b6 as u32);
    assert(len / 256 == b1 as u16 && len % 256 == b2 as u16 && seq / 0x100_0000 == b3 as u32 && (seq / 0x1_0000) % 256 == b4 as u32 && (seq / 256) % 256 == b5 as u32 && seq % 256 == b6 as u32) by (bit_vector)
        requires
            len == ((b1 as u16) << 8) | (b2 as u16),
            seq == ((b3 as u32) << 24) | ((b4 as u32) << 16) | ((b5 as u32) << 8) | (b6 as u32),
    ;
    Some(Header { kind, len, seq })
}
// END SPEC

/* SKELETON · parse_all
  1. If s.len() is not a multiple of 7: return None (the first half of the None clause).
  2. n = s.len() / 7 records, a new Vec v, and a while loop on i < n with decreases n - i.
  3. Invariants. Inside the loop the facts from before it are not known, so restate them (R5):
       n == s.len() / 7                       restated; with i < n it gives 7 * i + 7 <=      R5
                                              s.len(), parse_header's requires
       i <= n                                 so that i == n after the loop                   W2
       ser_all(v@) == s@.subrange(0, 7 * i)   v holds the first i records                     W2
  4. In the body, match parse_header(s, 7 * i):
       None    the tag of record i is bad, but the None clause is an `exists`: name its witness
               with assert(bad_tag_at(s@, i as int)); then return None.                        R6
       Some(h) push h onto v. ser_all peels off the last record: remember v@ in a `let ghost`
               before the push, and after it say that v@ without its last record is that.     R7
  5. After the loop i == n and 7 * n == s.len(): return Some(v). The invariant is then the Some
     clause; nothing to add.
  Checkpoints. Without the R6 assert: "postcondition not satisfied" on the None clause (✘ on the
  exists). Without the R7 assert: "invariant not satisfied at end of loop body" on the ser_all
  invariant. Without n == s.len() / 7: "precondition not satisfied" on the call,
  "possible arithmetic underflow/overflow" on 7 * i, and "postcondition not satisfied". Without
  i <= n, or without step 1: "postcondition not satisfied" on ser_all(v@) == s@.
*/
// BEGIN SPEC
spec fn bad_tag_at(s: Seq<u8>, i: int) -> bool {
    s[7 * i] > 2
}

fn parse_all(s: &[u8]) -> (r: Option<Vec<Header>>)
    ensures
        r matches Some(v) ==> ser_all(v@) == s@,
        r is None ==> s.len() % 7 != 0 || exists|i: int| 0 <= i < s.len() / 7 && #[trigger] bad_tag_at(s@, i),
// END SPEC
{
    if s.len() % 7 != 0 {
        return None;
    }
    let n = s.len() / 7;
    let mut v: Vec<Header> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            n == s.len() / 7,
            i <= n,
            ser_all(v@) == s@.subrange(0, 7 * i),
        decreases n - i,
    {
        match parse_header(s, 7 * i) {
            None => {
                // WHY: the verifier does not search for an `exists` witness; name it.
                assert(bad_tag_at(s@, i as int));
                return None;
            },
            Some(h) => {
                let ghost old_v = v@;
                v.push(h);
                assert(v@.drop_last() =~= old_v);
            },
        }
        i = i + 1;
    }
    Some(v)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. serialize_all is W1 with 7-byte records: push ser's bytes in order (R1), keep "r is the
    encoding of the prefix", unfold on the longer prefix (R2), and close with R3. parse_all is
    W2 with a 7-byte stride, calling the given parse_header where W2 calls r4_join, plus R6 for
    the bad-tag exit.
H2. serialize_all invariant: r@ == ser_all(v@.subrange(0, i as int)). parse_all invariants:
    n == s.len() / 7 (R5), i <= n, ser_all(v@) == s@.subrange(0, 7 * i). On None from
    parse_header, the witness is i (R6); on Some(h), the pushed v@ without its last element is
    the old v@ (R7).
H3. serialize_all body: push the tag (match), (h.len / 256) as u8, (h.len % 256) as u8,
        (h.seq / 0x100_0000) as u8, ((h.seq / 0x1_0000) % 256) as u8, ((h.seq / 256) % 256) as u8,
        (h.seq % 256) as u8; then assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));
        after the loop: assert(v@.subrange(0, v.len() as int) =~= v@);
    parse_all: None => { assert(bad_tag_at(s@, i as int)); return None; }
               Some(h) => { let ghost old_v = v@; v.push(h); assert(v@.drop_last() =~= old_v); }
*/
