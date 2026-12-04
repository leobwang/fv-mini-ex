// M169 | Ethernet/IPv4/UDP flow key | 15-20 min | Option of a struct, exact-equality ensures, helper fn contracts, bounds tests before reads, data-dependent offsets, / and % bit fields, be32
// GOAL
//   Parse the flow key of a received frame b, the way a switch or NIC classifies a UDP packet;
//   b@ is b as a Seq<u8>. Subset: Ethernet II (RFC 894: destination 6 bytes, source 6, ethertype
//   2) with at most one IEEE 802.1Q tag (ethertype 0x8100, a 2-byte TCI whose low 12 bits are
//   the VLAN ID, then the inner ethertype); ethertype 0x0800, IPv4 (RFC 791) with version 4, a
//   header of IHL >= 5 32-bit words (options are skipped, not read), not a fragment (MF flag
//   clear, fragment offset 0), and protocol 17, UDP (RFC 768). No IPv4 checksum test, no QinQ,
//   no IPv6. Fields are big-endian (be16, be32). valid(b) lists every condition; bytes past the
//   IPv4 total length are Ethernet padding, not packet. Return exactly parse_spec(b@): None for
//   every other input, and never panic. be32 is this topic's 32-bit field; later problems reuse it.
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · parse_flow
  Every return proves r == parse_spec(b@): a None return proves that valid(b@) fails, and the
  Some return proves valid(b@) and every field of the FlowKey.                                 R2
  1. Outside the spec, two read helpers: a 16-bit and a 32-bit big-endian read at offset i.
     Each requires that its bytes lie in b and ensures that its result is be16 / be32 there.   R1
  2. Ethernet. valid has no conjunct "b has 14 bytes" (it fails anyway when b is shorter),
     but the ethertype read needs them: reject a shorter b first. Then the tag test and the
     header length l2, computed as the spec computes them.                                     R3
  3. One length test then covers the inner ethertype and the 20-byte fixed IPv4 header;
     reject unless the ethertype at l2 - 2 is 0x0800.                                          R3
  4. IPv4: version and IHL from the first byte with / and % (masks need R4), the total length,
     the flags/offset word and the protocol byte. Reject on each failed conjunct of valid.
     Write each test so it cannot overflow or underflow: compare the total length with the
     bytes after l2, and 4 * IHL with the total length before you subtract them.               R2 R4
  5. UDP starts at l2 + 4 * IHL. Its length field (UDP bytes 4-5) may be read only after a
     test that those bytes lie inside the IPv4 packet; testing that the whole 8-byte UDP
     header fits is the natural choice. valid does not state that test, but its last conjunct
     implies it. Then check the UDP length against the space the IPv4 total length leaves,
     not against the bytes left in b.                                                          R3
  6. Return Some(FlowKey { .. }): the VLAN ID (TCI % 4096) only when tagged, the addresses, the
     ports, and the payload's offset and length.                                               R2
  Checkpoints (try them on a copy with tools/check-file <copy>). Without the 14-byte test:
  "precondition not satisfied" on the ethertype read (with an index b[12] instead of a helper:
  "precondition not met: index in bounds for this access"). Without the UDP-header test: the
  same, on the UDP length read. Without the test of 4 * IHL against the total length: "possible
  arithmetic underflow/overflow" on the subtraction. With the UDP length checked against the
  bytes left in b: "postcondition not satisfied", tree `parse_spec(old(b).view()) is Some ✘`.
  Without % 4096: "postcondition not satisfied", tree `r.0.vlan.0 =~= … ✘`. Without the 16-bit
  helper's ensures: "postcondition not satisfied" in the 32-bit helper and at the `return None`
  exits, with the note "function body check: not all errors may have been reported".
*/
// BEGIN SPEC
spec fn be16(b: Seq<u8>, i: int) -> int {
    b[i] * 256 + b[i + 1]
}

spec fn be32(b: Seq<u8>, i: int) -> int {
    be16(b, i) * 0x1_0000 + be16(b, i + 2)
}

pub struct FlowKey {
    pub vlan: Option<u16>,
    pub src_ip: u32,
    pub dst_ip: u32,
    pub src_port: u16,
    pub dst_port: u16,
    pub payload_off: usize,
    pub payload_len: usize,
}

spec fn tagged(b: Seq<u8>) -> bool {
    be16(b, 12) == 0x8100
}

spec fn l2_len(b: Seq<u8>) -> int {
    if tagged(b) { 18 } else { 14 }
}

spec fn ihl(b: Seq<u8>) -> int {
    b[l2_len(b)] as int % 16
}

spec fn ip_total(b: Seq<u8>) -> int {
    be16(b, l2_len(b) + 2)
}

spec fn frag_word(b: Seq<u8>) -> int {
    be16(b, l2_len(b) + 6)
}

spec fn udp_off(b: Seq<u8>) -> int {
    l2_len(b) + 4 * ihl(b)
}

spec fn udp_len(b: Seq<u8>) -> int {
    be16(b, udp_off(b) + 4)
}

spec fn valid(b: Seq<u8>) -> bool {
    &&& b.len() >= l2_len(b) + 20
    &&& be16(b, l2_len(b) - 2) == 0x0800
    &&& b[l2_len(b)] / 16 == 4
    &&& ihl(b) >= 5
    &&& 4 * ihl(b) <= ip_total(b)
    &&& l2_len(b) + ip_total(b) <= b.len()
    &&& (frag_word(b) / 8192) % 2 == 0
    &&& frag_word(b) % 8192 == 0
    &&& b[l2_len(b) + 9] == 17
    &&& 8 <= udp_len(b) <= ip_total(b) - 4 * ihl(b)
}

spec fn parse_spec(b: Seq<u8>) -> Option<FlowKey> {
    if valid(b) {
        Some(FlowKey {
            vlan: if tagged(b) { Some((be16(b, 14) % 4096) as u16) } else { None },
            src_ip: be32(b, l2_len(b) + 12) as u32,
            dst_ip: be32(b, l2_len(b) + 16) as u32,
            src_port: be16(b, udp_off(b)) as u16,
            dst_port: be16(b, udp_off(b) + 2) as u16,
            payload_off: (udp_off(b) + 8) as usize,
            payload_len: (udp_len(b) - 8) as usize,
        })
    } else {
        None
    }
}

fn parse_flow(b: &[u8]) -> (r: Option<FlowKey>)
    ensures
        r == parse_spec(b@),
// END SPEC
{
    let n = b.len();
    // WHY: valid has no "14 bytes" conjunct (it is false anyway for a shorter b), but the
    // ethertype read below needs those bytes.
    if n < 14 {
        return None;
    }
    let tag = rd16(b, 12) == 0x8100;
    let l2: usize = if tag { 18 } else { 14 };
    if n < l2 + 20 || rd16(b, l2 - 2) != 0x0800 {
        return None;
    }
    let vi = b[l2];
    let hl = 4 * (vi % 16) as usize;
    let total = rd16(b, l2 + 2) as usize;
    let frag = rd16(b, l2 + 6);
    // WHY: `total > n - l2`, not `l2 + total > n`, is the habit (here both are safe); and
    // `hl > total` comes before any `total - hl`.
    if vi / 16 != 4 || hl < 20 || hl > total || total > n - l2 {
        return None;
    }
    if (frag / 8192) % 2 != 0 || frag % 8192 != 0 || b[l2 + 9] != 17 {
        return None;
    }
    // WHY: not a conjunct of valid (8 <= udp_len <= total - hl implies it), but without it the
    // UDP length read is not known to be inside b (6 would do; 8 is the whole header).
    if total - hl < 8 {
        return None;
    }
    let u = l2 + hl;
    let ulen = rd16(b, u + 4) as usize;
    // WHY: against total - hl, not n - u: bytes past the IPv4 total length are padding.
    if ulen < 8 || ulen > total - hl {
        return None;
    }
    let vlan = if tag { Some(rd16(b, 14) % 4096) } else { None };
    Some(FlowKey {
        vlan,
        src_ip: rd32(b, l2 + 12),
        dst_ip: rd32(b, l2 + 16),
        src_port: rd16(b, u),
        dst_port: rd16(b, u + 2),
        payload_off: u + 8,
        payload_len: ulen - 8,
    })
}

fn rd16(b: &[u8], i: usize) -> (r: u16)
    requires
        i + 2 <= b.len(),
    ensures
        r == be16(b@, i as int),
{
    (b[i] as u16) * 256 + b[i + 1] as u16
}

fn rd32(b: &[u8], i: usize) -> (r: u32)
    requires
        i + 4 <= b.len(),
    ensures
        r == be32(b@, i as int),
{
    (rd16(b, i) as u32) * 0x1_0000 + rd16(b, i + 2) as u32
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Mirror valid in exec code, one rejecting test per conjunct (R2), but order the tests so
    every read comes after a length test that covers it (R3). Two read helpers with contracts
    keep the reads short (R1). W1 in the guide is the same shape on a smaller record.
H2. Two tests are not conjuncts of valid: b.len() >= 14 before the ethertype, and
    total - 4 * IHL >= 8 before the UDP length (>= 6 would do: the length is UDP bytes 4-5).
    Compare total with n - l2 (n = b.len()), and test 4 * IHL > total before computing
    total - 4 * IHL. Use / 16, % 16, / 8192 and % 8192.
H3. fn rd16(b: &[u8], i: usize) -> (r: u16) requires i + 2 <= b.len() ensures r == be16(b@, i as int)
        { (b[i] as u16) * 256 + b[i + 1] as u16 }        (rd32 likewise, from two rd16 calls)
    if n < 14 { return None; }
    let tag = rd16(b, 12) == 0x8100;  let l2: usize = if tag { 18 } else { 14 };
    if n < l2 + 20 || rd16(b, l2 - 2) != 0x0800 { return None; }
    let vi = b[l2];  let hl = 4 * (vi % 16) as usize;  let total = rd16(b, l2 + 2) as usize;
    if vi / 16 != 4 || hl < 20 || hl > total || total > n - l2 { return None; }
    …the flags/offset and protocol tests…;  if total - hl < 8 { return None; }
    let u = l2 + hl;  let ulen = rd16(b, u + 4) as usize;
    …the two UDP length tests (H2's bound, R3), then Some(FlowKey { .. })…
*/
