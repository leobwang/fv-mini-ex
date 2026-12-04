/* Guide for M169 (Ethernet/IPv4/UDP flow key).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/14_packet_processing_and_networking/M169_ethernet_ipv4_udp_flow_key/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M169` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a made-up record with an
optional marker byte: no Ethernet, IPv4 or UDP fields, no big-endian reads).
Assumed: Verus basics (fn, requires/ensures, if/else and early return, u8/u16/usize, slices
and s@, spec fn, Option, structs).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Rec: a two-byte record, s[0] its kind (it must be below 8) and s[1] its value.
pub struct Rec {
    pub kind: u8,
    pub val: u8,
}

pub open spec fn rec_spec(s: Seq<u8>) -> Option<Rec> {
    if s.len() >= 2 && s[0] < 8 {
        Some(Rec { kind: s[0], val: s[1] })
    } else {
        None
    }
}

// at_spec: s[0] is a position h and s[1] the record's length t. The record is s[0 .. t), and any
// bytes of s after t are not part of it. The answer is the byte at h, which must lie in the
// record, after the two header bytes.
pub open spec fn at_spec(s: Seq<u8>) -> Option<u8> {
    if s.len() >= 2 && s[1] <= s.len() && 2 <= s[0] < s[1] {
        Some(s[s[0] as int])
    } else {
        None
    }
}

// item_spec (Part W): an optional marker byte 0xEE shifts the record by o = 1 byte. Then a control
// byte c (top 3 bits: a class, which must not be 0; low 5 bits: the position h of the value,
// counted from o) and a length byte t (the record is s[o .. o + t)). The value byte lies in the
// record, after its two header bytes. Like the exercise's spec, it reads s[0] and s[o] before any
// length condition: in a spec that is allowed (the read is then just some unknown value, and the
// length conjunct is false anyway), in exec code it is not.
pub struct Item {
    pub marked: bool,
    pub class: u8,
    pub val: u8,
}

pub open spec fn mark_len(s: Seq<u8>) -> int {
    if s[0] == 0xEE { 1 } else { 0 }
}

pub open spec fn item_spec(s: Seq<u8>) -> Option<Item> {
    let o = mark_len(s);
    if s.len() >= o + 2 && s[o] / 32 != 0 && o + s[o + 1] <= s.len() && 2 <= s[o] % 32 < s[o + 1] {
        Some(Item { marked: o == 1, class: (s[o] / 32) as u8, val: s[o + s[o] % 32] })
    } else {
        None
    }
}

// ==== Part R ==================================================================================

// R1 · an exec helper fn with `requires` and `ensures` changes the GOAL LIST at each call: the
// helper's `requires` (at the call's arguments) is a goal there, and afterwards its `ensures` is
// known, and nothing else about the result is. Inside the helper, the `requires` is known, which is
// what makes its reads safe. A read helper's `ensures` names the result in spec terms.
fn r1_sum2(s: &[u8], i: usize) -> (r: u16)
    requires
        i + 2 <= s.len(),  // ◀ R1
    ensures
        r == s@[i as int] + s@[i + 1],  // ◀ R1
{
    s[i] as u16 + s[i + 1] as u16
}

fn r1_call(s: &[u8]) -> (r: u16)
    requires
        s.len() >= 4,
    ensures
        r == s@[2] + s@[3],
{
    // ? r1_sum2(s, 3);
    r1_sum2(s, 2)
}

// R2 · `ensures r == spec(s@)` with an `Option` of a struct adds a GOAL at every return: a `None`
// must prove that spec(s@) is None, so each reason the spec rejects needs its own test and
// return; a `Some(Rec { .. })` must prove that the spec accepts and that every field is equal.
// When it fails, the ✔/✘ tree splits the equality into "is None", "is Some" and one line per field.
fn r2_exact(s: &[u8]) -> (r: Option<Rec>)
    ensures
        r == rec_spec(s@),
{
    // ? return None;
    if s.len() < 2 {
        return None;
    }
    if s[0] >= 8 { return None; }  // ◀ R2
    // ? return Some(Rec { kind: s[0], val: s[0] });
    Some(Rec { kind: s[0], val: s[1] })
}

// R3 · `if c { return None; }` changes the CONTEXT after it: the code below knows !c. So a read
// is safe once earlier tests imply it is in bounds, even through a chain: t <= s.len() and h < t
// give h < s.len(). Test a bound before the read it protects. The bound that matters is the one the
// spec states (h < t, inside the record), not merely "inside s": trailing bytes are not record.
fn r3_chain(s: &[u8]) -> (r: Option<u8>)
    ensures
        r == at_spec(s@),
{
    if s.len() < 2 { return None; }  // ◀ R3
    let h = s[0] as usize;
    let t = s[1] as usize;
    if t > s.len() {
        return None;
    }
    // ? assert(h < s.len());
    // ? if h < 2 || h >= s.len() { return None; } return Some(s[h]);
    if h < 2 || h >= t { return None; }  // ◀ R3
    // ? assert(h + 1 <= s.len());
    Some(s[h])
}

// R4 · exec `x >> k` and `x & m` have no arithmetic meaning outside `by (bit_vector)`, while `/` and
// `%` by a literal are exact for the main solver. A bit field written with a shift or a mask needs
// a bridge, `assert(x >> 5 == x / 32) by (bit_vector);`, which adds that fact to the CONTEXT. Fields
// written with `/` and `%` need nothing. Placeholder: a byte with a 3-bit class and a 5-bit count.
fn r4_fields(x: u8) -> (r: (u8, u8))
    ensures
        r.0 == x / 32,
        r.1 == x % 32,
{
    // ? assert(x & 0x1F == x % 32);
    // ? assert(x / 32 < 8 && x % 32 < 32);
    assert(x >> 5 == x / 32) by (bit_vector);  // ◀ R4
    assert(x & 0x1F == x % 32) by (bit_vector);  // ◀ R4
    (x >> 5, x & 0x1F)
}

// ==== Part W ==================================================================================

// W1 · R1–R3 with `/` and `%`: item_spec, a record with two layouts (with and without the marker).
//   1. A length test before the first read, which the spec does not state (R3).
//   2. The offset o, computed as the spec computes it; then one length test covers s[o], s[o + 1].
//   3. One rejecting test per remaining condition (R2): t against the bytes after o (no overflow),
//      then the value position against t, before the value is read (R3).
fn w1_item(s: &[u8]) -> (r: Option<Item>)
    ensures
        r == item_spec(s@),
{
    if s.len() < 1 { return None; }  // ◀ W1
    let o: usize = if s[0] == 0xEE { 1 } else { 0 };
    if s.len() < o + 2 { return None; }  // ◀ W1
    let c = s[o];
    let t = s[o + 1] as usize;
    let h = (c % 32) as usize;
    if c / 32 == 0 || t > s.len() - o { return None; }  // ◀ W1
    if h < 2 || h >= t { return None; }  // ◀ W1
    Some(Item { marked: o == 1, class: c / 32, val: s[o + h] })
}

} // verus!
