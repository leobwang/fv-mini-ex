/* Guide for M241 (Encode/decode identity for Add Order).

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
  - From a terminal: `tools/check-file verus/medium/20_trading_systems/M241_add_order_round_trip/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M241` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Add Order, no base-256
fold).
Assumed: Verus basics (fn, requires/ensures, u8/u16/u32, Vec and v@, Seq and seq![..], spec fn,
proof fn, Option, structs) and M240 (reveal_with_fuel, subrange indexing).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// dec(s) = the number the digits s spell in base 10, most significant digit first (0 for no
// digits). It peels off the LAST element: dec(s) is defined from dec(s.drop_last()).
spec fn dec(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { dec(s.drop_last()) * 10 + s.last() }
}

// A 3-byte sensor record for Part W: a status byte b'Y' (ok) or b'N', then a u16 level,
// big-endian. spec_reading reads it (Some when the status byte is valid); spec_put writes it.
struct Reading {
    ok: bool,
    level: u16,
}

spec fn spec_reading(s: Seq<u8>) -> Option<Reading> {
    if s.len() >= 3 && (s[0] == b'Y' || s[0] == b'N') {
        Some(Reading { ok: s[0] == b'Y', level: (s[1] * 256 + s[2]) as u16 })
    } else {
        None
    }
}

spec fn spec_put(r: Reading) -> Seq<u8> {
    seq![if r.ok { b'Y' } else { b'N' }, (r.level >> 8u16) as u8, r.level as u8]
}

// ==== Part R ==================================================================================

// R1 · `out.push(b)` on a `&mut Vec<u8>` changes the CONTEXT: out@ becomes the previous out@ with
// b appended. In the ensures, old(out) is out as passed and final(out) is out at the return. An
// ensures `final(out)@ == old(out)@ + seq![..]` is compared element by element by itself, so
// pushing the same bytes, written the same way, in the same order, proves it.
fn r1_put2(x: u16, out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + seq![(x >> 8u16) as u8, x as u8],
{
    out.push((x >> 8u16) as u8);
    out.push(x as u8);  // ◀ R1
    // ? assert(out@ =~= old(out)@.push((x >> 8u16) as u8).push(x as u8));
    // ? assert((x & 0xffu16) as u8 == x as u8);
}

// R2 · `assert(t.subrange(a, b) =~= u);` changes the CONTEXT: t.subrange(a, b) == u becomes known.
// The verifier knows each element of a subrange (subrange(a, b)[k] == t[a + k]), and an `==`
// between sequences written in an assert is compared element by element. But when the subrange
// is the argument of a spec fn (dec(t.subrange(1, 4))), the goal is about dec's value, not about
// the sequence, and nothing makes it compare the elements: `=~=` asks for that first.
proof fn r2_part(x: u8, y: u8, z: u8)
    ensures
        dec(seq![9u8, x, y, z].subrange(1, 4)) == dec(seq![x, y, z]),
{
    // ? assert(seq![9u8, x, y, z].subrange(1, 4)[0] == x);
    assert(seq![9u8, x, y, z].subrange(1, 4) =~= seq![x, y, z]);  // ◀ R2
}

// R3 · `reveal_with_fuel(f, k);` changes the CONTEXT: from this line on, the recursive spec fn f
// unfolds up to k levels instead of 1. dec of 3 digits is 3 levels above dec of no digits, and
// that last value (0) is one more unfolding: fuel 4.
proof fn r3_fuel(s: Seq<u8>)
    requires
        s.len() == 3,
    ensures
        dec(s) == s[0] * 100 + s[1] * 10 + s[2],
{
    // ? assert(dec(s) == dec(s.drop_last()) * 10 + s[2]);
    reveal_with_fuel(dec, 4);  // ◀ R3
}

// R4 · `assert(F) by (bit_vector);` changes the GOAL, then the CONTEXT. `>>` and `as u8` are bit
// operations: the solver knows no arithmetic fact about them (not even x as u8 == x % 256). The
// bit-vector solver proves F about fixed-width integers, and afterwards F is known. Here F says
// that the high byte and the low byte of x, widened back and weighted 256 and 1, rebuild x.
proof fn r4_join(x: u16)
    ensures
        ((x >> 8u16) as u8) * 256 + (x as u8) == x,
{
    // ? assert(x as u8 == x % 256);
    // ? assert((x >> 8u16) == x / 256);
    assert(x == ((x >> 8u16) as u8) as u16 * 256 + (x as u8) as u16) by (bit_vector);  // ◀ R4
}

// R5 · `assert(F) by (bit_vector) requires A;` changes the GOAL LIST: A becomes a goal at that
// point (proved from what is known there), then F is proved from A alone. The bit-vector solver
// sees nothing else: not the function's requires, not earlier facts. So a fact about x that F
// needs goes into A. Here: x built from two bytes gives those bytes back.
proof fn r5_split(x: u16, b0: u8, b1: u8)
    requires
        x == b0 * 256 + b1,
    ensures
        (x >> 8u16) as u8 == b0,
        x as u8 == b1,
{
    // ? assert((x >> 8u16) as u8 == b0) by (bit_vector);
    assert((x >> 8u16) as u8 == b0 && x as u8 == b1) by (bit_vector) requires x == b0 as u16 * 256 + b1 as u16;  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R1: write a Reading after the bytes already in out. Each push mirrors one byte of
// spec_put, the status byte from an exec `if`.
fn w1_put(r: &Reading, out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + spec_put(*r),
{
    out.push(if r.ok { b'Y' } else { b'N' });  // ◀ W1
    out.push((r.level >> 8u16) as u8);
    out.push(r.level as u8);
}

// W2 · R4: reading what spec_put wrote gives the record back. The status byte and `ok` match by
// themselves; the level needs the bit_vector fact of R4. bit_vector cannot read a field
// (r.level), so the field is named x first.
proof fn w2_get_put(r: Reading)
    ensures
        spec_reading(spec_put(r)) == Some(r),
{
    let x = r.level;
    assert(x == ((x >> 8u16) as u8) as u16 * 256 + (x as u8) as u16) by (bit_vector);  // ◀ W2
}

// W3 · R5: 3 bytes that read as r are exactly spec_put(r). From the requires, r.level ==
// s[1] * 256 + s[2]; bit_vector cannot read s[k] either, so the bytes are named b0, b1 first.
proof fn w3_put_get(s: Seq<u8>, r: Reading)
    requires
        s.len() == 3,
        spec_reading(s) == Some(r),
    ensures
        spec_put(r) == s,
{
    let (b0, b1, x) = (s[1], s[2], r.level);
    assert((x >> 8u16) as u8 == b0 && x as u8 == b1) by (bit_vector) requires x == b0 as u16 * 256 + b1 as u16;  // ◀ W3
}

} // verus!
