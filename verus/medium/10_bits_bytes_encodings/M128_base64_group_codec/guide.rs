/* Guide for M128 (Base64 group codec).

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
  - From a terminal: `tools/check-file verus/medium/10_bits_bytes_encodings/M128_base64_group_codec/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M128` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (Base16 hex digits, RFC 4648 §8,
not Base64; a 15-bit RGB555 pixel stored in two bytes).
Assumed: Verus basics (fn, requires/ensures, u8/u32, Option, spec fn, calling a helper fn), E109 (a narrowing cast,
`x >> 6 == x / 64` by (bit_vector), push the arm of an if / else if spec), M121 (requires on a
bit_vector assert).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// hex_char(v): the Base16 alphabet (RFC 4648 §8) for a digit v < 16: '0'..'9' for 0-9, 'A'..'F'
// for 10-15. is_hex(c): c is one of those 16 characters. hex_pair(b): the two hex digits of the
// byte b, high digit first.
pub open spec fn hex_char(v: u8) -> u8 {
    if v < 10 {
        (0x30 + v) as u8
    } else {
        (0x41 + (v - 10)) as u8
    }
}

pub open spec fn is_hex(c: u8) -> bool {
    (0x30 <= c <= 0x39) || (0x41 <= c <= 0x46)
}

pub open spec fn hex_pair(b: u8) -> (u8, u8) {
    (hex_char(b / 16), hex_char(b % 16))
}

// rgb555(hi, lo): a pixel stored as two bytes, high byte first. w = hi * 256 + lo; red is bits
// 10-14 of w, green bits 5-9 (it straddles the two bytes), blue bits 0-4 (bit 0 = least
// significant).
pub open spec fn rgb555(hi: u8, lo: u8) -> (u8, u8, u8) {
    let w = hi * 256 + lo;
    ((w / 1024) as u8, ((w / 32) % 32) as u8, (w % 32) as u8)
}

// ==== Part R ==================================================================================

// R1 · an Option helper `-> (r: Option<u8>)` and `let v = f(c)?;` in the caller. The helper's
// ensures is all the caller knows about its result: the body is not looked at. Its clause
// `r matches Some(v) ==> P(v)` says what a Some carries; `r is None <==> !Q(c)` says EXACTLY when
// it is None. In the caller, `?` is a return point: on None the caller returns None at once, and
// its ensures must hold there. After the line, r was Some, so Q(c) and P(v) are known. The None
// exits need the `==>` half of the `<==>`, the final Some needs the `<==` half.
fn hex_value(c: u8) -> (r: Option<u8>)
    ensures
        r matches Some(v) ==> hex_char(v) == c,  // ◀ R1
        r matches Some(v) ==> v < 16,
        r is None <==> !is_hex(c),  // ◀ R1
{
    if 0x30 <= c && c <= 0x39 {
        Some(c - 0x30)
    } else if 0x41 <= c && c <= 0x46 {
        Some(c - 0x41 + 10)
    } else {
        None
    }
}

fn r1_two_digits(c0: u8, c1: u8) -> (r: Option<(u8, u8)>)
    ensures
        r matches Some(t) ==> hex_char(t.0) == c0 && hex_char(t.1) == c1,
        r is None <==> !(is_hex(c0) && is_hex(c1)),
{
    // ? assert(is_hex(c0));
    let v0 = hex_value(c0)?;
    // ? assert(is_hex(c0) && v0 < 16);
    let v1 = hex_value(c1)?;
    Some((v0, v1))
}

// R2 · packing fields with `<<` and `|` changes the GOAL: `(a << 4) | b` is a * 16 + b only when
// b's bits stay below bit 4, i.e. b < 16. The ordinary solver knows nothing about `<<` or `|`;
// a bit_vector assert proves the sum form, and needs the definition of w and the bound on the
// LOWER field in its requires. (a needs no bound: any u8 shifted up by 4 still fits in a u32.)
fn r2_pack(a: u8, b: u8) -> (w: u32)
    requires
        b < 16,
    ensures
        w == a * 16 + b,
{
    let w = ((a as u32) << 4) | (b as u32);
    // ? assert(w == a * 16 + b);
    assert(w == a * 16 + b) by (bit_vector)
        requires
            w == ((a as u32) << 4) | (b as u32),  // ◀ R2
            b < 16,  // ◀ R2
            ;
    w
}

// R3 · a narrowing cast `x as u8` of a masked value changes the CONTEXT only when x < 256 is
// known: then `x as u8 == x`. The ordinary solver does not know that `w & 0xFF < 256`, so the
// cast's value is unknown until a bit_vector assert supplies the bound. (Two casts of equal
// values are equal without it: E109. A spec that does arithmetic on the cast byte, such as
// b * 256 + …, needs the bound.)
fn r3_low_byte(w: u32) -> (b: u8)
    ensures
        b as u32 == w & 0xFF,
{
    // ? assert(w & 0xFF < 256);
    assert(w & 0xFF < 256) by (bit_vector);  // ◀ R3
    (w & 0xFF) as u8
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: pack three 5-bit colour fields into two bytes, and prove that rgb555 of the
// result gives the fields back. The postcondition recomputes w from the BYTES (hi * 256 + lo)
// and cuts it with `/` and `%`, so one bit_vector assert states exactly that on the code's
// values: the masked low byte is below 256 (R3), the bytes repack to w, and w's `/` and `%`
// fields are r, g, b. Its requires: the definition of w, and a bound on each LOWER field (g, b),
// so that it does not spill into the field above. The top field r needs no line (R2), and the
// high byte w >> 8 needs no bound in the assert: the ordinary solver gets it from the repack
// line, w / 1024 == r and the requires r < 32.
fn w1_rgb555(r: u8, g: u8, b: u8) -> (p: (u8, u8))
    requires
        r < 32,
        g < 32,
        b < 32,
    ensures
        rgb555(p.0, p.1) == (r, g, b),
{
    let w: u32 = ((r as u32) << 10) | ((g as u32) << 5) | (b as u32);
    assert(w & 0xFF < 256 && (w >> 8) * 256 + (w & 0xFF) == w
        && w / 1024 == r && (w / 32) % 32 == g && w % 32 == b) by (bit_vector)
        requires
            w == ((r as u32) << 10) | ((g as u32) << 5) | (b as u32),  // ◀ W1
            g < 32,  // ◀ W1
            b < 32,  // ◀ W1
            ;
    ((w >> 8) as u8, (w & 0xFF) as u8)
}

// W2 · R1 + R2 + W1: decode two hex characters into one byte. Two `?` lines check the
// characters (R1), the digits are packed with `<<` and `|` (R2), and one bit_vector assert says
// that the packed byte, cut the way hex_pair cuts it, gives the digits back (W1).
fn w2_hex_decode(c0: u8, c1: u8) -> (r: Option<u8>)
    ensures
        r matches Some(b) ==> hex_pair(b) == (c0, c1),
        r is None <==> !(is_hex(c0) && is_hex(c1)),
{
    let v0 = hex_value(c0)?;
    let v1 = hex_value(c1)?;
    let b = (v0 << 4) | v1;
    assert(b / 16 == v0 && b % 16 == v1) by (bit_vector)
        requires
            b == (v0 << 4) | v1,  // ◀ W2
            v0 < 16,  // ◀ W2
            v1 < 16,  // ◀ W2
            ;
    Some(b)
}

} // verus!
