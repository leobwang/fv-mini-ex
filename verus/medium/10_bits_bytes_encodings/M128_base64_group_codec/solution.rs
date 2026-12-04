// M128 | Base64 group codec | 15-20 min | frozen RFC 4648 spec, alphabet inverse helper, Option decoder with ?, exact rejection, 24-bit packing, by (bit_vector) with requires, as u8 bounds
// GOAL
//   Base64 (RFC 4648 §4, standard alphabet, one group, no padding) writes 3 bytes b0 b1 b2 as
//   4 characters. n = b0 * 65536 + b1 * 256 + b2 is a 24-bit number (bit 0 = least significant);
//   its four 6-bit pieces, sextets, most significant first, are n / 262144 (bits 18-23),
//   (n / 4096) % 64, (n / 64) % 64 and n % 64. b64_char(v) maps a sextet v < 64 to a character:
//   'A'..'Z' for 0-25, 'a'..'z' for 26-51, '0'..'9' for 52-61, '+' for 62, '/' for 63.
//   is_b64(c): c is one of those 64 characters. enc_group(b0, b1, b2) is the 4 characters: the
//   encoder. Check values (given, proved): enc_group of "foo" is "Zm9v" (RFC 4648 §10), and
//   enc_group(0xFB, 0xEF, 0xFF) is "++//". Write the decoder: decode_group takes ANY 4 bytes and
//   returns Some((b0, b1, b2)) whose enc_group is exactly those 4 bytes, or None exactly when one
//   of them is not in the alphabet. (No exec encoder is asked: copying enc_group's `/`, `%` and
//   casts verifies with no proof at all, as in E109. The decoder has no such shortcut.)
//
// GUIDE
//   Entries R1–R3 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn b64_char(v: u8) -> u8 {
    if v < 26 {
        (0x41 + v) as u8
    } else if v < 52 {
        (0x61 + (v - 26)) as u8
    } else if v < 62 {
        (0x30 + (v - 52)) as u8
    } else if v == 62 {
        0x2B
    } else {
        0x2F
    }
}

spec fn is_b64(c: u8) -> bool {
    (0x41 <= c <= 0x5A) || (0x61 <= c <= 0x7A) || (0x30 <= c <= 0x39) || c == 0x2B || c == 0x2F
}

spec fn enc_group(b0: u8, b1: u8, b2: u8) -> (u8, u8, u8, u8) {
    let n = b0 * 65536 + b1 * 256 + b2;
    (
        b64_char((n / 262144) as u8),
        b64_char(((n / 4096) % 64) as u8),
        b64_char(((n / 64) % 64) as u8),
        b64_char((n % 64) as u8),
    )
}

proof fn enc_group_check_value()
    ensures
        enc_group(0x66, 0x6F, 0x6F) == (0x5Au8, 0x6Du8, 0x39u8, 0x76u8),
        enc_group(0xFB, 0xEF, 0xFF) == (0x2Bu8, 0x2Bu8, 0x2Fu8, 0x2Fu8),
{
    assert(enc_group(0x66, 0x6F, 0x6F) == (0x5Au8, 0x6Du8, 0x39u8, 0x76u8)) by (compute);
    assert(enc_group(0xFB, 0xEF, 0xFF) == (0x2Bu8, 0x2Bu8, 0x2Fu8, 0x2Fu8)) by (compute);
}
// END SPEC

/* SKELETON · decode_group
  1. A helper for the inverse alphabet: fn char_sextet(c: u8) -> (r: Option<u8>), a chain over
     the five ranges of is_b64 (c - 0x41, c - 0x61 + 26, c - 0x30 + 52, 62, 63, else None).
     Its ensures is all decode_group knows about it (the body is not looked at), so it must
     give three facts: on Some(v), v < 64 and b64_char(v) == c; and r is None <==> !is_b64(c),
     both directions (the None exits use one, the final Some the other).                      R1
  2. let v0 = char_sextet(c0)?; and the same for c1, c2, c3: each `?` returns None at once
     when its character is not in the alphabet. After the four lines, all four are.           R1
  3. Pack the sextets: n: u32 = (v0 << 18) | (v1 << 12) | (v2 << 6) | v3 (cast to u32 first).
     The bytes are n >> 16, (n >> 8) & 0xFF, n & 0xFF; return Some of the three, `as u8`.     R2
  4. Before the return: one bit_vector assert, all of these joined with && (7 conjuncts):
       the two masked bytes are below 256, so their `as u8` keeps the value                   R3
       the bytes repack to n: (n >> 16) * 65536 + ((n >> 8) & 0xFF) * 256 + (n & 0xFF) == n
       n's sextets, computed enc_group's way, are v0 .. v3: n / 262144 == v0, …               W1
     The top byte n >> 16 needs no bound of its own: the ordinary solver gets it from the
     repack line and n / 262144 == v0, with v0 < 64 from the helper. The postcondition speaks
     of enc_group of the DECODED bytes: state the spec's arithmetic on them, not the
     decoder's. Its requires (exactly 4):
       hypothesis                       why                                         entry
       the definition of n              the bit-vector solver sees no `let`         R2
       v1 < 64, v2 < 64, v3 < 64        each lower sextet stays out of the bits     W1
         (three lines)                  above it (they come from the helper)
     v0 needs no line: it is the top field, and any u8 shifted by 18 still fits in a u32 (R2).
  (A transliteration with enc_group's `/` and `%` and no assert runs out of resources.)
  Checkpoints. Without the step-4 assert: "postcondition not satisfied" on the Some clause,
  all four components ✘. Without any one of its four requires: "bitvector assertion not
  satisfied". Without the helper's `r is None <==> !is_b64(c)`: "postcondition not satisfied"
  on the None clause, pointing at the `?` lines. Without v < 64 in the helper's ensures:
  "requires not satisfied" on the v1 < 64 and v2 < 64 lines.
*/
// BEGIN SPEC
fn decode_group(c0: u8, c1: u8, c2: u8, c3: u8) -> (r: Option<(u8, u8, u8)>)
    ensures
        r matches Some(t) ==> enc_group(t.0, t.1, t.2) == (c0, c1, c2, c3),
        r is None <==> !(is_b64(c0) && is_b64(c1) && is_b64(c2) && is_b64(c3)),
// END SPEC
{
    let v0 = char_sextet(c0)?;
    let v1 = char_sextet(c1)?;
    let v2 = char_sextet(c2)?;
    let v3 = char_sextet(c3)?;
    let n: u32 = ((v0 as u32) << 18) | ((v1 as u32) << 12) | ((v2 as u32) << 6) | (v3 as u32);
    // WHY: `as u8` keeps a masked byte only if it is < 256, and enc_group recomputes n from the
    // decoded bytes, so the assert states the spec's arithmetic on them.
    assert((n >> 8) & 0xFF < 256 && n & 0xFF < 256
        && (n >> 16) * 65536 + ((n >> 8) & 0xFF) * 256 + (n & 0xFF) == n
        && n / 262144 == v0 && (n / 4096) % 64 == v1 && (n / 64) % 64 == v2 && n % 64 == v3) by (bit_vector)
        requires
            n == ((v0 as u32) << 18) | ((v1 as u32) << 12) | ((v2 as u32) << 6) | (v3 as u32),
            v1 < 64,
            v2 < 64,
            v3 < 64,
            ;
    Some(((n >> 16) as u8, ((n >> 8) & 0xFF) as u8, (n & 0xFF) as u8))
}

fn char_sextet(c: u8) -> (r: Option<u8>)
    ensures
        r matches Some(v) ==> v < 64 && b64_char(v) == c,
        r is None <==> !is_b64(c),
{
    if 0x41 <= c && c <= 0x5A {
        Some(c - 0x41)
    } else if 0x61 <= c && c <= 0x7A {
        Some(c - 0x61 + 26)
    } else if 0x30 <= c && c <= 0x39 {
        Some(c - 0x30 + 52)
    } else if c == 0x2B {
        Some(62)
    } else if c == 0x2F {
        Some(63)
    } else {
        None
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A small helper carries the inverse alphabet: char_sextet (character to Option of sextet).
    Its ensures is all the caller knows (R1). The rest is one bit_vector assert relating the
    shifts and masks to enc_group's `/` and `%`; its requires restate the `let` of n and the
    bounds it needs (R2).
H2. Four `?` lines (R1), pack the sextets into n (R2), then prove that the two masked bytes are
    < 256 (R3), that the three bytes repack to n, and that n's `/` and `%` sextets are v0 .. v3
    (W1, W2). char_sextet's ensures must say r is None <==> !is_b64(c), and v < 64 on Some.
H3. fn char_sextet(c: u8) -> (r: Option<u8>)
        ensures r matches Some(v) ==> v < 64 && b64_char(v) == c, r is None <==> !is_b64(c),
    let v0 = char_sextet(c0)?; … v3;
    let n: u32 = ((v0 as u32) << 18) | ((v1 as u32) << 12) | ((v2 as u32) << 6) | (v3 as u32);
    assert((n >> 8) & 0xFF < 256 && n & 0xFF < 256
           && (n >> 16) * 65536 + ((n >> 8) & 0xFF) * 256 + (n & 0xFF) == n
           && n / 262144 == v0 && (n / 4096) % 64 == v1 && (n / 64) % 64 == v2
           && n % 64 == v3) by (bit_vector)
        requires n == …the same…, v1 < 64, v2 < 64, v3 < 64, ;
    Some(((n >> 16) as u8, ((n >> 8) & 0xFF) as u8, (n & 0xFF) as u8))
*/
