// E109 | UTF-8 encode one scalar | 2-3 min | frozen RFC 3629 spec, if/else if on code-point ranges, as u8 casts, push to a seq![] arm, by (bit_vector) with requires
// GOAL
//   UTF-8 (RFC 3629, shortest form only) writes a Unicode scalar value c in 1 to 4 bytes.
//   is_scalar(c): c <= 0x10FFFF and c is not a surrogate (0xD800..=0xDFFF). utf8(c) is the
//   encoding: 1 byte below 0x80, 2 below 0x800, 3 below 0x1_0000, else 4. The lead byte is a
//   prefix (none, 0xC0, 0xE0, 0xF0) plus the high bits of c; each continuation byte is 0x80
//   plus the next 6 bits. Return r with r@ == utf8(c). Check value (given, proved):
//   utf8(0x20AC) == [0xE2, 0x82, 0xAC], the euro sign.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · utf8_encode
  1. A new Vec r, then one if / else if chain with utf8's own cut points: c < 0x80, c < 0x800,
     c < 0x1_0000, else. In each branch utf8(c) is the arm with the same condition, and
     pushing that arm's bytes in order makes r@ equal to it.                                   R4
  2. Write the bytes with shifts and masks, as real encoders do: a lead byte is its prefix
     OR-ed with c shifted right (`(0xC0 | (c >> 6)) as u8`), a continuation byte is 0x80
     OR-ed with 6 bits of c (`(0x80 | (c & 0x3F)) as u8`). utf8 casts the `/` and `%` form
     of the same values, and two casts of equal values are equal: no bound needed.            R1
  3. In each multi-byte branch, before the pushes: one bit_vector assert saying that every
     byte's shift-and-mask value equals its `/` and `%` value in utf8 (R2), with the branch's
     bound in the assert's own `requires` (R3). In the last branch the bound is
     c <= 0x10FFFF, from is_scalar.                                                         R2 R3
  (Copying utf8's `/`, `%` and casts verbatim also verifies, with no assert at all: the two
  sides are then the same terms. Step 3 is the price of shifts and masks.)
  Checkpoints. Without a branch's R2 assert: "postcondition not satisfied" on r@ == utf8(c).
  Without the assert's `requires`: "bitvector assertion not satisfied".
*/
// BEGIN SPEC
spec fn is_scalar(c: u32) -> bool {
    c <= 0x10FFFF && !(0xD800 <= c <= 0xDFFF)
}

spec fn utf8(c: u32) -> Seq<u8> {
    if c < 0x80 {
        seq![c as u8]
    } else if c < 0x800 {
        seq![(0xC0 + c / 64) as u8, (0x80 + c % 64) as u8]
    } else if c < 0x1_0000 {
        seq![(0xE0 + c / 4096) as u8, (0x80 + (c / 64) % 64) as u8, (0x80 + c % 64) as u8]
    } else {
        seq![
            (0xF0 + c / 262144) as u8,
            (0x80 + (c / 4096) % 64) as u8,
            (0x80 + (c / 64) % 64) as u8,
            (0x80 + c % 64) as u8,
        ]
    }
}

proof fn utf8_check_value()
    ensures utf8(0x20AC) == seq![0xE2u8, 0x82u8, 0xACu8],
{
    assert(utf8(0x20AC) == seq![0xE2u8, 0x82u8, 0xACu8]) by (compute);
}

fn utf8_encode(c: u32) -> (r: Vec<u8>)
    requires is_scalar(c),
    ensures r@ == utf8(c),
// END SPEC
{
    let mut r: Vec<u8> = Vec::new();
    if c < 0x80 {
        r.push(c as u8);
    } else if c < 0x800 {
        assert((0xC0 | (c >> 6)) == 0xC0 + c / 64 && (0x80 | (c & 0x3F)) == 0x80 + c % 64)
            by (bit_vector) requires c < 0x800;
        r.push((0xC0 | (c >> 6)) as u8);
        r.push((0x80 | (c & 0x3F)) as u8);
    } else if c < 0x1_0000 {
        assert((0xE0 | (c >> 12)) == 0xE0 + c / 4096 && (0x80 | ((c >> 6) & 0x3F)) == 0x80 + (c / 64) % 64
            && (0x80 | (c & 0x3F)) == 0x80 + c % 64) by (bit_vector) requires c < 0x1_0000;
        r.push((0xE0 | (c >> 12)) as u8);
        r.push((0x80 | ((c >> 6) & 0x3F)) as u8);
        r.push((0x80 | (c & 0x3F)) as u8);
    } else {
        // WHY: the bound comes from is_scalar; without it 0xF0 | (c >> 18) overlaps the prefix.
        assert((0xF0 | (c >> 18)) == 0xF0 + c / 262144 && (0x80 | ((c >> 12) & 0x3F)) == 0x80 + (c / 4096) % 64
            && (0x80 | ((c >> 6) & 0x3F)) == 0x80 + (c / 64) % 64 && (0x80 | (c & 0x3F)) == 0x80 + c % 64)
            by (bit_vector) requires c <= 0x10FFFF;
        r.push((0xF0 | (c >> 18)) as u8);
        r.push((0x80 | ((c >> 12) & 0x3F)) as u8);
        r.push((0x80 | ((c >> 6) & 0x3F)) as u8);
        r.push((0x80 | (c & 0x3F)) as u8);
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Mirror utf8: the same four-way if / else if, and push each arm's bytes in order, lead byte
    first (R4, W1).
H2. With shifts and masks, add one bit_vector assert per multi-byte branch equating them with
    utf8's `/` and `%` values (R2); its `requires` restates the branch's bound (R3), because the
    bit-vector solver sees nothing else.
H3. 2-byte branch: assert((0xC0 | (c >> 6)) == 0xC0 + c / 64 && (0x80 | (c & 0x3F)) == 0x80 + c % 64)
        by (bit_vector) requires c < 0x800;
    then push (0xC0 | (c >> 6)) as u8 and (0x80 | (c & 0x3F)) as u8. The 3- and 4-byte branches
    have the same shape (shifts 12 and 18, bounds c < 0x1_0000 and c <= 0x10FFFF).
*/
