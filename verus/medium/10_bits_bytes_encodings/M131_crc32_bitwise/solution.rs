// M131 | CRC-32, bit by bit | 10-15 min | front-peeled spec recursion, remaining-work invariant, exec if mirroring a spec test, nested loops
// GOAL
//   CRC-32/ISO-HDLC (the CRC of zlib, PNG and Ethernet) of a byte string, one bit at a time. The
//   register c is a u32; bit 0 is its least significant bit, and bits are consumed LSB first.
//   The generator polynomial x^32 + x^26 + ... + x + 1 over GF(2) (coefficients 0 or 1, added by
//   xor) has the low coefficients 0x04C11DB7 (bit i = coefficient of x^i); since bits are consumed
//   LSB first, the code uses that word bit-reversed ("reflected"): 0xEDB88320.
//   crc_step(c): shift c right by one; if the bit shifted out was 1, xor 0xEDB88320.
//   crc_bits(c, k): k steps, defined by peeling the FIRST step: crc_bits(c, 0) = c and
//   crc_bits(c, k) = crc_bits(crc_step(c), k - 1). crc_byte(c, b): xor the byte b into the low 8
//   bits of c, then 8 steps. crc_raw(c, s): crc_byte for each byte of s in order (peeling the
//   LAST byte). crc32(s): crc_raw from 0xFFFFFFFF, then xor 0xFFFFFFFF. Return crc32(data@).
//   Check value (given, proved by (compute)): crc32 of the ASCII bytes "123456789" (0x31..0x39)
//   is 0xCBF43926, and crc32 of no bytes is 0.
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · crc32_bitwise
  1. The register c: u32, starting at 0xFFFF_FFFF, and an outer loop over the bytes,
     for i in 0..data.len(). Its invariant: c is crc_raw from 0xFFFF_FFFF of the prefix read so
     far, data@.subrange(0, i as int).                                                        W1
  2. Outer body, before c changes:
       unfold crc_raw one byte on the longer prefix (crc_raw peels the LAST byte)             R5
       name c's value at the start of this byte, c0 (optional: let ghost c0 = c; or write
       the outer invariant's crc_raw(...) in its place)                                       R4
     Then read the byte b = data[i] and xor it in: c = c ^ (b as u32).
  3. Inner loop, for k in 0..8u32: one crc_step per pass, as an exec `if` with crc_step's own
     test c & 1 == 1, and in each branch the same expression as crc_step's (no bit_vector).    R1
     Its invariant is REMAINING work (crc_bits peels the FIRST step):                         R3
       crc_bits(c, (… - k) as nat) == …     the steps still to come, applied to the current
                                            c, give this byte's answer, crc_byte(c0, b),
                                            with c0 from BEFORE the xor (R4)
     The done-work form, c == crc_bits(…, k as nat), is true but not kept by a pass (R2).
     After the inner loop the facts about c0 and b are known again, so the outer invariant
     is kept.
  4. After the outer loop: turn data@.subrange(0, data.len() as int) into data@ (W1), then
     return c ^ 0xFFFF_FFFF.
  Checkpoints. Without the R5 step, or without the inner invariant: "invariant not satisfied at
  end of loop body" on the outer invariant. With the done-work inner invariant, or with the
  test c % 2 == 1 instead of c & 1 == 1: "invariant not satisfied at end of loop body" on the
  inner invariant. With c0 taken after the xor: "invariant not satisfied before loop" on the
  inner invariant (and the outer one fails at the end of the body). Without the step that turns the prefix into data@, or without the final
  xor: "postcondition not satisfied" on r == crc32(data@).
*/
// BEGIN SPEC
spec fn crc_step(c: u32) -> u32 {
    if c & 1 == 1 { (c >> 1) ^ 0xEDB8_8320 } else { c >> 1 }
}

spec fn crc_bits(c: u32, k: nat) -> u32
    decreases k,
{
    if k == 0 { c } else { crc_bits(crc_step(c), (k - 1) as nat) }
}

spec fn crc_byte(c: u32, b: u8) -> u32 {
    crc_bits(c ^ (b as u32), 8)
}

spec fn crc_raw(c: u32, s: Seq<u8>) -> u32
    decreases s.len(),
{
    if s.len() == 0 { c } else { crc_byte(crc_raw(c, s.drop_last()), s.last()) }
}

spec fn crc32(s: Seq<u8>) -> u32 {
    crc_raw(0xFFFF_FFFF, s) ^ 0xFFFF_FFFF
}

proof fn crc32_check_value()
    ensures
        crc32(seq![0x31u8, 0x32u8, 0x33u8, 0x34u8, 0x35u8, 0x36u8, 0x37u8, 0x38u8, 0x39u8]) == 0xCBF4_3926u32,
        crc32(Seq::<u8>::empty()) == 0u32,
{
    assert(crc32(seq![0x31u8, 0x32u8, 0x33u8, 0x34u8, 0x35u8, 0x36u8, 0x37u8, 0x38u8, 0x39u8]) == 0xCBF4_3926u32) by (compute);
    assert(crc32(Seq::<u8>::empty()) == 0u32) by (compute);
}

fn crc32_bitwise(data: &[u8]) -> (r: u32)
    ensures r == crc32(data@),
// END SPEC
{
    let mut c: u32 = 0xFFFF_FFFF;
    for i in 0..data.len()
        invariant
            c == crc_raw(0xFFFF_FFFF, data@.subrange(0, i as int)),
    {
        assert(data@.subrange(0, i + 1).drop_last() =~= data@.subrange(0, i as int));
        // WHY: a short name for the register before the xor; crc_raw(0xFFFF_FFFF, the prefix)
        // in its place verifies too.
        let ghost c0 = c;
        let b = data[i];
        c = c ^ (b as u32);
        for k in 0..8u32
            invariant
                // WHY: remaining work. crc_bits unfolds at the front, so one pass (c becomes
                // crc_step(c)) keeps it; the done-work form c == crc_bits(c0 ^ b, k) would need
                // a lemma by induction to add a step at the end.
                crc_bits(c, (8 - k) as nat) == crc_byte(c0, b),
        {
            // WHY: crc_step's own test and expressions, so no bit_vector is needed.
            if c & 1 == 1 {
                c = (c >> 1) ^ 0xEDB8_8320;
            } else {
                c = c >> 1;
            }
        }
    }
    assert(data@.subrange(0, data.len() as int) =~= data@);
    c ^ 0xFFFF_FFFF
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two loops: bytes outside (W1's shape, with crc_raw instead of mix), 8 bit steps inside
    (W2's shape, with crc_step instead of rot). The inner loop's invariant must be remaining
    work (R3), because crc_bits unfolds at the front (R2).
H2. Outer invariant c == crc_raw(0xFFFF_FFFF, data@.subrange(0, i as int)), with the R5 unfold at
    the top of the body. Name the register before the xor, e.g. let ghost c0 = c (R4); the inner
    invariant then says that 8 - k more steps from c give crc_byte(c0, b). Mirror crc_step's
    `if` exactly (R1). After the outer loop, =~= the full prefix to data@ and apply the xorout.
H3. let mut c: u32 = 0xFFFF_FFFF;
    for i in 0..data.len()
        invariant c == crc_raw(0xFFFF_FFFF, data@.subrange(0, i as int)),
    {   assert(data@.subrange(0, i + 1).drop_last() =~= data@.subrange(0, i as int));
        let ghost c0 = c;  let b = data[i];  c = c ^ (b as u32);
        for k in 0..8u32
            invariant crc_bits(c, (8 - k) as nat) == crc_byte(c0, b),
        {   if c & 1 == 1 { c = (c >> 1) ^ 0xEDB8_8320; } else { c = c >> 1; }   }
    }
    assert(data@.subrange(0, data.len() as int) =~= data@);
    c ^ 0xFFFF_FFFF
*/
