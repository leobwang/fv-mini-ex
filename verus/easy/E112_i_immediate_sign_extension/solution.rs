// E112 | Sign-extend the I-type immediate | 2-3 min | signed() convention, u32/i32 casts in bit_vector, arithmetic shift, conditional bit_vector fact
// GOAL
//   w is a 32-bit RV32I instruction word (RISC-V Unprivileged ISA 20191213; I-type format only).
//   Its immediate imm[11:0] is the 12-bit field w >> 20 (bits 31..20, a value 0..4095), read as
//   two's complement: the field minus 4096 when its top bit, bit 31 of w, is 1. signed(x) is the
//   two's-complement value of a u32 x: x if x < 2^31, else x - 2^32. The decoder's trick
//   i_imm_hw(w) reads w as an i32, shifts it right 20 places arithmetically (copying the sign
//   bit into the top 20 bits) and reads the result back as a u32. Prove that its signed value
//   is the immediate.
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The proof fn below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · i_imm_meaning
  1. Case w < 2^31 (the sign bit is 0): w as i32 fits, so the cast is exact, and the ordinary
     solver proves this case by itself. Nothing to write.                                     R1
  2. Case w >= 2^31: w as i32 does not fit, and only the bit-vector solver knows what the cast
     and the arithmetic shift give. Write one bit-vector fact, guarded by the case (R2): what
     i_imm_hw(w) is in terms of the field w >> 20u32, the field with the 20 sign-fill bits
     above it. Write those bits as a sum, not an OR, so the ordinary solver can use the fact
     (R3). A cast `as u32` inside the fact would need a range fact as well (R4).               R2 R3
  Checkpoints. Without step 2: "postcondition not satisfied". With the fact not guarded by the
  case: "bitvector assertion not satisfied". With `|` in place of `+`, or with the sum cast
  `as u32` and no range fact: "postcondition not satisfied".
*/
// BEGIN SPEC
spec fn signed(x: u32) -> int {
    if x < 0x8000_0000 { x as int } else { x as int - 0x1_0000_0000 }
}

spec fn i_imm_hw(w: u32) -> u32 {
    ((w as i32) >> 20u32) as u32
}

proof fn i_imm_meaning(w: u32)
    ensures
        signed(i_imm_hw(w)) == (w >> 20u32) as int - (if w >= 0x8000_0000 { 4096int } else { 0int }),
// END SPEC
{
    // WHY: `+` here is int arithmetic (no wrap, even inside bit_vector), so the ordinary solver can
    // unfold signed(); an OR (`|`) or a cast `as u32` would be opaque to it.
    assert(w >= 0x8000_0000u32 ==> i_imm_hw(w) == (w >> 20u32) + 0xFFFF_F000u32) by (bit_vector);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Only the case w >= 2^31 needs work: there w as i32 does not fit, and only the bit-vector
    solver knows what the cast and the shift give (R1).
H2. One bit-vector fact guarded by `w >= 0x8000_0000u32 ==>` (R2), saying what i_imm_hw(w) is in
    terms of w >> 20u32. The 20 copies of the sign bit add 0xFFFF_F000: write that with `+`, not
    `|` (R3).
H3. assert(w >= 0x8000_0000u32 ==> i_imm_hw(w) == (w >> 20u32) + 0xFFFF_F000u32) by (bit_vector);
*/
