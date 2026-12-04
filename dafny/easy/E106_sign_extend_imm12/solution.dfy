// E106 | Sign-extend a 12-bit immediate | 2-3 min | bitvectors, widening as, & and | masks, ghost function, computer architecture
// GOAL
//   A RISC-V I-type instruction (addi, lw, jalr) carries a 12-bit immediate imm: bv12 (a bvN is
//   an N-bit pattern; its arithmetic wraps modulo 2^N). The datapath sign-extends it to a 32-bit
//   word: bits 0..11 are imm, and bits 12..31 all copy imm's bit 11, its sign bit. Write
//   SignExtend with bit operations only. In the spec, x as int is the UNSIGNED value of a
//   pattern x (0 to 2^N - 1); the ghost functions Signed12 and Signed32 read a pattern as a
//   two's-complement number (top bit set: subtract 2^N). SignExtendSpec says the result keeps
//   imm in its low 12 bits and, read signed, equals imm read signed. The names int and nat are
//   banned outside the spec: no round trip through numbers.
// BANNED: int, nat
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · SignExtend
  1. Widen imm to 32 bits: imm as bv32 is the ZERO extension (bits 12..31 are 0). It is
     already the answer when imm's sign bit, bit 11, is 0.                                R1
  2. Read the sign bit with a mask: imm & (a bv12 constant with only bit 11 set) is 0
     exactly when the sign bit is 0. & binds tighter than ==, so no parentheses.          R2
  3. When the sign bit is 1, set bits 12..31 of the widened value: | with a 32-bit
     constant whose bits 12..31 are 1 and bits 0..11 are 0. Steps 1-3 make one
     if-then-else expression, the shape of W1.                                       R3, W1
  4. Nothing to write in SignExtendSpec: it verifies by itself once the body is right.
  Checkpoints. The stub 0: "a postcondition could not be proved on this return path" at
  the {} of SignExtendSpec, related location the & 0xFFF ensures. Step 1 alone (the body
  imm as bv32): the same error, related location the Signed32 ensures. The shift trick
  ((imm as bv32) << 20) >> 20: the same as step 1, because >> fills with zeros (R4).
  Testing == 0 where != 0 belongs (the branches swapped): the same as step 1.
*/

// BEGIN SPEC
ghost function Signed12(x: bv12): int { if x as int < 0x800 then x as int else x as int - 0x1000 }

ghost function Signed32(x: bv32): int {
  if x as int < 0x8000_0000 then x as int else x as int - 0x1_0000_0000
}

function SignExtend(imm: bv12): bv32
// END SPEC
{
  if imm & 0x800 == 0 then imm as bv32 else (imm as bv32) | 0xFFFF_F000
}

// BEGIN SPEC
lemma SignExtendSpec(imm: bv12)
  ensures SignExtend(imm) & 0xFFF == imm as bv32
  ensures Signed32(SignExtend(imm)) == Signed12(imm)
{}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. imm as bv32 (R1) is right for half of the immediates. Which half, and what must change in
    the result for the other half?
H2. Test the sign bit with a mask (R2). Sign bit 0: the widened imm. Sign bit 1: the widened imm
    with bits 12..31 set by | (R3). One if-then-else, as in W1.
H3. if imm & 0x800 == 0 then imm as bv32 else (imm as bv32) | 0xFFFF_F000
*/
