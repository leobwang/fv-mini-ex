// M141 | RISC-V B- and J-type immediates | 15-20 min | scrambled bit fields, masks and shifts, int-valued spec fns in bit_vector, requires restated in bit_vector, one fact per field, signed()
// GOAL
//   w is a 32-bit RV32I instruction word (RISC-V Unprivileged ISA 20191213; B- and J-type
//   immediates only); x[a:b] is bits a down to b of x. bit(w, i) and field(w, lo, mask), which is
//   (w >> lo) & mask, read bits of w as ints; signed(x) is x if x < 2^31, else x - 2^32. A branch
//   (B-type) stores an even 13-bit offset as w[31] = imm[12], w[30:25] = imm[10:5],
//   w[11:8] = imm[4:1], w[7] = imm[11]; a jump (J-type) an even 21-bit offset as w[31] = imm[20],
//   w[30:21] = imm[10:1], w[20] = imm[11], w[19:12] = imm[19:12]. b_imm(w) and j_imm(w) are the
//   offsets' values (sign bit imm[12] weighs -2^12, imm[20] weighs -2^20). Decoders: return imm
//   with signed(imm) == the offset. Encoders: for an even offset in range, return a word holding
//   it with every other field zero (B: mask 0x01FF_F07F; J: mask 0xFFF).
//
// GUIDE
//   Entries R1–R3 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn signed(x: u32) -> int {
    if x < 0x8000_0000 { x as int } else { x as int - 0x1_0000_0000 }
}

spec fn bit(w: u32, i: u32) -> int {
    ((w >> i) & 1u32) as int
}

spec fn field(w: u32, lo: u32, mask: u32) -> int {
    ((w >> lo) & mask) as int
}

spec fn b_imm(w: u32) -> int {
    -4096 * bit(w, 31u32) + 2048 * bit(w, 7u32) + 32 * field(w, 25u32, 0x3Fu32) + 2 * field(w, 8u32, 0xFu32)
}

spec fn j_imm(w: u32) -> int {
    -0x10_0000 * bit(w, 31u32) + 0x1000 * field(w, 12u32, 0xFFu32) + 0x800 * bit(w, 20u32)
        + 2 * field(w, 21u32, 0x3FFu32)
}
// END SPEC

/* SKELETON · decode_b
  1. Build imm from w with one term per piece of the scramble: shift the piece of w to where it
     sits in the offset, keep it with a mask, and join the terms with `|`. Bit 0 stays 0. Bits
     31..12 are all copies of the sign bit w[31]: E112's arithmetic shift on `w as i32`
     makes them.                                                                              W1
  2. Prove the ensures with one bit-vector fact, and make it the ensures clause itself: the
     bit-vector solver reads signed, bit and field as they are, ints included (R1). The name
     imm means nothing inside it, so its requires restates imm's definition (E111).          R1
  3. If that fact fails, a piece is in the wrong place. Find it with one fact per field of imm,
     each against the field of w it comes from (bit(imm, 11u32) == bit(w, 7u32), ...).        R2
  Checkpoints. Without step 2: "postcondition not satisfied" on `signed(imm) == b_imm(w)`.
  With the fact but without its requires: "bitvector assertion not satisfied". With a piece
  moved to the wrong place (imm[4:1] taken from (w >> 8u32)): "bitvector assertion not
  satisfied" as well, and in step 3 only the imm[4:1] fact fails. Try a checkpoint on a copy
  of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
fn decode_b(w: u32) -> (imm: u32)
    ensures
        signed(imm) == b_imm(w),
// END SPEC
{
    let imm = ((((w as i32) >> 31u32) as u32) & 0xFFFF_F000u32) | ((w << 4u32) & 0x800u32)
        | ((w >> 20u32) & 0x7E0u32) | ((w >> 7u32) & 0x1Eu32);
    proof {
        // WHY: the bit-vector solver reads signed, bit and field (ints included), but not the
        // name imm: its definition goes in as the requires.
        assert(signed(imm) == b_imm(w)) by (bit_vector)
            requires
                imm == ((((w as i32) >> 31u32) as u32) & 0xFFFF_F000u32) | ((w << 4u32) & 0x800u32)
                    | ((w >> 20u32) & 0x7E0u32) | ((w >> 7u32) & 0x1Eu32),
        ;
    }
    imm
}

/* SKELETON · encode_b
  1. Run the scramble backwards: each piece of imm, kept with a mask, shifted to where it sits
     in w, joined with `|`. Put nothing else into w; then the zero-mask clause holds.         W2
  2. One bit-vector fact for both ensures clauses, joined with &&. Its requires: w's definition
     (E111), and the fn's own two requires, copied as they are, signed() included: the fn's
     requires never reach the bit-vector solver (R3).                                         R1 R3
  Checkpoints. Without step 2: "postcondition not satisfied" on both clauses. Without the range
  requires, or without `imm % 2 == 0`: "bitvector assertion not satisfied", since a too large
  or an odd offset does not fit the word.
*/
// BEGIN SPEC
fn encode_b(imm: u32) -> (w: u32)
    requires
        -4096 <= signed(imm) < 4096,
        imm % 2 == 0,
    ensures
        b_imm(w) == signed(imm),
        w & 0x01FF_F07F == 0,
// END SPEC
{
    let w = ((imm & 0x1000u32) << 19u32) | ((imm & 0x7E0u32) << 20u32) | ((imm & 0x1Eu32) << 7u32)
        | ((imm & 0x800u32) >> 4u32);
    proof {
        // WHY: the fn's requires do not reach the bit-vector solver; without them the fact is
        // false (an odd or too large offset does not fit), so they are copied in.
        assert(b_imm(w) == signed(imm) && w & 0x01FF_F07Fu32 == 0) by (bit_vector)
            requires
                w == ((imm & 0x1000u32) << 19u32) | ((imm & 0x7E0u32) << 20u32) | ((imm & 0x1Eu32) << 7u32)
                    | ((imm & 0x800u32) >> 4u32),
                -4096 <= signed(imm) < 4096,
                imm % 2 == 0,
        ;
    }
    w
}

/* SKELETON · decode_j
  The plan of decode_b with the J layout: the sign copies fill bits 31..20, and one of the four
  pieces, imm[19:12], does not move at all.                                                  W1 R1
  Checkpoints. Without the fact: "postcondition not satisfied" on `signed(imm) == j_imm(w)`.
*/
// BEGIN SPEC
fn decode_j(w: u32) -> (imm: u32)
    ensures
        signed(imm) == j_imm(w),
// END SPEC
{
    let imm = ((((w as i32) >> 31u32) as u32) & 0xFFF0_0000u32) | (w & 0x000F_F000u32)
        | ((w >> 9u32) & 0x800u32) | ((w >> 20u32) & 0x7FEu32);
    proof {
        assert(signed(imm) == j_imm(w)) by (bit_vector)
            requires
                imm == ((((w as i32) >> 31u32) as u32) & 0xFFF0_0000u32) | (w & 0x000F_F000u32)
                    | ((w >> 9u32) & 0x800u32) | ((w >> 20u32) & 0x7FEu32),
        ;
    }
    imm
}

/* SKELETON · encode_j
  The plan of encode_b with the J layout and its range, -2^20 <= signed(imm) < 2^20.          W2 R3
  Checkpoints. Without the fact: "postcondition not satisfied" on both clauses. Without the
  range requires: "bitvector assertion not satisfied".
*/
// BEGIN SPEC
fn encode_j(imm: u32) -> (w: u32)
    requires
        -0x10_0000 <= signed(imm) < 0x10_0000,
        imm % 2 == 0,
    ensures
        j_imm(w) == signed(imm),
        w & 0xFFF == 0,
// END SPEC
{
    let w = ((imm & 0x10_0000u32) << 11u32) | ((imm & 0x7FEu32) << 20u32) | ((imm & 0x800u32) << 9u32)
        | (imm & 0x000F_F000u32);
    proof {
        assert(j_imm(w) == signed(imm) && w & 0xFFFu32 == 0) by (bit_vector)
            requires
                w == ((imm & 0x10_0000u32) << 11u32) | ((imm & 0x7FEu32) << 20u32) | ((imm & 0x800u32) << 9u32)
                    | (imm & 0x000F_F000u32),
                -0x10_0000 <= signed(imm) < 0x10_0000,
                imm % 2 == 0,
        ;
    }
    w
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each function is a scramble written with masks, shifts and `|`, then one bit-vector fact:
    the ensures itself (R1), with the `let` restated and, in the encoders, the fn's requires
    copied into its requires (R3). If the fact fails, one field at a time finds the piece (R2).
H2. Work per piece: where it is in the word, where it goes in the offset, so which shift.
    decode_b: w[7] goes up 4 places to imm[11]; w[30:25] down 20 to imm[10:5]; w[11:8]
    down 7 to imm[4:1]; the sign copies are (((w as i32) >> 31u32) as u32) & 0xFFFF_F000.
    encode_b undoes each shift: imm[12] up 19 to w[31], imm[11] down 4 to w[7], and so on.
H3. decode_b in full (the other three follow the same shape):
        let imm = ((((w as i32) >> 31u32) as u32) & 0xFFFF_F000u32) | ((w << 4u32) & 0x800u32)
            | ((w >> 20u32) & 0x7E0u32) | ((w >> 7u32) & 0x1Eu32);
        proof { assert(signed(imm) == b_imm(w)) by (bit_vector) requires imm == <the same>; }
        imm
    where <the same> is the let's expression copied exactly.
    encode_b: the four pieces of imm with the inverse shifts; the fact is both ensures clauses
    joined with &&, its requires are w's definition and the fn's two requires.
    decode_j: sign copies masked to bits 31..20; w[19:12] stays; w[20] goes down 9 to imm[11];
    w[30:21] goes down 20 to imm[10:1]. encode_j undoes these moves.
*/
