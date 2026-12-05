// M205 | HBM address map with XOR channel hashing | 10-15 min | struct-valued spec fns, by (bit_vector) over struct fields, fields unpacked into locals, two-sided bijection, XOR channel hash
// GOAL
//   Named subset: one 8 GiB HBM3 stack (high-bandwidth memory, JEDEC standard JESD238: DRAM dies
//   stacked beside the processor): HBM3's 16 channels of 2 pseudo-channels each, here with 4 bank
//   groups of 4 banks per pseudo-channel, 16K rows per bank and 1 KiB rows, so byte addresses
//   a < 2^33. JEDEC fixes the organization, not the address map: the bit layout and the XOR
//   hash below are the memory controller's choice (a typical one). The controller cuts a into
//   DRAM coordinates, a DramCoord. Bit 0 is the least significant bit; bits [i, j) are bits i to
//   j - 1, and [i] is bit i alone:
//     byte [0,5)  col [5,10)  pc [10]  channel field [11,15)  bank [15,17)  bg [17,19)  row [19,33)
//   (row: one 1 KiB row of a bank, which the bank must open, copying it into its row buffer,
//   before any byte of it is read; col: which 32-byte column of that row; pc: pseudo-channel,
//   one half of a channel; bg: bank group). The physical channel ch is the channel field XOR the
//   low 4 row bits (bits [19,23)), so consecutive rows at one column go to different channels.
//   decode_spec(a), encode_spec(c) (the inverse layout) and in_range(c) (every field below
//   2^width) are frozen below.
//   1. decode is frozen hardware code that hashes with one XOR, h = a ^ (a >> 8): fill its
//      proof { } block so the verifier accepts its ensures.
//   2. encode_decode: an address a < 2^33 decodes to in-range fields that encode back to a.
//   3. decode_encode: in-range fields encode to an address that decodes back to them.
//   4. row_stride_spreads: for a < 2^32, the addresses a + k * 2^19 (row + k, same column) for 16
//      different k < 16 decode to 16 different channels. The bound a < 2^32 only keeps every
//      a + k * 2^19 inside the stack (below 2^33); the fact itself holds for every u64 a.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below with a hole has a SKELETON: the order in which those entries are used.
//   In decode the hole is the inside of the proof { } block: only ghost code goes there.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub struct DramCoord {
    pub row: u64,
    pub bg: u64,
    pub bank: u64,
    pub ch: u64,
    pub pc: u64,
    pub col: u64,
    pub byte: u64,
}

pub open spec fn decode_spec(a: u64) -> DramCoord {
    DramCoord {
        row: (a >> 19u64) & 0x3FFF,
        bg: (a >> 17u64) & 3,
        bank: (a >> 15u64) & 3,
        ch: ((a >> 11u64) & 15) ^ ((a >> 19u64) & 15),
        pc: (a >> 10u64) & 1,
        col: (a >> 5u64) & 31,
        byte: a & 31,
    }
}

pub open spec fn encode_spec(c: DramCoord) -> u64 {
    (c.row << 19u64) | (c.bg << 17u64) | (c.bank << 15u64) | ((c.ch ^ (c.row & 15)) << 11u64)
        | (c.pc << 10u64) | (c.col << 5u64) | c.byte
}

pub open spec fn in_range(c: DramCoord) -> bool {
    c.row < 0x4000 && c.bg < 4 && c.bank < 4 && c.ch < 16 && c.pc < 2 && c.col < 32 && c.byte < 32
}
// END SPEC

/* SKELETON · decode
  Six fields are computed exactly as decode_spec writes them, so the verifier matches those by
  itself. Only ch differs: h = a ^ (a >> 8) puts row bit 19 + i on top of channel bit 11 + i.
  1. One bit-vector fact: (h >> 11) & 15 equals decode_spec's ch formula. Write h out as
     a ^ (a >> 8): the bit-vector solver does not see the let.                                 R1
  Checkpoints. With the block empty: "postcondition not satisfied", and the tree marks the
  c.ch part ✘ (the six other fields ✔). With the fact written about h: "bitvector assertion not
  satisfied".
*/
// BEGIN SPEC
fn decode(a: u64) -> (c: DramCoord)
    ensures
        c == decode_spec(a),
{
    let h = a ^ (a >> 8);
    proof {
// END SPEC
        // WHY: the bit-vector solver does not see `let h`, so h is written out as a ^ (a >> 8).
        assert(((a ^ (a >> 8)) >> 11) & 15 == ((a >> 11) & 15) ^ ((a >> 19) & 15)) by (bit_vector);
// BEGIN SPEC
    }
    DramCoord {
        row: (a >> 19) & 0x3FFF,
        bg: (a >> 17) & 3,
        bank: (a >> 15) & 3,
        ch: (h >> 11) & 15,
        pc: (a >> 10) & 1,
        col: (a >> 5) & 31,
        byte: a & 31,
    }
}
// END SPEC

/* SKELETON · encode_decode
  1. One bit-vector assert whose fact is the two postconditions joined with &&. The solver
     unfolds decode_spec, in_range and encode_spec by itself: here every struct is built by
     decode_spec and taken apart inside the same formula.                                      R2
  2. In that assert's requires, restate a < 0x2_0000_0000 (2^33): the bit-vector solver does
     not see the fn's requires, and without the bound the high bits of a are lost.              R3
  Checkpoints. Without step 2: "bitvector assertion not satisfied". With a plain assert (no
  by (bit_vector)): "assertion failed".
*/
// BEGIN SPEC
proof fn encode_decode(a: u64)
    requires
        a < 0x2_0000_0000,
    ensures
        in_range(decode_spec(a)),
        encode_spec(decode_spec(a)) == a,
// END SPEC
{
    // WHY: the fn's requires is invisible to the bit-vector solver; without it bits 33+ are lost.
    assert(in_range(decode_spec(a)) && encode_spec(decode_spec(a)) == a) by (bit_vector)
        requires a < 0x2_0000_0000;
}

/* SKELETON · decode_encode
  The bit-vector solver rejects c.row (a field of a struct VARIABLE) and == between two structs.
  1. Unpack c into seven u64 locals: let (row, bg, …) = (c.row, c.bg, …);                     R4
  2. One bit-vector assert about the locals only: build DramCoord { row, bg, … } inside the
     formula, decode its encoding, and compare field by field (seven conjuncts with &&, a
     `let d = …;` inside the formula is fine). Its requires are in_range's seven bounds,
     restated on the locals (R3).                                                              R4
  3. Nothing more: the ordinary solver knows each local equals c's field, and it proves
     decode_spec(encode_spec(c)) == c field by field.
  Checkpoints. With c.row inside the bit-vector formula: "unsupported for bit-vector: expression
  conversion UnaryOpr(Field(…" and the run stops. With == between whole structs: "unsupported
  for bit-vector: expression conversion Ctor(…". Without the bound ch < 16: "bitvector assertion
  not satisfied".
*/
// BEGIN SPEC
proof fn decode_encode(c: DramCoord)
    requires
        in_range(c),
    ensures
        decode_spec(encode_spec(c)) == c,
// END SPEC
{
    // WHY: bit_vector rejects c.row and struct ==, so the fields become u64 locals first.
    let (row, bg, bank, ch, pc, col, byte) = (c.row, c.bg, c.bank, c.ch, c.pc, c.col, c.byte);
    assert({
        let d = decode_spec(encode_spec(DramCoord { row, bg, bank, ch, pc, col, byte }));
        d.row == row && d.bg == bg && d.bank == bank && d.ch == ch && d.pc == pc
            && d.col == col && d.byte == byte
    }) by (bit_vector)
        requires row < 0x4000, bg < 4, bank < 4, ch < 16, pc < 2, col < 32, byte < 32;
}

/* SKELETON · row_stride_spreads
  1. One bit-vector assert of the postcondition, copied as it stands: the sums are already in
     the form (x + y) as u64 that the bit-vector solver accepts.                               R5
  2. Its requires: what the fact needs about k1 and k2 (R3). Adding k * 2^19 changes only bits
     19 and up, so channel field, column, … stay; the low row bits become (row + k) mod 16.     R5
  Checkpoints. Without k1 != k2 in the assert's requires: "bitvector assertion not satisfied".
  With an empty body: "postcondition not satisfied".
*/
// BEGIN SPEC
proof fn row_stride_spreads(a: u64, k1: u64, k2: u64)
    requires
        a < 0x1_0000_0000,
        k1 < 16,
        k2 < 16,
        k1 != k2,
    ensures
        decode_spec((a + k1 * 0x80000) as u64).ch != decode_spec((a + k2 * 0x80000) as u64).ch,
// END SPEC
{
    assert(decode_spec((a + k1 * 0x80000) as u64).ch != decode_spec((a + k2 * 0x80000) as u64).ch)
        by (bit_vector)
        requires k1 < 16, k2 < 16, k1 != k2;
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each hole is one by (bit_vector) assert (R1, R2, R5), with the facts it needs restated in
    its own requires (R3). decode_encode first turns c's fields into plain u64 locals (R4).
H2. decode: state the fact about a, with h written out (R1). encode_decode: both postconditions
    in one assert, requires a < 0x2_0000_0000 (R2, R3). decode_encode: let-unpack, then build
    DramCoord from the locals inside the formula and compare its seven fields, under in_range's
    bounds (R4). row_stride_spreads: the postcondition itself, requires k1 < 16, k2 < 16,
    k1 != k2 (R5).
H3. decode:
      assert(((a ^ (a >> 8)) >> 11) & 15 == ((a >> 11) & 15) ^ ((a >> 19) & 15)) by (bit_vector);
    decode_encode:
      let (row, bg, bank, ch, pc, col, byte) = (c.row, c.bg, c.bank, c.ch, c.pc, c.col, c.byte);
      assert({
          let d = decode_spec(encode_spec(DramCoord { row, bg, bank, ch, pc, col, byte }));
          d.row == row && d.bg == bg && d.bank == bank && d.ch == ch && d.pc == pc
              && d.col == col && d.byte == byte
      }) by (bit_vector)
          requires row < 0x4000, bg < 4, bank < 4, ch < 16, pc < 2, col < 32, byte < 32;
*/
