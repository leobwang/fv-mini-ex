// M143 | RV32I ALU step with x0 hardwired | 15-20 min | #[verifier::type_invariant] on a [u32; 32] register file, use_type_invariant, array element write, match over an instruction enum, masked shift amount by bit_vector, i32 cast bridged to signed()
// GOAL
//   One step of an RV32I core (RISC-V Unprivileged ISA 20191213; OP, OP-IMM and LUI only: no
//   loads, stores, branches, pc or traps). There are 32 registers x0..x31 of type u32; x0 is
//   hardwired: it reads as 0 and a write to it is dropped (reg and set_reg). wrap(x) is x mod 2^32
//   as a u32; signed(x) is the two's-complement value of a u32 x (x if x < 2^31, else x - 2^32).
//   alu(op, a, b) is the RV32I ALU: ADD and SUB wrap; SLL, SRL and SRA shift a by b & 31 (the low
//   5 bits of b), SRA reading a as an i32; SLT and SLTU give 1 if a < b (signed resp. unsigned)
//   and 0 otherwise; XOR, OR and AND are bitwise. An instruction is R (op, rd, rs1, rs2: rd gets
//   op of registers rs1 and rs2), I (op, rd, rs1, imm: imm is already sign-extended to 32 bits;
//   there is no SUBI) or LUI (rd, imm20: rd gets imm20 << 12). wf(i) says register numbers are
//   < 32, imm20 < 2^20, and an I form's op is not SUB. isa_step(regs, i) is the register file
//   after i. Cpu holds the registers in an array whose type invariant says x0 holds 0; its view is
//   that array as a Seq. Implement alu_unit, the ALU in exec code, and Cpu::step, which executes
//   one instruction in place.
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
enum AluOp { Add, Sub, Sll, Slt, Sltu, Xor, Srl, Sra, Or, And }

enum Instr {
    R { op: AluOp, rd: u32, rs1: u32, rs2: u32 },
    I { op: AluOp, rd: u32, rs1: u32, imm: u32 },
    Lui { rd: u32, imm20: u32 },
}

spec fn wrap(x: int) -> u32 {
    (x % 0x1_0000_0000) as u32
}

spec fn signed(x: u32) -> int {
    if x < 0x8000_0000 { x as int } else { x as int - 0x1_0000_0000 }
}

spec fn alu(op: AluOp, a: u32, b: u32) -> u32 {
    match op {
        AluOp::Add => wrap(a + b),
        AluOp::Sub => wrap(a - b),
        AluOp::Sll => a << (b & 31u32),
        AluOp::Slt => if signed(a) < signed(b) { 1u32 } else { 0u32 },
        AluOp::Sltu => if a < b { 1u32 } else { 0u32 },
        AluOp::Xor => a ^ b,
        AluOp::Srl => a >> (b & 31u32),
        AluOp::Sra => ((a as i32) >> (b & 31u32)) as u32,
        AluOp::Or => a | b,
        AluOp::And => a & b,
    }
}

spec fn wf(i: Instr) -> bool {
    match i {
        Instr::R { rd, rs1, rs2, .. } => rd < 32 && rs1 < 32 && rs2 < 32,
        Instr::I { op, rd, rs1, .. } => rd < 32 && rs1 < 32 && op != AluOp::Sub,
        Instr::Lui { rd, imm20 } => rd < 32 && imm20 < 0x10_0000,
    }
}

spec fn reg(regs: Seq<u32>, r: u32) -> u32 {
    if r == 0 { 0 } else { regs[r as int] }
}

spec fn set_reg(regs: Seq<u32>, r: u32, v: u32) -> Seq<u32> {
    if r == 0 { regs } else { regs.update(r as int, v) }
}

spec fn isa_step(regs: Seq<u32>, i: Instr) -> Seq<u32> {
    match i {
        Instr::R { op, rd, rs1, rs2 } => set_reg(regs, rd, alu(op, reg(regs, rs1), reg(regs, rs2))),
        Instr::I { op, rd, rs1, imm } => set_reg(regs, rd, alu(op, reg(regs, rs1), imm)),
        Instr::Lui { rd, imm20 } => set_reg(regs, rd, imm20 << 12u32),
    }
}

struct Cpu {
    regs: [u32; 32],
}

impl Cpu {
    #[verifier::type_invariant]
    spec fn x0_is_zero(self) -> bool {
        self.regs[0] == 0
    }
}

impl View for Cpu {
    type V = Seq<u32>;

    closed spec fn view(&self) -> Seq<u32> {
        self.regs@
    }
}
// END SPEC

/* SKELETON · alu_unit
  1. Before the match, one bit-vector fact: the masked amount b & 31u32 is below 32. Exec `<<`
     and `>>` need their amount below the width (E107), and outside bit_vector `&` has no
     arithmetic meaning, so nothing else gives it. One fact serves all three shift arms.       R1
  2. match op, one arm per AluOp, each computing alu's arm in exec code. ADD and SUB: the
     wrapping methods, which the verifier knows equal wrap (M140). XOR, OR, AND, SLTU, SLL and
     SRL: the same operator as in alu. SRA: a cast to i32, shifted, cast back to u32. Mark exec
     casts that may not fit #[verifier::truncate]. It proves nothing: it silences a note that
     Verus prints only next to another error in the same function.                             W1
  3. SLT: compare a and b as i32 values, the way an emulator does. For an operand >= 2^31 the
     cast does not fit, and outside bit_vector the cast's value is unknown (E112): one bridge
     fact per operand that ties the cast's int value to signed().                              R2
  Checkpoints. Without step 1: "possible bit shift underflow/overflow" on the SLL and SRL arms,
  plus "note: function body check: not all errors may have been reported": the SRA arm fails
  too but is not shown. Without either bridge fact of step 3: "postcondition not satisfied" on
  `r == alu(*op, a, b)`. Try a checkpoint on a copy of this file: `tools/check-file <copy>`
  verifies it as it stands.
*/
// BEGIN SPEC
fn alu_unit(op: &AluOp, a: u32, b: u32) -> (r: u32)
    ensures
        r == alu(*op, a, b),
// END SPEC
{
    // WHY: exec shifts need the amount below 32, and outside bit_vector `&` means nothing.
    assert(b & 31u32 < 32u32) by (bit_vector);
    match op {
        AluOp::Add => a.wrapping_add(b),
        AluOp::Sub => a.wrapping_sub(b),
        AluOp::Sll => a << (b & 31),
        AluOp::Slt => {
            // WHY: a as i32 does not fit when a >= 2^31; only bit_vector knows its value then.
            assert((a as i32) as int == signed(a)) by (bit_vector);
            assert((b as i32) as int == signed(b)) by (bit_vector);
            if (#[verifier::truncate] (a as i32)) < (#[verifier::truncate] (b as i32)) { 1 } else { 0 }
        },
        AluOp::Sltu => if a < b { 1 } else { 0 },
        AluOp::Xor => a ^ b,
        AluOp::Srl => a >> (b & 31),
        AluOp::Sra => {
            let s = (#[verifier::truncate] (a as i32)) >> (b & 31);
            (#[verifier::truncate] (s as u32))
        },
        AluOp::Or => a | b,
        AluOp::And => a & b,
    }
}

impl Cpu {
    /* SKELETON · step
      1. Ask for the type invariant of self, a `&mut` reference (E089). It is what makes x0 read
         as 0 when the code reads the array, and what the write in step 3 must keep.           R3
      2. match i, one arm per instruction form, giving the destination register and the value.
         Read source registers straight from the array (index `as usize`; wf bounds them); R and
         I call alu_unit, LUI shifts imm20.
      3. Write the value into the array only when the destination is not x0. An element
         assignment on the array field is allowed, and the invariant is checked right there.   R4
      Checkpoints. Without step 1, or with the write in step 3 not skipped for x0: "value may
      fail to meet its declared type invariant after assignment" on the write.
    */
// BEGIN SPEC
    fn step(&mut self, i: &Instr)
        requires
            wf(*i),
        ensures
            final(self)@ == isa_step(old(self)@, *i),
// END SPEC
    {
        // WHY: the spec reads x0 as 0 and the code reads the array; the write must keep x0 at 0.
        proof { use_type_invariant(&*self); }
        let (rd, v) = match i {
            Instr::R { op, rd, rs1, rs2 } =>
                (*rd, alu_unit(op, self.regs[*rs1 as usize], self.regs[*rs2 as usize])),
            Instr::I { op, rd, rs1, imm } => (*rd, alu_unit(op, self.regs[*rs1 as usize], *imm)),
            Instr::Lui { rd, imm20 } => (*rd, *imm20 << 12),
        };
        // WHY: x0 is hardwired, so a write to it is dropped (and would break the invariant).
        if rd != 0 {
            self.regs[rd as usize] = v;
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. alu_unit is a match whose arms copy alu's, plus two kinds of bit-vector fact: the shift
    amount's range (R1) and the value of an i32 cast (R2). step needs the type invariant (R3)
    and must not write x0 (R4).
H2. alu_unit: assert b & 31u32 < 32u32 by bit_vector before the match; in the SLT arm, bridge
    each operand's cast to signed() and compare the casts (W1's signed arm). step: use the
    invariant first, compute (rd, v) by matching on i, then write v only if rd != 0.
H3. alu_unit:  assert(b & 31u32 < 32u32) by (bit_vector);
               SLT arm: assert((a as i32) as int == signed(a)) by (bit_vector); the same for b;
                        then if (a as i32) < (b as i32) { 1 } else { 0 }  (casts truncate-marked)
    step:      proof { use_type_invariant(&*self); }
               let (rd, v) = match i { Instr::R { op, rd, rs1, rs2 } =>
                   (*rd, alu_unit(op, self.regs[*rs1 as usize], self.regs[*rs2 as usize])), … };
               if rd != 0 { self.regs[rd as usize] = v; }
*/
