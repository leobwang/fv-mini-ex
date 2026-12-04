// H075 | RV32I interpreter refines the ISA spec | 1-2 h | decode by opcode/funct3/funct7, one helper per instruction format under the resource limit, requires that leave one arm of a spec fn, Result for precise traps, wf register-file invariant, bit_vector field ranges for array indices, wrapping_add as wrap(pc + signed(imm)), JALR target bit 0 cleared, milestones
// GOAL
//   An interpreter for RV32I instruction words (RISC-V Unprivileged ISA 20191213; only OP: ADD
//   SUB SLL SLT SLTU XOR SRL SRA OR AND, OP-IMM: ADDI SLTI SLTIU XORI ORI ANDI SLLI SRLI SRAI,
//   LUI, AUIPC, JAL, JALR and BRANCH: BEQ BNE BLT BGE BLTU BGEU; no loads, stores, FENCE or
//   SYSTEM). w[a:b] means bits a down to b of the 32-bit word w. Its fields are opcode = w[6:0],
//   field_rd = w[11:7], funct3 = w[14:12], field_rs1 = w[19:15], field_rs2 = w[24:20] and
//   funct7 = w[31:25]. bit(w, i) is bit i of w and field(w, lo, mask) is (w >> lo) & mask, both
//   as ints. signed(x) is the two's-complement value of a u32 x (x if x < 2^31, else x - 2^32);
//   wrap(x) is x mod 2^32 as a u32. i_imm, b_imm and j_imm are the I-, B- and J-type immediates
//   as ints (B and J as in M141). alu(f3, alt, a, b) is the ALU operation funct3 selects (alt:
//   SUB instead of ADD, SRA instead of SRL); taken(f3, a, b) is the branch condition. x0 reads
//   as 0 and a write to it is dropped (reg, set_reg). isa_step(s, w) is the next state, or a
//   Trap: Illegal for any other word (another opcode, or a funct3/funct7 the format does not
//   define), Misaligned for a taken branch or jump whose target is not a multiple of 4. A trap
//   changes nothing. op_step, op_imm_step, jalr_step and branch_step are isa_step's arms for
//   OP, OP-IMM, JALR and BRANCH; advance writes rd and moves to pc + 4; jump writes the link
//   pc + 4 to rd and moves to a target. Cpu holds the registers in a [u32; 32] with x0 holding
//   0 (wf) and the pc. Implement step: its result and new state are what isa_step gives
//   (refines), and wf holds.
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W2, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used. The
//   MILESTONEs are helpers it names; prove them, change them, or delete them.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
enum Trap { Illegal, Misaligned }

struct IsaState {
    regs: Seq<u32>,
    pc: u32,
}

spec fn wrap(x: int) -> u32 {
    (x % 0x1_0000_0000) as u32
}

spec fn signed(x: u32) -> int {
    if x < 0x8000_0000 { x as int } else { x as int - 0x1_0000_0000 }
}

spec fn opcode(w: u32) -> u32 { w & 0x7F }

spec fn field_rd(w: u32) -> u32 { (w >> 7u32) & 0x1F }

spec fn funct3(w: u32) -> u32 { (w >> 12u32) & 0x7 }

spec fn field_rs1(w: u32) -> u32 { (w >> 15u32) & 0x1F }

spec fn field_rs2(w: u32) -> u32 { (w >> 20u32) & 0x1F }

spec fn funct7(w: u32) -> u32 { w >> 25u32 }

spec fn bit(w: u32, i: u32) -> int {
    ((w >> i) & 1u32) as int
}

spec fn field(w: u32, lo: u32, mask: u32) -> int {
    ((w >> lo) & mask) as int
}

spec fn i_imm(w: u32) -> int {
    -2048 * bit(w, 31u32) + field(w, 20u32, 0x7FFu32)
}

spec fn b_imm(w: u32) -> int {
    -4096 * bit(w, 31u32) + 2048 * bit(w, 7u32) + 32 * field(w, 25u32, 0x3Fu32) + 2 * field(w, 8u32, 0xFu32)
}

spec fn j_imm(w: u32) -> int {
    -0x10_0000 * bit(w, 31u32) + 0x1000 * field(w, 12u32, 0xFFu32) + 0x800 * bit(w, 20u32)
        + 2 * field(w, 21u32, 0x3FFu32)
}

spec fn alu(f3: u32, alt: bool, a: u32, b: u32) -> u32 {
    if f3 == 0 {
        if alt { wrap(a - b) } else { wrap(a + b) }
    } else if f3 == 1 {
        a << (b & 31u32)
    } else if f3 == 2 {
        if signed(a) < signed(b) { 1u32 } else { 0u32 }
    } else if f3 == 3 {
        if a < b { 1u32 } else { 0u32 }
    } else if f3 == 4 {
        a ^ b
    } else if f3 == 5 {
        if alt { ((a as i32) >> (b & 31u32)) as u32 } else { a >> (b & 31u32) }
    } else if f3 == 6 {
        a | b
    } else {
        a & b
    }
}

spec fn taken(f3: u32, a: u32, b: u32) -> bool {
    if f3 == 0 {
        a == b
    } else if f3 == 1 {
        a != b
    } else if f3 == 4 {
        signed(a) < signed(b)
    } else if f3 == 5 {
        signed(a) >= signed(b)
    } else if f3 == 6 {
        a < b
    } else {
        a >= b
    }
}

spec fn reg(regs: Seq<u32>, r: u32) -> u32 {
    if r == 0 { 0 } else { regs[r as int] }
}

spec fn set_reg(regs: Seq<u32>, r: u32, v: u32) -> Seq<u32> {
    if r == 0 { regs } else { regs.update(r as int, v) }
}

spec fn advance(s: IsaState, r: u32, v: u32) -> Result<IsaState, Trap> {
    Ok(IsaState { regs: set_reg(s.regs, r, v), pc: wrap(s.pc + 4) })
}

spec fn jump(s: IsaState, r: u32, t: u32) -> Result<IsaState, Trap> {
    if t % 4 != 0 {
        Err(Trap::Misaligned)
    } else {
        Ok(IsaState { regs: set_reg(s.regs, r, wrap(s.pc + 4)), pc: t })
    }
}

spec fn op_step(s: IsaState, w: u32) -> Result<IsaState, Trap> {
    let f3 = funct3(w);
    let f7 = funct7(w);
    if f7 == 0 || (f7 == 0x20 && (f3 == 0 || f3 == 5)) {
        advance(s, field_rd(w), alu(f3, f7 == 0x20, reg(s.regs, field_rs1(w)), reg(s.regs, field_rs2(w))))
    } else {
        Err(Trap::Illegal)
    }
}

spec fn op_imm_step(s: IsaState, w: u32) -> Result<IsaState, Trap> {
    let f3 = funct3(w);
    let f7 = funct7(w);
    if (f3 == 1 && f7 != 0) || (f3 == 5 && f7 != 0 && f7 != 0x20) {
        Err(Trap::Illegal)
    } else {
        advance(s, field_rd(w), alu(f3, f3 == 5 && f7 == 0x20, reg(s.regs, field_rs1(w)), wrap(i_imm(w))))
    }
}

spec fn jalr_step(s: IsaState, w: u32) -> Result<IsaState, Trap> {
    if funct3(w) != 0 {
        Err(Trap::Illegal)
    } else {
        jump(s, field_rd(w), wrap(reg(s.regs, field_rs1(w)) + i_imm(w)) & 0xFFFF_FFFE)
    }
}

spec fn branch_step(s: IsaState, w: u32) -> Result<IsaState, Trap> {
    let f3 = funct3(w);
    if f3 == 2 || f3 == 3 {
        Err(Trap::Illegal)
    } else if taken(f3, reg(s.regs, field_rs1(w)), reg(s.regs, field_rs2(w))) {
        jump(s, 0, wrap(s.pc + b_imm(w)))
    } else {
        Ok(IsaState { regs: s.regs, pc: wrap(s.pc + 4) })
    }
}

spec fn isa_step(s: IsaState, w: u32) -> Result<IsaState, Trap> {
    if opcode(w) == 0x33 {
        op_step(s, w)
    } else if opcode(w) == 0x13 {
        op_imm_step(s, w)
    } else if opcode(w) == 0x37 {
        advance(s, field_rd(w), w & 0xFFFF_F000)
    } else if opcode(w) == 0x17 {
        advance(s, field_rd(w), wrap(s.pc + (w & 0xFFFF_F000)))
    } else if opcode(w) == 0x6F {
        jump(s, field_rd(w), wrap(s.pc + j_imm(w)))
    } else if opcode(w) == 0x67 {
        jalr_step(s, w)
    } else if opcode(w) == 0x63 {
        branch_step(s, w)
    } else {
        Err(Trap::Illegal)
    }
}

spec fn refines(s0: IsaState, s1: IsaState, w: u32, r: Result<(), Trap>) -> bool {
    match isa_step(s0, w) {
        Ok(s) => r is Ok && s1 == s,
        Err(t) => r == Err::<(), Trap>(t) && s1 == s0,
    }
}

struct Cpu {
    regs: [u32; 32],
    pc: u32,
}

impl Cpu {
    spec fn wf(&self) -> bool {
        self.regs@[0] == 0
    }
}

impl View for Cpu {
    type V = IsaState;

    closed spec fn view(&self) -> IsaState {
        IsaState { regs: self.regs@, pc: self.pc }
    }
}
// END SPEC

fn decode_i(w: u32) -> (imm: u32)
    ensures
        signed(imm) == i_imm(w),
{
    // WHY: E112's arithmetic shift copies bit 31 into bits 31..12, the sign of imm[11:0].
    let imm = ((w as i32) >> 20u32) as u32;
    proof {
        assert(signed(imm) == i_imm(w)) by (bit_vector)
            requires
                imm == ((w as i32) >> 20u32) as u32,
        ;
    }
    imm
}

// decode_b and decode_j: the fields of w moved into place, under a sign fill from bit 31.
fn decode_b(w: u32) -> (imm: u32)
    ensures
        signed(imm) == b_imm(w),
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

fn decode_j(w: u32) -> (imm: u32)
    ensures
        signed(imm) == j_imm(w),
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

// MILESTONE (optional: change or delete)
// The ALU of alu(): funct3 picks the operation, alt picks SUB over ADD and SRA over SRL.
fn alu_unit(f3: u32, alt: bool, a: u32, b: u32) -> (r: u32)
    requires
        f3 < 8,
    ensures
        r == alu(f3, alt, a, b),
{
    assert(b & 31u32 < 32u32) by (bit_vector);
    if f3 == 0 {
        if alt { a.wrapping_sub(b) } else { a.wrapping_add(b) }
    } else if f3 == 1 {
        a << (b & 31)
    } else if f3 == 2 {
        // WHY: a as i32 does not fit when a >= 2^31; only bit_vector knows its value then.
        assert((a as i32) as int == signed(a)) by (bit_vector);
        assert((b as i32) as int == signed(b)) by (bit_vector);
        if (#[verifier::truncate] (a as i32)) < (#[verifier::truncate] (b as i32)) { 1 } else { 0 }
    } else if f3 == 3 {
        if a < b { 1 } else { 0 }
    } else if f3 == 4 {
        a ^ b
    } else if f3 == 5 {
        if alt {
            let s = (#[verifier::truncate] (a as i32)) >> (b & 31);
            (#[verifier::truncate] (s as u32))
        } else {
            a >> (b & 31)
        }
    } else if f3 == 6 {
        a | b
    } else {
        a & b
    }
}

// The branch condition taken(); BLT and BGE reuse the ALU's signed compare.
fn branch_taken(f3: u32, a: u32, b: u32) -> (t: bool)
    requires
        f3 < 8,
    ensures
        t == taken(f3, a, b),
{
    if f3 == 0 {
        a == b
    } else if f3 == 1 {
        a != b
    } else if f3 == 4 {
        alu_unit(2, false, a, b) == 1
    } else if f3 == 5 {
        alu_unit(2, false, a, b) == 0
    } else if f3 == 6 {
        a < b
    } else {
        a >= b
    }
}

impl Cpu {
    // MILESTONE (optional: change or delete)
    // The one write path: rd (unless it is x0) gets v, the pc gets npc, and wf is kept.
    fn retire(&mut self, rd: u32, v: u32, npc: u32)
        requires
            old(self).wf(),
            rd < 32,
        ensures
            final(self).wf(),
            final(self)@ == (IsaState { regs: set_reg(old(self)@.regs, rd, v), pc: npc }),
    {
        // WHY: x0 is hardwired; writing it would break wf and differ from set_reg.
        if rd != 0 {
            self.regs[rd as usize] = v;
        }
        self.pc = npc;
    }

    // MILESTONE (optional: change or delete)
    // OP: its requires leaves only isa_step's OP arm, op_step.
    fn exec_op(&mut self, w: u32) -> (r: Result<(), Trap>)
        requires
            old(self).wf(),
            opcode(w) == 0x33,
        ensures
            final(self).wf(),
            refines(old(self)@, final(self)@, w, r),
    {
        let rd = (w >> 7) & 0x1F;
        let f3 = (w >> 12) & 0x7;
        let r1 = (w >> 15) & 0x1F;
        let r2 = (w >> 20) & 0x1F;
        let f7 = w >> 25;
        // WHY: outside bit_vector `&` means nothing, so no field is known to be < 32.
        assert((w >> 7u32) & 0x1Fu32 < 32u32 && (w >> 12u32) & 0x7u32 < 8u32 && (w >> 15u32) & 0x1Fu32 < 32u32
            && (w >> 20u32) & 0x1Fu32 < 32u32) by (bit_vector);
        if !(f7 == 0 || (f7 == 0x20 && (f3 == 0 || f3 == 5))) {
            return Err(Trap::Illegal);
        }
        let v = alu_unit(f3, f7 == 0x20, self.regs[r1 as usize], self.regs[r2 as usize]);
        let pc = self.pc;
        self.retire(rd, v, pc.wrapping_add(4));
        Ok(())
    }

    fn exec_op_imm(&mut self, w: u32) -> (r: Result<(), Trap>)
        requires
            old(self).wf(),
            opcode(w) == 0x13,
        ensures
            final(self).wf(),
            refines(old(self)@, final(self)@, w, r),
    {
        let rd = (w >> 7) & 0x1F;
        let f3 = (w >> 12) & 0x7;
        let r1 = (w >> 15) & 0x1F;
        let f7 = w >> 25;
        assert((w >> 7u32) & 0x1Fu32 < 32u32 && (w >> 12u32) & 0x7u32 < 8u32 && (w >> 15u32) & 0x1Fu32 < 32u32)
            by (bit_vector);
        if (f3 == 1 && f7 != 0) || (f3 == 5 && f7 != 0 && f7 != 0x20) {
            return Err(Trap::Illegal);
        }
        let imm = decode_i(w);
        let v = alu_unit(f3, f3 == 5 && f7 == 0x20, self.regs[r1 as usize], imm);
        let pc = self.pc;
        self.retire(rd, v, pc.wrapping_add(4));
        Ok(())
    }

    fn exec_upper(&mut self, w: u32) -> (r: Result<(), Trap>)
        requires
            old(self).wf(),
            opcode(w) == 0x37 || opcode(w) == 0x17,
        ensures
            final(self).wf(),
            refines(old(self)@, final(self)@, w, r),
    {
        let rd = (w >> 7) & 0x1F;
        assert((w >> 7u32) & 0x1Fu32 < 32u32) by (bit_vector);
        let pc = self.pc;
        let v = if w & 0x7F == 0x37 { w & 0xFFFF_F000 } else { pc.wrapping_add(w & 0xFFFF_F000) };
        self.retire(rd, v, pc.wrapping_add(4));
        Ok(())
    }

    fn exec_jal(&mut self, w: u32) -> (r: Result<(), Trap>)
        requires
            old(self).wf(),
            opcode(w) == 0x6F,
        ensures
            final(self).wf(),
            refines(old(self)@, final(self)@, w, r),
    {
        let rd = (w >> 7) & 0x1F;
        assert((w >> 7u32) & 0x1Fu32 < 32u32) by (bit_vector);
        let pc = self.pc;
        let imm = decode_j(w);
        let t = pc.wrapping_add(imm);
        assert(t == wrap(pc + j_imm(w)));
        if t % 4 != 0 {
            return Err(Trap::Misaligned);
        }
        self.retire(rd, pc.wrapping_add(4), t);
        Ok(())
    }

    // MILESTONE (optional: change or delete)
    // JALR: Illegal unless funct3 == 0; target (rs1 + I-immediate) with bit 0 cleared.
    fn exec_jalr(&mut self, w: u32) -> (r: Result<(), Trap>)
        requires
            old(self).wf(),
            opcode(w) == 0x67,
        ensures
            final(self).wf(),
            refines(old(self)@, final(self)@, w, r),
    {
        let rd = (w >> 7) & 0x1F;
        let r1 = (w >> 15) & 0x1F;
        assert((w >> 7u32) & 0x1Fu32 < 32u32 && (w >> 15u32) & 0x1Fu32 < 32u32) by (bit_vector);
        if (w >> 12) & 0x7 != 0 {
            return Err(Trap::Illegal);
        }
        let pc = self.pc;
        // WHY: rs1 is read before retire writes rd: `jalr x1, 0(x1)` jumps to the old x1.
        let a = self.regs[r1 as usize];
        let imm = decode_i(w);
        let t = a.wrapping_add(imm) & 0xFFFF_FFFE;
        // WHY: proved with nothing more, and optional (the file verifies without the three
        // target asserts); it hands the solver the spec's form of the target.
        assert(t == wrap(a + i_imm(w)) & 0xFFFF_FFFE);
        // WHY: a precise trap returns before anything is written.
        if t % 4 != 0 {
            return Err(Trap::Misaligned);
        }
        self.retire(rd, pc.wrapping_add(4), t);
        Ok(())
    }

    // MILESTONE (optional: change or delete)
    // BRANCH: Illegal for funct3 2 and 3; the condition taken(); a taken target may trap.
    fn exec_branch(&mut self, w: u32) -> (r: Result<(), Trap>)
        requires
            old(self).wf(),
            opcode(w) == 0x63,
        ensures
            final(self).wf(),
            refines(old(self)@, final(self)@, w, r),
    {
        let f3 = (w >> 12) & 0x7;
        let r1 = (w >> 15) & 0x1F;
        let r2 = (w >> 20) & 0x1F;
        assert((w >> 12u32) & 0x7u32 < 8u32 && (w >> 15u32) & 0x1Fu32 < 32u32 && (w >> 20u32) & 0x1Fu32 < 32u32)
            by (bit_vector);
        if f3 == 2 || f3 == 3 {
            return Err(Trap::Illegal);
        }
        let tk = branch_taken(f3, self.regs[r1 as usize], self.regs[r2 as usize]);
        let pc = self.pc;
        if tk {
            let imm = decode_b(w);
            let t = pc.wrapping_add(imm);
            assert(t == wrap(pc + b_imm(w)));
            if t % 4 != 0 {
                return Err(Trap::Misaligned);
            }
            self.retire(0, 0, t);
        } else {
            self.retire(0, 0, pc.wrapping_add(4));
        }
        Ok(())
    }
}

impl Cpu {
    /* SKELETON · step
      1. Split by instruction format first. All of step's work in its own body runs out of
         resources ("Resource limit (rlimit) exceeded" on step): the verifier carries every
         arm of isa_step through every path. Give each format a helper with step's requires
         and ensures plus one requires naming its opcode, such as `opcode(w) == 0x33`; inside
         it, isa_step is just that arm. The milestones exec_op, exec_jalr and exec_branch are
         three; write OP-IMM (0x13), LUI/AUIPC (0x37, 0x17) and JAL (0x6F) the same way.     R4
      2. step is a dispatch on `w & 0x7F`: call the helper, return its result, and return
         `Err(Trap::Illegal)` for any other opcode.                                          W2
      3. One write path, the milestone retire: it writes rd unless rd is 0 and sets the pc,
         needs wf and gives it back. Every helper ends in one call of it.                    R2
      4. In each helper, the fields with the same shifts and masks as the spec fns, then one
         bit-vector fact that each register field it uses is `< 32u32` (funct3 `< 8u32`): the
         array reads and retire's `rd < 32` need them.                                       R1
      5. The traps come first: every `return Err(..)` is before retire, so a trap writes
         nothing. Illegal for a funct3/funct7 the arm rejects, Misaligned for `t % 4 != 0`.  R3
      6. Immediates: exec decoders that return a u32 `imm` with `signed(imm) == i_imm(w)`
         (b_imm, j_imm likewise), each proved by one bit-vector assert whose requires restates
         imm (R5). decode_i is `((w as i32) >> 20u32) as u32`: bits 11..0 are w bits 31..20,
         and the arithmetic shift fills every bit above with w's bit 31 (E112). decode_b and
         decode_j move fields of w into place, and every bit above the top one is a copy of
         w's bit 31 (bit 0 is 0):
           B: imm bit 12 = w bit 31, 11 = w bit 7, 10..5 = w bits 30..25, 4..1 = w bits 11..8;
           J: imm bit 20 = w bit 31, 19..12 = w bits 19..12, 11 = w bit 20, 10..1 = w bits 30..21.
         A target is a `wrapping_add` of u32s: `pc.wrapping_add(imm)` for JAL (decode_j) and a
         taken branch (decode_b); for JALR `a.wrapping_add(imm) & 0xFFFF_FFFE` (decode_i),
         where a is rs1, read before retire writes rd (they may be the same register).
         Optional: right after each, assert the target in the spec's form, such as
         `assert(t == wrap(pc + j_imm(w)));`. Each verifies with nothing more; it is the first
         thing to add if a helper runs out of resources.                                  R5 W1
      7. alu_unit computes alu() arm by arm. The exec shifts by `b & 31` need the bit-vector
         fact `b & 31u32 < 32u32` (R1's kind of fact). SLT compares signed(a) and signed(b):
         branch on the two sign bits (`a >= 0x8000_0000`) and compare as u32 when they agree,
         or compare `a as i32` values after `assert((a as i32) as int == signed(a)) by
         (bit_vector);` (a cast that does not fit is unknown outside bit_vector, E112). SRA is
         `((a as i32) >> k) as u32`. BLT and BGE can reuse the SLT arm.
      Checkpoints (on a copy of the solution). With all of step's work in its own body:
      "Resource limit (rlimit) exceeded" on step. Without the bit-vector fact in exec_op:
      "precondition not met: index in bounds for this access" on the two register reads.
      Without `rd != 0` in retire: "postcondition not satisfied" on both of its clauses.
      With exec_jalr's Misaligned test moved after retire, or with the link written before
      rs1 is read: "postcondition not satisfied" on `refines(..)`. Without the
      `& 0xFFFF_FFFE`: "assertion failed" on the target's assert. Without the shift-amount
      fact in alu_unit: "possible bit shift underflow/overflow" on the shifts. Without OP's
      Illegal test: "Resource limit (rlimit) exceeded" on exec_op; a false goal in a large
      proof often ends that way. Try a checkpoint on a copy of this file:
      `tools/check-file <copy>` verifies it as it stands.
    */
// BEGIN SPEC
    fn step(&mut self, w: u32) -> (r: Result<(), Trap>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            refines(old(self)@, final(self)@, w, r),
// END SPEC
    {
        // WHY: one body for every format runs out of resources; each helper's requires leaves
        // one arm of isa_step.
        let op = w & 0x7F;
        if op == 0x33 {
            self.exec_op(w)
        } else if op == 0x13 {
            self.exec_op_imm(w)
        } else if op == 0x37 || op == 0x17 {
            self.exec_upper(w)
        } else if op == 0x6F {
            self.exec_jal(w)
        } else if op == 0x67 {
            self.exec_jalr(w)
        } else if op == 0x63 {
            self.exec_branch(w)
        } else {
            Err(Trap::Illegal)
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Split step by instruction format (R4): one helper per opcode group, whose extra requires
    names the opcode, and a dispatch on `w & 0x7F` (W2). Every helper writes through retire,
    which keeps wf (R2); inside it come the field ranges (R1), the traps before any write (R3)
    and the targets from decoded immediates (R5). W1 is a whole helper on the guide's Panel.
H2. Helpers exec_op (0x33), exec_op_imm (0x13), exec_upper (0x37, 0x17), exec_jal (0x6F),
    exec_jalr (0x67) and exec_branch (0x63), each `requires old(self).wf(), opcode(w) == K`
    and `ensures final(self).wf(), refines(old(self)@, final(self)@, w, r)`. Decoders such as
    `fn decode_i(w: u32) -> (imm: u32) ensures signed(imm) == i_imm(w)`, each with one
    `assert(..) by (bit_vector) requires imm == ..;`; decode_b builds the sign fill as
    `(((w as i32) >> 31u32) as u32) & 0xFFFF_F000u32` and ORs in the masked, shifted fields
    (decode_j the same with `0xFFF0_0000u32`). retire:
    `if rd != 0 { self.regs[rd as usize] = v; } self.pc = npc;`. exec_branch: a branch_taken
    helper with `ensures t == taken(f3, a, b)`; BLT is `alu_unit(2, false, a, b) == 1`.
H3. exec_jalr:
        let rd = (w >> 7) & 0x1F; let r1 = (w >> 15) & 0x1F;
        assert((w >> 7u32) & 0x1Fu32 < 32u32 && (w >> 15u32) & 0x1Fu32 < 32u32) by (bit_vector);
        if (w >> 12) & 0x7 != 0 { return Err(Trap::Illegal); }
        let pc = self.pc; let a = self.regs[r1 as usize];
        let t = a.wrapping_add(decode_i(w)) & 0xFFFF_FFFE;
        assert(t == wrap(a + i_imm(w)) & 0xFFFF_FFFE);
        if t % 4 != 0 { return Err(Trap::Misaligned); }
        self.retire(rd, pc.wrapping_add(4), t); Ok(())
    exec_jal and exec_branch assert their targets the same way:
    `assert(t == wrap(pc + j_imm(w)));` and `assert(t == wrap(pc + b_imm(w)));`.
    step:
        let op = w & 0x7F;
        if op == 0x33 { self.exec_op(w) } else if op == 0x13 { self.exec_op_imm(w) }
        else if op == 0x37 || op == 0x17 { self.exec_upper(w) } else if op == 0x6F { self.exec_jal(w) }
        else if op == 0x67 { self.exec_jalr(w) } else if op == 0x63 { self.exec_branch(w) }
        else { Err(Trap::Illegal) }
*/
