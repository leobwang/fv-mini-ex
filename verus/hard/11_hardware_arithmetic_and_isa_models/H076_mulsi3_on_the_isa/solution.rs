// H076 | Verify libgcc's __mulsi3 on the ISA model | 1-2 h | machine-code proof on a spec ISA, tracing a run one step count at a time, run composition, HALT fixed point absorbs a data-dependent step count, loop lemma for every count >= a bound, bit_vector bridges for & >> <<, wrapped factor modulo 2^32, pow2 measure, by (compute)
// GOAL
//   libgcc's __mulsi3 is the routine a RISC-V compiler calls for a 32-bit multiply on a core
//   without the M extension. Prove that its machine code leaves the product in a0, on a
//   spec-level model of the RV32I instructions it uses (RISC-V Unprivileged ISA 20191213;
//   ADDI, ADD, ANDI, SLLI, SRLI, BEQ and BNE only, already decoded into enum Instr; imm is
//   already sign-extended to 32 bits). A state St has the registers regs (32 u32 words; regs[r]
//   is register xr) and pc, the index of the next instruction: not a byte address, so a branch
//   offset off counts instructions. reg and set_reg read and write a register with x0
//   hardwired: it reads as 0 and a write to it is dropped. wrap(x) is x mod 2^32 as a u32;
//   x << k and x >> k shift a u32 left or right by k places (bits pushed past either end are
//   lost); & is bitwise AND. fetch gives the instruction at pc, or Halt past the program's end;
//   Halt steps to itself (it stands for `ret`). step(p, s) runs one instruction of program p,
//   and run(p, s, k) runs k of them. mulsi3() is the routine, where a0, a1, a2, a3 are x10,
//   x11, x12, x13: a2 = a0; a0 = 0; then a do-while loop: if the low bit of a1 is 1, a0 += a2;
//   a1 >>= 1; a2 <<= 1; go round again while a1 != 0. Index 8 is Halt. A round takes 5 or 6
//   steps and there are at most 32 rounds, so bound() = 2 + 32 * 6 + 1 steps are enough:
//   mulsi3_correct says that bound() steps from pc 0 end at Halt with a0 == wrap(a0 * a1), the
//   product of the starting a0 and a1.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The proof fn at the end has a SKELETON: the order in which those entries are used. It also
//   plans the five milestones above it, which carry the proof.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
enum Instr {
    Addi { rd: u32, rs1: u32, imm: u32 },
    Add { rd: u32, rs1: u32, rs2: u32 },
    Andi { rd: u32, rs1: u32, imm: u32 },
    Slli { rd: u32, rs1: u32, shamt: u32 },
    Srli { rd: u32, rs1: u32, shamt: u32 },
    Beq { rs1: u32, rs2: u32, off: int },
    Bne { rs1: u32, rs2: u32, off: int },
    Halt,
}

struct St {
    regs: Seq<u32>,
    pc: int,
}

spec fn wrap(x: int) -> u32 {
    (x % 0x1_0000_0000) as u32
}

spec fn reg(regs: Seq<u32>, r: u32) -> u32 {
    if r == 0 { 0 } else { regs[r as int] }
}

spec fn set_reg(regs: Seq<u32>, r: u32, v: u32) -> Seq<u32> {
    if r == 0 { regs } else { regs.update(r as int, v) }
}

spec fn fetch(p: Seq<Instr>, pc: int) -> Instr {
    if 0 <= pc < p.len() { p[pc] } else { Instr::Halt }
}

spec fn step(p: Seq<Instr>, s: St) -> St {
    let x = s.regs;
    let next = s.pc + 1;
    match fetch(p, s.pc) {
        Instr::Addi { rd, rs1, imm } => St { regs: set_reg(x, rd, wrap(reg(x, rs1) + imm)), pc: next },
        Instr::Add { rd, rs1, rs2 } => St { regs: set_reg(x, rd, wrap(reg(x, rs1) + reg(x, rs2))), pc: next },
        Instr::Andi { rd, rs1, imm } => St { regs: set_reg(x, rd, reg(x, rs1) & imm), pc: next },
        Instr::Slli { rd, rs1, shamt } => St { regs: set_reg(x, rd, reg(x, rs1) << shamt), pc: next },
        Instr::Srli { rd, rs1, shamt } => St { regs: set_reg(x, rd, reg(x, rs1) >> shamt), pc: next },
        Instr::Beq { rs1, rs2, off } => St { regs: x, pc: if reg(x, rs1) == reg(x, rs2) { s.pc + off } else { next } },
        Instr::Bne { rs1, rs2, off } => St { regs: x, pc: if reg(x, rs1) != reg(x, rs2) { s.pc + off } else { next } },
        Instr::Halt => s,
    }
}

spec fn run(p: Seq<Instr>, s: St, k: nat) -> St
    decreases k,
{
    if k == 0 { s } else { step(p, run(p, s, (k - 1) as nat)) }
}

// libgcc/config/riscv/muldi3.S, __mulsi3 on RV32 (`ret` replaced by Halt).
spec fn mulsi3() -> Seq<Instr> {
    seq![
        Instr::Addi { rd: 12, rs1: 10, imm: 0 },    // 0:     mv   a2, a0
        Instr::Addi { rd: 10, rs1: 0, imm: 0 },     // 1:     li   a0, 0
        Instr::Andi { rd: 13, rs1: 11, imm: 1 },    // 2: L1: andi a3, a1, 1
        Instr::Beq { rs1: 13, rs2: 0, off: 2 },     // 3:     beqz a3, L2
        Instr::Add { rd: 10, rs1: 10, rs2: 12 },    // 4:     add  a0, a0, a2
        Instr::Srli { rd: 11, rs1: 11, shamt: 1 },  // 5: L2: srli a1, a1, 1
        Instr::Slli { rd: 12, rs1: 12, shamt: 1 },  // 6:     slli a2, a2, 1
        Instr::Bne { rs1: 11, rs2: 0, off: -5 },    // 7:     bnez a1, L1
        Instr::Halt,                                // 8:     ret
    ]
}

spec fn bound() -> nat {
    2 + 32 * 6 + 1
}
// END SPEC

// MILESTONE (optional: change or delete)
// Running a + b steps is running a steps, then b more.
proof fn run_add(p: Seq<Instr>, s: St, a: nat, b: nat)
    ensures
        run(p, s, a + b) == run(p, run(p, s, a), b),
    decreases b,
{
    if b > 0 {
        run_add(p, s, a, (b - 1) as nat);
    }
}

// MILESTONE (optional: change or delete)
// At Halt (index 8) the machine stays put, for any number of steps.
proof fn halt_fixed(s: St, k: nat)
    requires
        s.pc == 8,
    ensures
        run(mulsi3(), s, k) == s,
    decreases k,
{
    if k > 0 {
        halt_fixed(s, (k - 1) as nat);
    }
}

// MILESTONE (optional: change or delete)
// One round of the loop from L1 (index 2): 5 + (a1 % 2) steps, ending at L1 again while
// a1 / 2 != 0 and at Halt after the last round.
proof fn one_iteration(s: St)
    requires
        s.pc == 2,
        s.regs.len() == 32,
    ensures
        run(mulsi3(), s, (5 + s.regs[11] % 2) as nat).regs.len() == 32,
        run(mulsi3(), s, (5 + s.regs[11] % 2) as nat).regs[10]
            == if s.regs[11] % 2 == 1 { wrap(s.regs[10] + s.regs[12]) } else { s.regs[10] },
        run(mulsi3(), s, (5 + s.regs[11] % 2) as nat).regs[11] == s.regs[11] / 2,
        run(mulsi3(), s, (5 + s.regs[11] % 2) as nat).regs[12] == wrap(2 * s.regs[12]),
        run(mulsi3(), s, (5 + s.regs[11] % 2) as nat).pc == if s.regs[11] / 2 != 0 { 2int } else { 8int },
{
    let p = mulsi3();
    let x = s.regs;
    let (a0, a1, a2) = (x[10], x[11], x[12]);
    // WHY: outside bit_vector, &, >> and << have no arithmetic meaning (E111).
    assert(a1 & 1u32 == a1 % 2 && a1 >> 1u32 == a1 / 2 && a2 << 1u32 == wrap(2 * a2)) by (bit_vector);
    // WHY: run unfolds one level per mention; the state after 0 steps starts the chain.
    assert(run(p, s, 0) == s);
    let x1 = x.update(13, a1 % 2);
    assert(run(p, s, 1) == St { regs: x1, pc: 3 });
    if a1 % 2 == 1 {
        assert(run(p, s, 2) == St { regs: x1, pc: 4 });
        let x3 = x1.update(10, wrap(a0 + a2));
        assert(run(p, s, 3) == St { regs: x3, pc: 5 });
        let x4 = x3.update(11, a1 / 2);
        assert(run(p, s, 4) == St { regs: x4, pc: 6 });
        let x5 = x4.update(12, wrap(2 * a2));
        assert(run(p, s, 5) == St { regs: x5, pc: 7 });
        // WHY: the ensures mentions the run of 6, one level above this one: no assert needed.
    } else {
        assert(run(p, s, 2) == St { regs: x1, pc: 5 });
        let x4 = x1.update(11, a1 / 2);
        assert(run(p, s, 3) == St { regs: x4, pc: 6 });
        let x5 = x4.update(12, wrap(2 * a2));
        assert(run(p, s, 4) == St { regs: x5, pc: 7 });
    }
}

// MILESTONE (optional: change or delete)
// The loop invariant modulo 2^32: a0 + a2 * a1 is the same before and after a round.
proof fn mac_step(a0: u32, a1: u32, a2: u32)
    ensures
        wrap((if a1 % 2 == 1 { wrap(a0 + a2) } else { a0 }) + wrap(2 * a2) * (a1 / 2)) == wrap(a0 + a2 * a1),
{
    let h = a1 / 2;
    let q = (2 * a2) / 0x1_0000_0000;
    // WHY: the solver does not multiply out a product with a wrapped factor; the multiple
    // of 2^32 left over then vanishes by itself, since the modulus is a literal.
    assert(wrap(2 * a2) * h == (2 * a2) * h - 0x1_0000_0000 * (q * h)) by (nonlinear_arith)
        requires wrap(2 * a2) == 2 * a2 - 0x1_0000_0000 * q;
    if a1 % 2 == 1 {
        assert(a2 * a1 == a2 + (2 * a2) * h) by (nonlinear_arith) requires a1 == 2 * h + 1;
    } else {
        assert(a2 * a1 == (2 * a2) * h) by (nonlinear_arith) requires a1 == 2 * h;
    }
}

// pow2(n) is 2^n; loop_lemma measures a1 by it (a1 < 2^j: at most j rounds are left).
spec fn pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * pow2((n - 1) as nat) }
}

// MILESTONE (optional: change or delete)
// From L1 with a1 < 2^j, every count k >= 6 * j ends at Halt with a0 == wrap(a0 + a2 * a1).
proof fn loop_lemma(s: St, j: nat, k: nat)
    requires
        s.pc == 2,
        s.regs.len() == 32,
        1 <= j,
        s.regs[11] < pow2(j),
        k >= 6 * j,
    ensures
        run(mulsi3(), s, k).pc == 8,
        run(mulsi3(), s, k).regs[10] == wrap(s.regs[10] + s.regs[12] * s.regs[11]),
    decreases j,
{
    let p = mulsi3();
    let (a0, a1, a2) = (s.regs[10], s.regs[11], s.regs[12]);
    let n = (5 + a1 % 2) as nat;
    one_iteration(s);
    let t = run(p, s, n);
    run_add(p, s, n, (k - n) as nat);
    mac_step(a0, a1, a2);
    if a1 / 2 == 0 {
        // WHY: the last round may end early; the spare steps are absorbed at Halt.
        halt_fixed(t, (k - n) as nat);
    } else {
        // WHY: at j == 1, pow2(1) unfolds to 2 * pow2(0), which stays folded until mentioned.
        assert(pow2(0) == 1);
        loop_lemma(t, (j - 1) as nat, (k - n) as nat);
    }
}

/* SKELETON · mulsi3_correct
  Prove the milestones first (any order), then this function. Each names its entries.
  1. run_add: induction on the count the definition of run peels off. run(p, s, k) is
     step(p, run(p, s, (k - 1) as nat)): the LAST step comes off, so induct on b, not a. One
     recursive call. R3 is a different split (first step, then k more), but the same induction
     on the count run peels.                                                                      R3
  2. halt_fixed: index 8 holds Halt, which steps to itself, so one recursive call does it.        R4
  3. one_iteration: first one bit_vector fact that ties the three bit operations of a round
     (a1 & 1u32, a1 >> 1u32, a2 << 1u32) to % 2, / 2 and wrap (R2). Then split on the low bit
     (when it is 0, the BEQ is taken and skips the ADD) and trace the round: the state after
     0 steps, then the state after each further count as an explicit St { regs: .., pc: .. },
     whose regs is the starting regs with one .update(..) per register written so far (R1).
     Stop one count short of the round's length: the ensures mentions the full run, which
     unfolds one level from the last assert. Its count (5 + s.regs[11] % 2) as nat needs no
     fact that it is 6 or 5 in a branch: the solver matches it by itself.                      R2 R1
  4. mac_step: h is a1 / 2. Multiply out the wrapped factor wrap(2 * a2) * h (R5). Then, per
     value of the low bit, write a2 * a1 in the shape the left side has, with a1 == 2 * h + 1
     or a1 == 2 * h (M136 R3).                                                                    R5
  5. loop_lemma: one_iteration on s; with n the round's length (5 + a1 % 2) as nat, run_add
     splits k into n and (k - n) as nat; mac_step on the three registers. Then: if a1 / 2 is 0,
     the round ended at Halt and halt_fixed absorbs the remaining steps; otherwise call
     loop_lemma at (j - 1) as nat on the state after the round, which needs the base value of
     pow2 mentioned (R6). W1 is the same plan on the guide's lift.                             R6 W1
  6. mulsi3_correct: trace the start as in step 3: assert the states after 0 and after 1
     step; the state after 2 needs no assert, since the call below mentions it. Bound a1 by
     pow2(32) (R7). Then loop_lemma from the state after 2 steps with j = 32 and the remaining
     193 steps, and run_add to join the two parts. A literal sum passed to wrap needs a
     suffix: wrap(0int), not wrap(0 + 0), which Rust types as nat ("mismatched types").        R1 R7
  Checkpoints. Without step 1's or step 2's recursive call: "postcondition not satisfied" on
  that milestone's ensures. In step 3, without the state after 0 steps: "assertion failed" on
  the assert for 1 step; without a later count's assert: "assertion failed" on the next count's
  (for the 1-step assert, on both branches' 2-step asserts), and for a branch's last assert
  "postcondition not satisfied" on the ensures; without the bit_vector fact: "assertion failed"
  on the odd branch's 2-step and 4-step asserts if the 1-step state writes a3 as a1 & 1u32 (the
  form set_reg produces), and on the 1-step assert and the odd branch's 4-step assert if it
  writes a3 as a1 % 2. With reveal_with_fuel(run, 7) in place of the trace and of the split:
  "Resource limit (rlimit) exceeded" on one_iteration. Fuel 7 with the split kept verifies too;
  the trace is the route that names every state, so an error points at the one count that is
  wrong. In step 4, without the wrapped factor's multiply-out: "postcondition not satisfied". In
  step 5, without the pow2 base value: "precondition not satisfied" on the recursive call's
  `1 <= j`; without the mac_step call: "postcondition not satisfied" on the regs[10] clause
  only; without halt_fixed or run_add: "postcondition not satisfied" on both clauses. In step 6,
  without the 1-step assert: "precondition not satisfied" on the loop_lemma call's `s.pc == 2`
  and "postcondition not satisfied" on the regs[10] clause; without the pow2(32) fact:
  "precondition not satisfied" on the loop_lemma call's `s.regs[11] < pow2(j)`; without run_add:
  "postcondition not satisfied" on both clauses. Try a checkpoint on a copy of this file:
  `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
proof fn mulsi3_correct(s0: St)
    requires
        s0.pc == 0,
        s0.regs.len() == 32,
    ensures
        run(mulsi3(), s0, bound()).pc == 8,
        run(mulsi3(), s0, bound()).regs[10] == wrap(s0.regs[10] * s0.regs[11]),
// END SPEC
{
    let p = mulsi3();
    let x = s0.regs;
    assert(run(p, s0, 0) == s0);
    let x1 = x.update(12, x[10]);
    assert(run(p, s0, 1) == St { regs: x1, pc: 1 });
    assert(pow2(32) == 0x1_0000_0000) by (compute);
    loop_lemma(run(p, s0, 2), 32, 193);
    run_add(p, s0, 2, 193);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. It is a loop proof over machine steps: one round traced state by state (one_iteration,
    R1 with R2's bridges), the invariant modulo 2^32 (mac_step, R5), and a loop lemma by
    induction on the number of rounds left (loop_lemma), which needs two facts about run:
    composition and the Halt fixed point (R3, R4). W1 is that plan on the guide's lift.
H2. The loop lemma holds for EVERY count k >= 6 * j, not one exact count: a round's length
    depends on a bit of a1, and the spare steps after the last round are absorbed at Halt.
    Its measure is j, with a1 < pow2(j); after a round a1 / 2 < pow2((j - 1) as nat). The
    invariant is a0 + a2 * a1 == A * B modulo 2^32 (A, B the starting a0, a1), so loop_lemma
    ends with wrap(a0 + a2 * a1) for the registers it starts from. In mulsi3_correct after
    two steps a0 is 0 and a2 is the old a0, and pow2(32) == 2^32 by (compute) bounds a1.
H3. run_add: if b > 0 { run_add(p, s, a, (b - 1) as nat); }   halt_fixed: the same shape.
    one_iteration, with x = s.regs and (a0, a1, a2) = (x[10], x[11], x[12]):
      assert(a1 & 1u32 == a1 % 2 && a1 >> 1u32 == a1 / 2 && a2 << 1u32 == wrap(2 * a2)) by (bit_vector);
      assert(run(p, s, 0) == s); let x1 = x.update(13, a1 % 2);
      assert(run(p, s, 1) == St { regs: x1, pc: 3 });
      if a1 % 2 == 1 { pc 4, then x1.update(10, wrap(a0 + a2)) at pc 5, .. } else { pc 5, .. }
    mac_step: let h = a1 / 2; let q = (2 * a2) / 0x1_0000_0000;
      assert(wrap(2 * a2) * h == (2 * a2) * h - 0x1_0000_0000 * (q * h)) by (nonlinear_arith)
          requires wrap(2 * a2) == 2 * a2 - 0x1_0000_0000 * q;
      odd: assert(a2 * a1 == a2 + (2 * a2) * h) by (nonlinear_arith) requires a1 == 2 * h + 1;
    loop_lemma: let n = (5 + a1 % 2) as nat; one_iteration(s); run_add(p, s, n, (k - n) as nat);
      mac_step(a0, a1, a2); then halt_fixed(run(p, s, n), (k - n) as nat), or
      assert(pow2(0) == 1); loop_lemma(run(p, s, n), (j - 1) as nat, (k - n) as nat);
    mulsi3_correct: the trace to 1 step, assert(pow2(32) == 0x1_0000_0000) by (compute);
      loop_lemma(run(p, s0, 2), 32, 193); run_add(p, s0, 2, 193);
*/
