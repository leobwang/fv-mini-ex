// H077 | Pipelined datapath with forwarding refines the ISA | 1-1.5 h | refinement by flushing (Burch-Dill), learner-written invariant over Option latches, bypassed values in the invariant, load-use stall as a stutter step, x0 hardwired, induction over two runs, milestones [R37]
// GOAL
//   A four-stage pipeline refines the ISA it implements (RISC-V Unprivileged ISA 20191213, RV32I;
//   ADD, SUB, AND, OR, XOR, ADDI and LW only, already decoded; no branches, stores or traps).
//   ISA. An Instr has an op, register numbers rd, rs1, rs2 and imm (sign-extended to 32 bits;
//   ADDI and LW use imm, the others rs2); wf(p) says every register number in p is < 32.
//   reg(regs, r) reads register r of a Seq<u32> and set_reg writes it, with x0 hardwired (it
//   reads 0, a write to it is dropped). wrap(x) is x mod 2^32. alu(i, a, b) is i's result on
//   operands a and b, and for LW the address wrap(a + imm). load(dmem, addr) reads the word
//   memory dmem at index addr / 4 (0 past its end). result(dmem, i, regs) is the value i writes
//   to rd. A program p is a Seq<Instr> indexed by pc (an instruction number, not a byte
//   address); dmem is never written. An IsaState is regs (a Seq<u32>) and pc. isa_step runs
//   p[pc] and moves pc on (past the end it changes nothing); isa_run(s, n) is n steps, the
//   LAST one outermost.
//   Pipeline. A Pipe holds the register file rf, the fetch pc fpc and three latches: idex (the
//   pc of a fetched instruction), exmem and memwb (a Lat: pc and the value computed so far);
//   None is an empty latch (a bubble). One cycle, pipe_step, works on the old latches: WB writes
//   memwb into rf (wb_rf); MEM moves exmem to memwb, doing LW's load (mem_stage); EX runs alu on
//   idex's instruction with operands from the bypass network fwd (x0 is 0, then the newest
//   result: exmem, then memwb, then rf); fetch puts fpc into idex. stalled: exmem holds an LW
//   whose rd != 0 is a source of idex's instruction; then EX gets a bubble and idex and fpc
//   stay. init(rf) is the empty pipeline, pipe_run(ps, n) is n cycles. oldest(ps) is the pc in
//   memwb, else exmem, else idex, else fpc; in_flight(ps) counts the full latches. flush(ps)
//   runs the ISA from regs rf and pc oldest(ps) for in_flight(ps) steps: it finishes the
//   instructions in flight.
//   Prove, for every state reached from init(rf) with 32 registers: a stall cycle, or one
//   with nothing left to fetch, leaves flush unchanged (stutter); any other cycle is one
//   isa_step of flush (commute); so after n cycles, flush is the ISA run from (rf, pc 0) for as
//   many steps as instructions were fetched (refines).
//
// GUIDE
//   Entries R1–R4 and worked combinations W1–W3, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Your invariant inv and the three proof fns below each have a SKELETON: the order in which
//   those entries are used. The four milestones between them carry the proof; inv_step is a
//   provided check, not a milestone.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
enum Op { Add, Sub, And, Or, Xor, Addi, Lw }

struct Instr {
    op: Op,
    rd: u32,
    rs1: u32,
    rs2: u32,
    imm: u32,
}

spec fn wf(p: Seq<Instr>) -> bool {
    forall|k: int| #![trigger p[k]] 0 <= k < p.len() ==> p[k].rd < 32 && p[k].rs1 < 32 && p[k].rs2 < 32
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

spec fn alu(i: Instr, a: u32, b: u32) -> u32 {
    match i.op {
        Op::Add => wrap(a + b),
        Op::Sub => wrap(a - b),
        Op::And => a & b,
        Op::Or => a | b,
        Op::Xor => a ^ b,
        Op::Addi => wrap(a + i.imm),
        Op::Lw => wrap(a + i.imm),
    }
}

spec fn load(dmem: Seq<u32>, addr: u32) -> u32 {
    if addr / 4 < dmem.len() { dmem[(addr / 4) as int] } else { 0 }
}

spec fn result(dmem: Seq<u32>, i: Instr, regs: Seq<u32>) -> u32 {
    let a = reg(regs, i.rs1);
    let b = reg(regs, i.rs2);
    if i.op is Lw { load(dmem, wrap(a + i.imm)) } else { alu(i, a, b) }
}

struct IsaState {
    regs: Seq<u32>,
    pc: nat,
}

spec fn isa_step(p: Seq<Instr>, dmem: Seq<u32>, s: IsaState) -> IsaState {
    if s.pc < p.len() {
        let i = p[s.pc as int];
        IsaState { regs: set_reg(s.regs, i.rd, result(dmem, i, s.regs)), pc: s.pc + 1 }
    } else {
        s
    }
}

spec fn isa_run(p: Seq<Instr>, dmem: Seq<u32>, s: IsaState, n: nat) -> IsaState
    decreases n,
{
    if n == 0 { s } else { isa_step(p, dmem, isa_run(p, dmem, s, (n - 1) as nat)) }
}

struct Lat {
    pc: nat,
    val: u32,
}

struct Pipe {
    rf: Seq<u32>,
    fpc: nat,
    idex: Option<nat>,
    exmem: Option<Lat>,
    memwb: Option<Lat>,
}

spec fn init(rf: Seq<u32>) -> Pipe {
    Pipe { rf, fpc: 0, idex: None, exmem: None, memwb: None }
}

spec fn wb_rf(p: Seq<Instr>, ps: Pipe) -> Seq<u32> {
    match ps.memwb {
        Some(l) => set_reg(ps.rf, p[l.pc as int].rd, l.val),
        None => ps.rf,
    }
}

spec fn fwd(p: Seq<Instr>, ps: Pipe, r: u32) -> u32 {
    if r == 0 {
        0
    } else if ps.exmem is Some && p[ps.exmem->0.pc as int].rd == r {
        ps.exmem->0.val
    } else if ps.memwb is Some && p[ps.memwb->0.pc as int].rd == r {
        ps.memwb->0.val
    } else {
        ps.rf[r as int]
    }
}

spec fn stalled(p: Seq<Instr>, ps: Pipe) -> bool {
    match (ps.idex, ps.exmem) {
        (Some(k), Some(l)) => {
            let ld = p[l.pc as int];
            let i = p[k as int];
            let uses_rs2 = !(i.op is Addi) && !(i.op is Lw);
            ld.op is Lw && ld.rd != 0 && (ld.rd == i.rs1 || (uses_rs2 && ld.rd == i.rs2))
        },
        _ => false,
    }
}

spec fn mem_stage(dmem: Seq<u32>, i: Instr, v: u32) -> u32 {
    if i.op is Lw { load(dmem, v) } else { v }
}

spec fn pipe_step(p: Seq<Instr>, dmem: Seq<u32>, ps: Pipe) -> Pipe {
    let stall = stalled(p, ps);
    let fetch = !stall && ps.fpc < p.len();
    Pipe {
        rf: wb_rf(p, ps),
        memwb: match ps.exmem {
            Some(l) => Some(Lat { pc: l.pc, val: mem_stage(dmem, p[l.pc as int], l.val) }),
            None => None,
        },
        exmem: if stall {
            None
        } else {
            match ps.idex {
                Some(k) => Some(Lat {
                    pc: k,
                    val: alu(p[k as int], fwd(p, ps, p[k as int].rs1), fwd(p, ps, p[k as int].rs2)),
                }),
                None => None,
            }
        },
        idex: if stall { ps.idex } else if fetch { Some(ps.fpc) } else { None },
        fpc: if fetch { ps.fpc + 1 } else { ps.fpc },
    }
}

spec fn pipe_run(p: Seq<Instr>, dmem: Seq<u32>, ps: Pipe, n: nat) -> Pipe
    decreases n,
{
    if n == 0 { ps } else { pipe_step(p, dmem, pipe_run(p, dmem, ps, (n - 1) as nat)) }
}

spec fn oldest(ps: Pipe) -> nat {
    match ps.memwb {
        Some(l) => l.pc,
        None => match ps.exmem {
            Some(l) => l.pc,
            None => match ps.idex {
                Some(k) => k,
                None => ps.fpc,
            },
        },
    }
}

spec fn in_flight(ps: Pipe) -> nat {
    (if ps.memwb is Some { 1nat } else { 0nat }) + (if ps.exmem is Some { 1nat } else { 0nat })
        + (if ps.idex is Some { 1nat } else { 0nat })
}

spec fn flush(p: Seq<Instr>, dmem: Seq<u32>, ps: Pipe) -> IsaState {
    isa_run(p, dmem, IsaState { regs: ps.rf, pc: oldest(ps) }, in_flight(ps))
}
// END SPEC

/* SKELETON · inv
  Your invariant: what holds in every state reached from init(rf). The milestones and the
  theorems below use it; the formulas are yours. Write it as `&&&` parts, one
  `ps.<latch> matches Some(l) ==> …` per fact about a latch (R1). Roles of the parts:
    a. the register file has 32 entries (reg and set_reg index into it)
    b. fpc is at most p.len()
    c. the in-flight pcs are consecutive and in age order: MEM/WB holds the oldest instruction,
       then EX/MEM, then ID/EX, and the youngest is fpc - 1; an empty latch is skipped. Name
       with `let` the pc that follows each latch's instruction, then say that latch's pc + 1
       is it: one part per latch                                                             R1
    d. the MEM/WB value is what its instruction writes in the ISA, from the register file rf
    e. the EX/MEM value is what alu gave its instruction on the operands the ISA reads for it.
       Work out which register-file state those operands match: EX read them through fwd one
       cycle earlier, when the instruction now in MEM/WB was in EX/MEM. Name that state with
       the frozen spec, not with a formula of your own.
    ID/EX holds no value yet: its operands are read in EX, which is where fwd does its work.
  inv_step (one cycle keeps inv) is a provided check with no proof text: pipe_step is not
  recursive, and the solver splits its cases by itself (R1). When a part is missing, the ✘ in the tree under
  inv_step's failure marks the part of the NEW state that inv cannot give back.
  While inv is `true // TODO`, inv_step and run_inv verify with empty bodies; they are done
  only once inv is written.
  Checkpoints (on a copy of your finished file: `tools/check-file <copy>`), each a part
  deleted. Without a: "postcondition not satisfied" on inv_step, ✘ on e. Without b: the
  same, and "postcondition not satisfied" on flush_retire. Without c's ID/EX part: inv_step
  with ✘ on c's EX/MEM part, and flush_retire. Without c's EX/MEM part: inv_step with ✘ on
  c's MEM/WB part, and flush_retire. Without c's MEM/WB part: flush_retire, stutter and
  commute fail, and inv_step does not. Without d: flush_retire only. Without e: inv_step,
  with ✘ on d. With e stated against the wrong register-file state: inv_step, with ✘ on d
  and on e.
*/
// MILESTONE (optional: change or delete; inv_step, run_inv and flush_retire use inv)
// What holds in every pipeline state reached from init(rf).
spec fn inv(p: Seq<Instr>, dmem: Seq<u32>, ps: Pipe) -> bool {
    // WHY: the pc that follows each full latch, bubbles skipped; inv chains the in-flight pcs.
    let after_ex = match ps.idex { Some(k) => k, None => ps.fpc };
    let after_wb = match ps.exmem { Some(l) => l.pc, None => after_ex };
    &&& ps.rf.len() == 32
    &&& ps.fpc <= p.len()
    &&& ps.idex matches Some(k) ==> k + 1 == ps.fpc
    &&& ps.exmem matches Some(l) ==> l.pc + 1 == after_ex
    &&& ps.memwb matches Some(l) ==> l.pc + 1 == after_wb
    &&& ps.memwb matches Some(l) ==> l.val == result(dmem, p[l.pc as int], ps.rf)
    // WHY: EX ran with the MEM/WB value bypassed in, so its operands are those of wb_rf, not rf.
    &&& ps.exmem matches Some(l) ==> l.val == alu(p[l.pc as int],
            reg(wb_rf(p, ps), p[l.pc as int].rs1), reg(wb_rf(p, ps), p[l.pc as int].rs2))
}

// PROVIDED CHECK (keep it; nothing to write): one cycle keeps inv. The empty body verifies once
// inv is inductive; when inv is too weak, the failure is reported here, part by part.
proof fn inv_step(p: Seq<Instr>, dmem: Seq<u32>, ps: Pipe)
    requires
        wf(p),
        inv(p, dmem, ps),
    ensures
        inv(p, dmem, pipe_step(p, dmem, ps)),
{
    // WHY: no proof text. pipe_step is not recursive, so the solver splits its cases (stall,
    // fetch, each latch full or empty) by itself; inv only has to say enough.
}

// MILESTONE (optional: change or delete)
// inv holds after any number of cycles from the empty pipeline.
proof fn run_inv(p: Seq<Instr>, dmem: Seq<u32>, rf: Seq<u32>, n: nat)
    requires
        wf(p),
        rf.len() == 32,
    ensures
        inv(p, dmem, pipe_run(p, dmem, init(rf), n)),
    decreases n,
{
    if n > 0 {
        run_inv(p, dmem, rf, (n - 1) as nat);
        inv_step(p, dmem, pipe_run(p, dmem, init(rf), (n - 1) as nat));
    }
}

// MILESTONE (optional: change or delete)
// One ISA step first, then n more, is n + 1 steps.
proof fn run_shift(p: Seq<Instr>, dmem: Seq<u32>, s: IsaState, n: nat)
    ensures
        isa_run(p, dmem, isa_step(p, dmem, s), n) == isa_run(p, dmem, s, n + 1),
    decreases n,
{
    if n > 0 {
        run_shift(p, dmem, s, (n - 1) as nat);
    } else {
        // WHY: isa_run(s, 1) unfolds to isa_step(isa_run(s, 0)); that inner call stays folded.
        assert(isa_run(p, dmem, s, 0) == s);
    }
}

// MILESTONE (optional: change or delete)
// flush, restarted after the MEM/WB instruction has written back.
proof fn flush_retire(p: Seq<Instr>, dmem: Seq<u32>, ps: Pipe)
    requires
        wf(p),
        inv(p, dmem, ps),
        ps.memwb is Some,
    ensures
        flush(p, dmem, ps)
            == isa_run(p, dmem, IsaState { regs: wb_rf(p, ps), pc: oldest(ps) + 1 }, (in_flight(ps) - 1) as nat),
{
    run_shift(p, dmem, IsaState { regs: ps.rf, pc: oldest(ps) }, (in_flight(ps) - 1) as nat);
}

/* SKELETON · stutter
  Prove the milestones above first, in order; each names its entry.
  1. run_inv: induction on n (R2). The call at (n - 1) as nat, then inv_step on the state one
     cycle earlier. The base, init(rf), needs nothing.                                       R2
  2. run_shift: one ISA step moved from the end of a run to its front. isa_run peels its LAST
     step, so this is an induction on n: the call at (n - 1) as nat, and in the base an
     assert that mentions isa_run(p, dmem, s, 0).                                            R3
  3. flush_retire: flush starts at the MEM/WB instruction (oldest(ps)). One isa_step from
     there is that instruction's write-back: regs wb_rf(p, ps), pc oldest(ps) + 1 (inv's b, c
     and d say so). run_shift at flush's start state turns flush into the rest of the run.   R4
  4. stutter itself: name the reached state, pipe_run(p, dmem, init(rf), n); call run_inv at n;
     when its MEM/WB latch is full, call flush_retire on it. A stall or an empty fetch adds
     no instruction. With MEM/WB full, the write-back moves flush's start one pc on, with one
     instruction fewer to run (flush_retire); with it empty, flush keeps its start and its
     count. Either way the next flush is the same run.                                       W2
  Checkpoints. Without run_shift's base assert, or without its call: "postcondition not
  satisfied" on run_shift. Without the run_inv call in stutter: "precondition not satisfied"
  at the flush_retire call (✘ inv(p, dmem, ps)) and "postcondition not satisfied". Without
  the flush_retire call: "postcondition not satisfied". run_inv without its inv_step call
  still verifies (the solver repeats the case split there); keep the call, so that a weak
  inv is reported at inv_step, where the tree is short.
*/
// BEGIN SPEC
proof fn stutter(p: Seq<Instr>, dmem: Seq<u32>, rf: Seq<u32>, n: nat)
    requires
        wf(p),
        rf.len() == 32,
        stalled(p, pipe_run(p, dmem, init(rf), n)) || pipe_run(p, dmem, init(rf), n).fpc >= p.len(),
    ensures
        flush(p, dmem, pipe_run(p, dmem, init(rf), n + 1)) == flush(p, dmem, pipe_run(p, dmem, init(rf), n)),
// END SPEC
{
    let ps = pipe_run(p, dmem, init(rf), n);
    run_inv(p, dmem, rf, n);
    if ps.memwb is Some {
        flush_retire(p, dmem, ps);
    }
}

/* SKELETON · commute
  1. The same two calls as stutter: run_inv at n, then flush_retire when MEM/WB is full.     W1
  2. Nothing else. The cycle now fetches p[fpc]. With MEM/WB empty, the next flush runs one
     more instruction from the same start; with MEM/WB full, the same number from one pc on
     (flush_retire). Either way that is isa_step after flush(ps), since isa_run peels its
     LAST step.
  Checkpoints. Without the flush_retire call: "postcondition not satisfied". Without the
  run_inv call: "precondition not satisfied" at the flush_retire call and "postcondition not
  satisfied".
*/
// BEGIN SPEC
proof fn commute(p: Seq<Instr>, dmem: Seq<u32>, rf: Seq<u32>, n: nat)
    requires
        wf(p),
        rf.len() == 32,
        !stalled(p, pipe_run(p, dmem, init(rf), n)),
        pipe_run(p, dmem, init(rf), n).fpc < p.len(),
    ensures
        flush(p, dmem, pipe_run(p, dmem, init(rf), n + 1))
            == isa_step(p, dmem, flush(p, dmem, pipe_run(p, dmem, init(rf), n))),
// END SPEC
{
    let ps = pipe_run(p, dmem, init(rf), n);
    run_inv(p, dmem, rf, n);
    if ps.memwb is Some {
        // WHY: flush restarts one pc later from wb_rf, which is where the next cycle's flush starts.
        flush_retire(p, dmem, ps);
    }
}

/* SKELETON · refines
  Induction on n (W3).
  1. Base, n == 0: nothing. flush(init(rf)) is isa_run for 0 steps from (rf, pc 0), and fpc is 0.
  2. Step: the call at m = (n - 1) as nat.                                                    W3
  3. The cycle from the state after m cycles is a stutter or a commute. Each lemma has its own
     `requires`: test stutter's condition with if/else and call the lemma that applies. In
     the stutter case fpc stays; in the commute case fpc goes up by one and isa_run peels
     its last step.                                                                          W3
  Checkpoints. Without the call at m, or without either branch's call: "postcondition not
  satisfied".
*/
// BEGIN SPEC
proof fn refines(p: Seq<Instr>, dmem: Seq<u32>, rf: Seq<u32>, n: nat)
    requires
        wf(p),
        rf.len() == 32,
    ensures
        flush(p, dmem, pipe_run(p, dmem, init(rf), n))
            == isa_run(p, dmem, IsaState { regs: rf, pc: 0 }, pipe_run(p, dmem, init(rf), n).fpc),
    decreases n,
// END SPEC
{
    if n > 0 {
        let m = (n - 1) as nat;
        refines(p, dmem, rf, m);
        if stalled(p, pipe_run(p, dmem, init(rf), m)) || pipe_run(p, dmem, init(rf), m).fpc >= p.len() {
            stutter(p, dmem, rf, m);
        } else {
            commute(p, dmem, rf, m);
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Write inv first (R1): the in-flight pcs chained to fpc, and the value in each data latch.
    Then the milestones in order: run_inv is R2, run_shift is R3, flush_retire is R4; stutter
    and commute are W2 and W1, and refines is W3.
H2. inv: rf.len() == 32; fpc <= p.len(); for each latch, its pc + 1 is the pc after it (a `let`
    per latch, an empty latch skipped); memwb's val is result(dmem, p[pc], rf); exmem's val is
    alu(p[pc], ..) with both operands read with reg from wb_rf(p, ps). run_shift's base:
    assert(isa_run(p, dmem, s, 0) == s). flush_retire: run_shift at flush's start state for
    in_flight(ps) - 1 steps. stutter and commute: run_inv(p, dmem, rf, n), then flush_retire
    when the reached state's memwb is Some.
H3. let after_ex = match ps.idex { Some(k) => k, None => ps.fpc };
    let after_wb = match ps.exmem { Some(l) => l.pc, None => after_ex };
    &&& ps.rf.len() == 32
    &&& ps.fpc <= p.len()
    &&& ps.idex matches Some(k) ==> k + 1 == ps.fpc
    &&& ps.exmem matches Some(l) ==> l.pc + 1 == after_ex
    &&& ps.memwb matches Some(l) ==> l.pc + 1 == after_wb
    &&& ps.memwb matches Some(l) ==> l.val == result(dmem, p[l.pc as int], ps.rf)
    &&& ps.exmem matches Some(l) ==> l.val == alu(p[l.pc as int],
            reg(wb_rf(p, ps), p[l.pc as int].rs1), reg(wb_rf(p, ps), p[l.pc as int].rs2))
    flush_retire: run_shift(p, dmem, IsaState { regs: ps.rf, pc: oldest(ps) }, (in_flight(ps) - 1) as nat);
    refines, for n > 0 with m = (n - 1) as nat: refines(p, dmem, rf, m); then stutter(p, dmem, rf, m)
    if stalled(p, ps) || ps.fpc >= p.len() for ps = pipe_run(p, dmem, init(rf), m), else commute(..).
*/
