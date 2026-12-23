// H104 | Seccomp classic-BPF filter verifier | 45-75 min | Vec of enums, exec match mirroring a spec match, checker loop with early return false, overflow-safe jump arithmetic in u64, interpreter spec with fuel, forall instantiation by its trigger term, induction on len - pc
// GOAL
//   A seccomp filter is a classic-BPF (cBPF) program that Linux runs on every system call of a
//   sandboxed process. Insn is the subset modeled here. The machine state is pc (the index of
//   the next instruction), the accumulator A (a u32) and the scratch memory M (16 u32 words);
//   the input is seccomp_data, 64 bytes read as 16 u32 words (syscall number, arch, instruction
//   pointer, six arguments; the instruction pointer and the arguments are 64-bit and take two
//   words each, so 1 + 1 + 2 + 6·2 = 16). LdAbs(k): A = the data word at byte offset k.
//   LdMem(k): A = M[k]. St(k): M[k] = A. AndK(k): A = A & k. Jeq { k, jt, jf }: skip jt
//   instructions if A == k, else jf. Ja(k): skip k. Ret(k): stop with verdict k. Every jump is
//   forward: "skip j" goes to pc + 1 + j (the kernel writes pc += j, after its own pc++).
//   step runs one instruction: Halt(k), Fault (pc outside prog, an unaligned load or one at or
//   past the end of the data, an M index past mem), or Next(pc', A', M'). run repeats step at
//   most fuel times: Some(k) on a Ret, None on a Fault or when the fuel runs out. The kernel
//   accepts a filter only if it passes a static check, here wf(prog) (bpf_check_classic plus
//   seccomp_check_filter, BPF_MAXINSNS = 4096): 1 to 4096 instructions, the last one a Ret,
//   every LdAbs offset a multiple of 4 below 64, every M index below 16, every jump target
//   inside prog. (The kernel's read-before-write check on M is left out: halts holds for any
//   M of 16 words.) Write check_filter, the exact check (r == wf(prog@)), and prove halts: a
//   filter that passes runs to a Ret on every input, without a fault, within prog.len() steps.
//
// GUIDE
//   Entries R1–R6, W1 and W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below have a SKELETON each: the order in which those entries are used (they
//   also plan the three milestones).
//   To try a checkpoint, copy this file, edit the copy and run `tools/check-file <copy>`.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
#[derive(Clone, Copy)]
pub enum Insn {
    LdAbs(u32),  // BPF_LD | BPF_W | BPF_ABS: A = data word at byte offset k
    LdMem(u32),  // BPF_LD | BPF_MEM:         A = M[k]
    St(u32),  // BPF_ST:                  M[k] = A
    AndK(u32),  // BPF_ALU | BPF_AND | BPF_K: A = A & k
    Jeq { k: u32, jt: u8, jf: u8 },  // BPF_JMP | BPF_JEQ | BPF_K: pc = pc + 1 + (A == k ? jt : jf)
    Ja(u32),  // BPF_JMP | BPF_JA:        pc = pc + 1 + k
    Ret(u32),  // BPF_RET | BPF_K:         return k
}

pub enum Step {
    Halt(u32),
    Fault,
    Next(int, u32, Seq<u32>),  // the new pc, A and M
}

spec fn step(prog: Seq<Insn>, data: Seq<u32>, pc: int, a: u32, mem: Seq<u32>) -> Step {
    if pc < 0 || pc >= prog.len() {
        Step::Fault
    } else {
        match prog[pc] {
            Insn::LdAbs(k) => if k % 4 == 0 && k / 4 < data.len() {
                Step::Next(pc + 1, data[(k / 4) as int], mem)
            } else {
                Step::Fault
            },
            Insn::LdMem(k) => if k < mem.len() {
                Step::Next(pc + 1, mem[k as int], mem)
            } else {
                Step::Fault
            },
            Insn::St(k) => if k < mem.len() {
                Step::Next(pc + 1, a, mem.update(k as int, a))
            } else {
                Step::Fault
            },
            Insn::AndK(k) => Step::Next(pc + 1, a & k, mem),
            Insn::Jeq { k, jt, jf } => Step::Next(pc + 1 + if a == k { jt as int } else { jf as int }, a, mem),
            Insn::Ja(k) => Step::Next(pc + 1 + k, a, mem),
            Insn::Ret(k) => Step::Halt(k),
        }
    }
}

spec fn run(prog: Seq<Insn>, data: Seq<u32>, pc: int, a: u32, mem: Seq<u32>, fuel: nat) -> Option<u32>
    decreases fuel,
{
    if fuel == 0 {
        None
    } else {
        match step(prog, data, pc, a, mem) {
            Step::Halt(k) => Some(k),
            Step::Fault => None,
            Step::Next(pc2, a2, mem2) => run(prog, data, pc2, a2, mem2, (fuel - 1) as nat),
        }
    }
}

// The per-instruction part of the static check, for instruction i at index pc of a program
// with n instructions.
spec fn insn_ok(n: int, pc: int, i: Insn) -> bool {
    match i {
        Insn::LdAbs(k) => k % 4 == 0 && k < 64,
        Insn::LdMem(k) => k < 16,
        Insn::St(k) => k < 16,
        Insn::AndK(_) => true,
        Insn::Jeq { k: _, jt, jf } => pc + 1 + jt < n && pc + 1 + jf < n,
        Insn::Ja(k) => pc + 1 + k < n,
        Insn::Ret(_) => true,
    }
}

spec fn wf(prog: Seq<Insn>) -> bool {
    &&& 1 <= prog.len() <= 4096
    &&& prog.last() is Ret
    &&& forall|pc: int| 0 <= pc < prog.len() ==> #[trigger] insn_ok(prog.len() as int, pc, prog[pc])
}
// END SPEC

/* SKELETON · check_filter
  Do the milestone check_insn below check_filter first.
  A. check_insn: an exec match on i with one arm per Insn variant, each computing that arm of
     insn_ok (R1). The jump arms add pc + 1 + offset in u64, not usize (R2): Verus also checks
     a 32-bit usize, where pc + 1 + k can overflow, and the requires pc < n <= 4096 keeps the
     u64 sum far from 2^64.                                                               R1, R2
  B. check_filter itself.
  1. n = prog.len(); return false at once when n is 0 or above 4096.
  2. for pc in 0..n, with three invariants:
       n == prog.len()             the `let` above the loop is forgotten inside it          R4
       1 <= n <= 4096              the length test, for check_insn's requires              R4
       every instruction below pc passes insn_ok:  forall|j: int| 0 <= j < pc ==> …          R3
  3. Body: return false when check_insn(n, pc, prog[pc]) is false. That call's ensures names
     the term insn_ok(n, pc, prog@[pc]), the witness that wf's forall fails.                 R3
  4. After the loop every instruction passed: the answer is whether prog[n - 1] is a Ret,
     one more exec match.                                                                   R1
  Checkpoints. Without the forall invariant: "postcondition not satisfied" on r == wf(prog@),
  pointing at the final match, with ✘ on both `last() is Ret` and insn_ok(…). The tree marks
  every conjunct of wf left unproved on that exit; the cause is the missing forall, not the Ret
  test. Without n == prog.len(): "precondition not satisfied" on
  prog[pc] (and the postcondition at the early return). Without 1 <= n <= 4096: "precondition
  not satisfied" on the check_insn call. With pc + 1 + (k as usize) in check_insn: "possible
  arithmetic underflow/overflow", ✘ … < 4294967296 (the 32-bit usize).
*/
// BEGIN SPEC
fn check_filter(prog: &Vec<Insn>) -> (r: bool)
    ensures
        r == wf(prog@),
// END SPEC
{
    let n = prog.len();
    if n == 0 || n > 4096 {
        return false;
    }
    for pc in 0..n
        invariant
            n == prog.len(),
            1 <= n <= 4096,
            forall|j: int| 0 <= j < pc ==> #[trigger] insn_ok(n as int, j, prog@[j]),
    {
        if !check_insn(n, pc, prog[pc]) {
            return false;
        }
    }
    match prog[n - 1] {
        Insn::Ret(_) => true,
        _ => false,
    }
}

// MILESTONE (optional: change or delete)
// The per-instruction check, without usize overflow.
fn check_insn(n: usize, pc: usize, i: Insn) -> (b: bool)
    requires
        pc < n <= 4096,
    ensures
        b == insn_ok(n as int, pc as int, i),
{
    match i {
        Insn::LdAbs(k) => k % 4 == 0 && k < 64,
        Insn::LdMem(k) => k < 16,
        Insn::St(k) => k < 16,
        Insn::AndK(_) => true,
        Insn::Jeq { k: _, jt, jf } => (pc as u64) + 1 + (jt as u64) < (n as u64) && (pc as u64) + 1
            + (jf as u64) < (n as u64),
        Insn::Ja(k) => (pc as u64) + 1 + (k as u64) < (n as u64),
        Insn::Ret(_) => true,
    }
}

/* SKELETON · halts
  The two milestones below halts do the work; halts itself is one call.
  A. lemma_step_ok: one step of a well-formed filter, from any pc inside it, never faults, and
     a Next moves forward, stays inside prog and keeps 16 words of M. wf's forall says nothing
     here until its trigger term insn_ok(prog.len(), pc, prog[pc]) appears: assert that term
     (R5). Every case of step then follows by itself: a last instruction is a Ret, so pc + 1
     stays inside, and k < 64 gives k / 4 < 16.                                              R5
  B. lemma_halts_from: from any pc inside prog, with any A and any 16-word M, fuel >= the
     instructions left (prog.len() - pc) is enough. That requires is the induction
     hypothesis's strength; the measure can be prog.len() - pc (as given) or fuel, both work.
     Call lemma_step_ok, then match on step(prog, data, pc, a, mem) and in the
     Next(pc2, a2, mem2) arm call lemma_halts_from at pc2 with (fuel - 1) as nat. pc2 > pc
     gives fuel - 1 >= prog.len() - pc2 (and shrinks prog.len() - pc).                      R6, W2
  C. halts: lemma_halts_from at pc 0, A = 0, with fuel prog.len().
  Checkpoints. Without lemma_step_ok's assert: "postcondition not satisfied" on its ensures.
  Without the lemma_step_ok call: "postcondition not satisfied" on lemma_halts_from's ensures
  and "could not prove termination" on the recursive call (with decreases fuel instead:
  "precondition not satisfied", 0 <= pc < prog.len()). Without fuel >= prog.len() - pc in
  the requires: "postcondition not satisfied". Without the recursive call:
  "postcondition not satisfied". Without the call in halts: "postcondition not satisfied".
*/
// BEGIN SPEC
proof fn halts(prog: Seq<Insn>, data: Seq<u32>, mem: Seq<u32>)
    requires
        wf(prog),
        data.len() == 16,
        mem.len() == 16,
    ensures
        run(prog, data, 0, 0, mem, prog.len()) is Some,
// END SPEC
{
    lemma_halts_from(prog, data, 0, 0, mem, prog.len());
}

// MILESTONE (optional: change or delete)
// One step from inside a well-formed filter: no fault, and a Next goes forward, inside prog.
proof fn lemma_step_ok(prog: Seq<Insn>, data: Seq<u32>, pc: int, a: u32, mem: Seq<u32>)
    requires
        wf(prog),
        data.len() == 16,
        mem.len() == 16,
        0 <= pc < prog.len(),
    ensures
        match step(prog, data, pc, a, mem) {
            Step::Halt(_) => true,
            Step::Fault => false,
            Step::Next(pc2, _, mem2) => pc < pc2 < prog.len() && mem2.len() == 16,
        },
{
    assert(insn_ok(prog.len() as int, pc, prog[pc]));
}

// MILESTONE (optional: change or delete)
// The general statement: from any pc, A and M, fuel for the instructions left is enough.
proof fn lemma_halts_from(prog: Seq<Insn>, data: Seq<u32>, pc: int, a: u32, mem: Seq<u32>, fuel: nat)
    requires
        wf(prog),
        data.len() == 16,
        mem.len() == 16,
        0 <= pc < prog.len(),
        fuel >= prog.len() - pc,
    ensures
        run(prog, data, pc, a, mem, fuel) is Some,
    decreases prog.len() - pc,
{
    lemma_step_ok(prog, data, pc, a, mem);
    match step(prog, data, pc, a, mem) {
        Step::Next(pc2, a2, mem2) => {
            lemma_halts_from(prog, data, pc2, a2, mem2, (fuel - 1) as nat);
        },
        _ => {},
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two halves. check_filter is a checker loop like W1 (R3, R4) whose per-element test is
    check_insn, an exec match that mirrors insn_ok arm by arm (R1) with the jump sums in u64 (R2).
    halts is an induction like W2's: each step moves pc forward, so the fuel only has to cover
    the instructions left, and the hypothesis must say so (fuel >= prog.len() - pc).
H2. check_insn: in the jump arms, (pc as u64) + 1 + (k as u64) < (n as u64). check_filter: an
    early return false for the length, a for loop over pc whose invariants restate n and its bounds
    and say every instruction below pc passed, a return false on the first failure, and a match on
    prog[n - 1]. lemma_step_ok: one assert of wf's trigger term at pc (R5). lemma_halts_from:
    decreases prog.len() - pc; call lemma_step_ok; match on step(…); recursive call in Next (R6).
H3. invariant n == prog.len(), 1 <= n <= 4096,
              forall|j: int| 0 <= j < pc ==> #[trigger] insn_ok(n as int, j, prog@[j]),
    body: if !check_insn(n, pc, prog[pc]) { return false; }
    lemma_step_ok: assert(insn_ok(prog.len() as int, pc, prog[pc]));
    lemma_halts_from: lemma_step_ok(prog, data, pc, a, mem);
        match step(prog, data, pc, a, mem) {
            Step::Next(pc2, a2, mem2) => { lemma_halts_from(prog, data, pc2, a2, mem2, (fuel - 1) as nat); },
            _ => {},
        }
    halts: lemma_halts_from(prog, data, 0, 0, mem, prog.len());
*/
