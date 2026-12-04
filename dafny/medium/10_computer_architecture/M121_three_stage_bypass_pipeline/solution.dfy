// M121 | Three-stage pipeline with a bypass | 15-20 min | Burch-Dill flushing, commuting diagram, bypass network, Option latches, induction over cycles, computer architecture [R37]
// GOAL
//   A three-stage pipeline (fetch IF, execute EX, write-back WB) refines the ISA it implements:
//   n clock cycles of the pipeline do what n ISA steps do. The ISA is a named subset of RISC-V:
//   register-register ADD, SUB and MUL only (no loads, stores, branches or traps), 32 registers
//   holding mathematical integers (no wrap-around), x0 hardwired through E105's Rd and Wr. A
//   program prog is a seq<Instr>, and an ISA state ISA(pc, x) has pc, an index into prog, and the
//   register file x. IStep runs prog[pc] (Exec) and moves pc on; at pc >= |prog| it halts (changes
//   nothing). IRun(prog, s, n) is n steps: n - 1 steps, then one more (the recursion peels off
//   the LAST step).
//   A pipeline state Pipe(fpc, x, d, w) has the fetch pc fpc, the register file x and two latches
//   (Option values; None is an empty latch, a bubble): d (IF/EX) holds the pc of the instruction
//   fetched last cycle, w (EX/WB) holds WB(rd, val), the result EX computed last cycle, not yet in
//   x. One cycle, PStep, works on the OLD state: WB writes w into x (Commit); EX runs the
//   instruction at d, reading each source register r through Fwd(p, r), and puts its result in
//   w; IF fetches fpc into d while fpc < |prog|. PRun(prog, p, n) is n cycles, built the same way.
//   Inv (frozen) holds in every state reachable from an empty pipeline (d and w both None, as in
//   FlushEmpty): 32 registers, fpc <= |prog|, and the instruction in d is the one just before fpc.
//   Write Fwd, the bypass network, and Flush(prog, p): the ISA state reached by completing every
//   instruction in flight (Burch-Dill flushing). FlushEmpty and Commute have empty bodies: they
//   are tests that pass once Fwd and Flush are right. Then prove RunRefines by induction on n.
//   {:induction false} turns off Dafny's automatic induction, so you write the induction step.
//
// GUIDE
//   Entries R1–R4 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two functions and the lemma below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
function Rd(rf: seq<int>, r: nat): int
  requires |rf| == 32 && r < 32
{
  if r == 0 then 0 else rf[r]
}

function Wr(rf: seq<int>, rd: nat, v: int): seq<int>
  requires |rf| == 32 && rd < 32
{
  if rd == 0 then rf else rf[rd := v]
}

type Reg = r: nat | r < 32

datatype Op = Add | Sub | Mul

function Alu(op: Op, a: int, b: int): int {
  match op
  case Add => a + b
  case Sub => a - b
  case Mul => a * b
}

datatype Instr = Instr(op: Op, rd: Reg, rs1: Reg, rs2: Reg)

function Exec(i: Instr, x: seq<int>): seq<int>
  requires |x| == 32
{
  Wr(x, i.rd, Alu(i.op, Rd(x, i.rs1), Rd(x, i.rs2)))
}

datatype ISA = ISA(pc: nat, x: seq<int>)

function IStep(prog: seq<Instr>, s: ISA): ISA
  requires |s.x| == 32
{
  if s.pc < |prog| then ISA(s.pc + 1, Exec(prog[s.pc], s.x)) else s
}

function IRun(prog: seq<Instr>, s: ISA, n: nat): ISA
  requires |s.x| == 32
  ensures |IRun(prog, s, n).x| == 32
{
  if n == 0 then s else IStep(prog, IRun(prog, s, n - 1))
}

datatype Option<T> = None | Some(v: T)

datatype WB = WB(rd: Reg, val: int)

datatype Pipe = Pipe(fpc: nat, x: seq<int>, d: Option<nat>, w: Option<WB>)

ghost predicate Inv(prog: seq<Instr>, p: Pipe) {
  |p.x| == 32 && p.fpc <= |prog| && (p.d.Some? ==> p.d.v + 1 == p.fpc)
}

function Commit(x: seq<int>, w: Option<WB>): seq<int>
  requires |x| == 32
{
  match w
  case None => x
  case Some(b) => Wr(x, b.rd, b.val)
}

function PStep(prog: seq<Instr>, p: Pipe): Pipe
  requires Inv(prog, p)
{
  var fetch := p.fpc < |prog|;
  Pipe(if fetch then p.fpc + 1 else p.fpc,
       Commit(p.x, p.w),
       if fetch then Some(p.fpc) else None,
       match p.d
       case None => None
       case Some(k) => Some(WB(prog[k].rd, Alu(prog[k].op, Fwd(p, prog[k].rs1), Fwd(p, prog[k].rs2)))))
}

function PRun(prog: seq<Instr>, p: Pipe, n: nat): Pipe
  requires Inv(prog, p)
  ensures Inv(prog, PRun(prog, p, n))
{
  if n == 0 then p else PStep(prog, PRun(prog, p, n - 1))
}
// END SPEC

/* SKELETON · Fwd
  1. Fwd(p, r) is the value EX reads for a source register r. PStep calls it on the OLD state,
     in the same cycle in which WB writes w into x, so p.x may not hold the newest value of r
     yet. W1's Src is the bypass of a machine with one register.                             W1
  2. The value the ISA would read is the newest one: what r holds once the write in w has
     landed. w is a latch: test it with .Some? before you read .v (or match on it).        R1, W1
  3. W1's register is the only one, so its bypass tests nothing but the latch. Here w writes
     one register of 32, and every ISA read goes through Rd: decide which reads of r see w,
     and look again at what Rd and Wr do with x0.                                            R2
  Checkpoints (Flush and RunRefines from the solution; every error is reported at Commute,
  related location ensures Flush(prog, PStep(prog, p)) == IStep(prog, Flush(prog, p))). The
  placeholder 0, a Fwd that reads the register file only (Rd(p.x, r)), and one that reads
  p.x[r] instead of going through Rd: "a postcondition could not be proved on this return
  path". The error does not say which case is wrong; R2 and cheatsheet.md (Traps) show how to
  test one case at a time. Reading p.w.v without testing p.w.Some? first: also "destructor 'v'
  can only be applied to datatype values constructed by 'Some'", at the read. Try checkpoints
  on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
function Fwd(p: Pipe, r: Reg): int
  requires |p.x| == 32
// END SPEC
{
  if r != 0 && p.w.Some? && p.w.v.rd == r then p.w.v.val else Rd(p.x, r)
}

/* SKELETON · Flush
  1. Flush answers: which ISA state does this pipeline state stand for? Finish the work in
     flight, oldest first, and read off the result (Burch-Dill flushing). W1's Abs does this
     for a machine with one latch.                                                           W1
  2. The oldest work is w: its result is computed, only the write-back is missing.        R1
  3. Then the instruction at d, if there is one: fetched, not yet executed. Run it on the
     registers from step 2 with the ISA's own Exec.                                          R1
  4. The pc: the next instruction the ISA runs after those is the next one the pipeline
     fetches. (Inv tells you how d's pc and fpc are related.)
  5. Nothing to prove here: FlushEmpty pins the empty pipeline, and Commute checks every
     cycle. Read their errors as failed tests.                                               R2
  Checkpoints (Fwd and RunRefines from the solution). The placeholder ISA(p.fpc, p.x), a
  Flush that ignores d, one that runs d's instruction before committing w, and one whose pc is
  d's pc instead of the pc after it: "a postcondition could not be proved on this return path"
  at Commute, ensures Flush(prog, PStep(prog, p)) == IStep(prog, Flush(prog, p)). A constant
  such as ISA(0, p.x): the same error at FlushEmpty too (ensures Flush(prog, p) == ISA(p.fpc,
  p.x)).
*/

// BEGIN SPEC
function Flush(prog: seq<Instr>, p: Pipe): ISA
  requires Inv(prog, p)
  ensures |Flush(prog, p).x| == 32
// END SPEC
{
  var x1 := Commit(p.x, p.w);
  match p.d
  case None => ISA(p.fpc, x1)
  case Some(k) => ISA(p.fpc, Exec(prog[k], x1))
}

/* SKELETON · RunRefines
  1. Induction on n, written by hand ({:induction false}). For n == 0 both runs are 0 steps,
     and the verifier sees that alone.                                                       R3
  2. For n > 0: PRun and IRun peel off the LAST step (n - 1 steps, then one more), so n cycles
     are PStep applied to PRun(prog, p, n - 1). The induction hypothesis is RunRefines for n - 1
     cycles of the same p: a recursive call. W2 is the dual: its runs peel off the FIRST step
     (one step, then n - 1 more), so its call moves to the next state and needs decreases n.
                                                                                         R3, W2
  3. The last cycle is one Commute, at the state after n - 1 cycles (PRun's ensures gives
     Inv there). The verifier also finds this step by unfolding PStep and Flush (as in W2's
     probe), so the Commute call is optional; it says what you use.                         W2
  Checkpoints (Fwd and Flush from the solution). Empty body: "a postcondition could not be
  proved on this return path", at ensures Flush(prog, PRun(prog, p, n)) == IRun(prog,
  Flush(prog, p), n). Only the Commute call: the same error. W2's call shape,
  RunRefines(prog, PStep(prog, p), n - 1): the same error, plus "cannot prove termination; try
  supplying a decreases clause" at the call.
*/

// BEGIN SPEC
lemma FlushEmpty(prog: seq<Instr>, p: Pipe)
  requires Inv(prog, p) && p.d.None? && p.w.None?
  ensures Flush(prog, p) == ISA(p.fpc, p.x)
{}

lemma Commute(prog: seq<Instr>, p: Pipe)
  requires Inv(prog, p)
  ensures Inv(prog, PStep(prog, p))
  ensures Flush(prog, PStep(prog, p)) == IStep(prog, Flush(prog, p))
{}

lemma {:induction false} RunRefines(prog: seq<Instr>, p: Pipe, n: nat)
  requires Inv(prog, p)
  ensures Flush(prog, PRun(prog, p, n)) == IRun(prog, Flush(prog, p), n)
// END SPEC
{
  if n > 0 {
    // WHY: the runs peel off the LAST cycle, so the hypothesis is about n - 1 cycles of the same p.
    RunRefines(prog, p, n - 1);
    Commute(prog, PRun(prog, p, n - 1));
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Fwd: which value does register r hold after this cycle's write-back (W1's Src)? Flush:
    W1's Abs with two latches, finished oldest first. RunRefines: R3's shape, one recursive
    call.
H2. Fwd(p, r) must equal Rd(Commit(p.x, p.w), r): w's value when w writes r (and r is not x0),
    else what Rd reads from p.x. Flush: Commit w, then Exec prog[k] for d == Some(k); the pc
    is fpc. RunRefines: for n > 0, call RunRefines for n - 1 (same p), then Commute at
    PRun(prog, p, n - 1).
H3. Fwd:    if r != 0 && p.w.Some? && p.w.v.rd == r then p.w.v.val else Rd(p.x, r)
    Flush:  var x1 := Commit(p.x, p.w);
            match p.d case None => ISA(p.fpc, x1) case Some(k) => ISA(p.fpc, Exec(prog[k], x1))
    RunRefines:  if n > 0 { RunRefines(prog, p, n - 1); Commute(prog, PRun(prog, p, n - 1)); }
*/
