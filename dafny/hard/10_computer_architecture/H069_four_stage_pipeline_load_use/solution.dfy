// H069 | Four-stage pipeline with load-use stall | 30-60 min | Burch-Dill flushing, stuttering refinement, load-use interlock, bypass network, data memory, case-split lemmas, existential witness, induction over cycles, computer architecture
// GOAL
//   A four-stage pipeline (fetch IF, execute EX, memory MEM, write-back WB) with a data memory
//   and a load-use interlock refines the ISA it implements. The ISA is a named subset of RISC-V:
//   from RV32I, register-register ADD and SUB (Arith), ADDI rd, rs1, imm (rd gets x[rs1] + imm),
//   LUI rd, imm (rd gets imm * 4096, the immediate in the upper bits), LW rd, off(rs1) (load
//   word: rd gets the memory word at address x[rs1] + off) and SW rs2, off(rs1) (store word: the
//   word at x[rs1] + off becomes x[rs2]); from the M extension, MUL (Arith). No branches, no
//   traps. 32 registers hold mathematical integers (no wrap-around), x0 hardwired through E105's
//   Rd and Wr. Memory is word-addressed: m maps int addresses to int words, one whole word per
//   address (real RISC-V addresses bytes; here two words never overlap), and an address never
//   written reads 0 (Load). A program prog is a seq<Instr>, and an ISA state ISA(pc, x, m) has
//   pc, an index into prog. IStep runs prog[pc] (Exec) and moves pc on; at pc >= |prog| it halts
//   (changes nothing). IRun(prog, s, n) is n steps, the LAST one outermost.
//   A pipeline state Pipe(fpc, x, m, d, e, w) has the fetch pc fpc, the registers x, the memory m
//   and three latches (Option values; None is an empty latch, a bubble): d (IF/EX) holds the pc
//   of the instruction fetched last cycle; e (EX/MEM) holds what EX did last cycle: EAlu(rd, val)
//   a result, ELw(rd, addr) a load whose address is known but whose word is not read yet, or
//   ESw(addr, val) a store; w (MEM/WB) holds WB(rd, val), a result not yet in x. One cycle,
//   PStep, works on the OLD state: WB writes w into x (Commit); MEM turns e into the next w
//   (MemOut: a load reads memory here) and performs a store (MemNext); EX runs the instruction at
//   d (ExStage), reading each source register r through Fwd(p, r); IF fetches fpc into d while
//   fpc < |prog|. Stall(prog, p) is the load-use interlock: the instruction at d reads (Reads) the
//   register, not x0, that a load in e is about to write. That word is known only after MEM, so
//   on a stall cycle EX gets a bubble while d and fpc stay: the instruction waits one cycle.
//   PRun(prog, p, n) is n cycles, the LAST outermost. Inv (frozen): 32 registers, fpc <= |prog|,
//   and d holds the pc just before fpc.
//   Write Fwd, the bypass network, and Flush(prog, p): the ISA state reached by completing every
//   instruction in flight (Burch-Dill flushing). FlushEmpty is a test (empty body). Prove
//   Commute: one cycle, then Flush, is Flush, then k <= 1 ISA steps (k = 0 is a stutter: the ISA
//   sees no step; that is a stall cycle). Then prove RunRefines: n cycles do what some k <= n ISA
//   steps do. {:induction false} turns off Dafny's automatic induction, so you write the
//   induction step. The three milestones after Flush (a function Drain and the lemmas FwdOk and
//   NormalStep) split the work.
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two functions and the two lemmas below each have a SKELETON: the order in which those entries are used.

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

datatype Instr =
  | Arith(op: Op, rd: Reg, rs1: Reg, rs2: Reg)
  | Addi(rd: Reg, rs1: Reg, imm: int)
  | Lui(rd: Reg, imm: int)
  | Lw(rd: Reg, rs1: Reg, off: int)
  | Sw(rs2: Reg, rs1: Reg, off: int)

function Load(m: map<int, int>, a: int): int {
  if a in m then m[a] else 0
}

datatype ISA = ISA(pc: nat, x: seq<int>, m: map<int, int>)

function Exec(i: Instr, s: ISA): ISA
  requires |s.x| == 32
{
  match i
  case Arith(op, rd, rs1, rs2) => s.(x := Wr(s.x, rd, Alu(op, Rd(s.x, rs1), Rd(s.x, rs2))))
  case Addi(rd, rs1, imm) => s.(x := Wr(s.x, rd, Rd(s.x, rs1) + imm))
  case Lui(rd, imm) => s.(x := Wr(s.x, rd, imm * 4096))
  case Lw(rd, rs1, off) => s.(x := Wr(s.x, rd, Load(s.m, Rd(s.x, rs1) + off)))
  case Sw(rs2, rs1, off) => s.(m := s.m[Rd(s.x, rs1) + off := Rd(s.x, rs2)])
}

function IStep(prog: seq<Instr>, s: ISA): ISA
  requires |s.x| == 32
{
  if s.pc < |prog| then Exec(prog[s.pc], s).(pc := s.pc + 1) else s
}

function IRun(prog: seq<Instr>, s: ISA, n: nat): ISA
  requires |s.x| == 32
  ensures |IRun(prog, s, n).x| == 32
{
  if n == 0 then s else IStep(prog, IRun(prog, s, n - 1))
}

datatype Option<T> = None | Some(v: T)

datatype EM = EAlu(rd: Reg, val: int) | ELw(rd: Reg, addr: int) | ESw(addr: int, val: int)

datatype WB = WB(rd: Reg, val: int)

datatype Pipe = Pipe(fpc: nat, x: seq<int>, m: map<int, int>, d: Option<nat>, e: Option<EM>, w: Option<WB>)

ghost predicate Inv(prog: seq<Instr>, p: Pipe) {
  |p.x| == 32 && p.fpc <= |prog| && (p.d.Some? ==> p.d.v + 1 == p.fpc)
}

predicate Reads(i: Instr, r: Reg) {
  match i
  case Arith(_, _, rs1, rs2) => r == rs1 || r == rs2
  case Addi(_, rs1, _) => r == rs1
  case Lui(_, _) => false
  case Lw(_, rs1, _) => r == rs1
  case Sw(rs2, rs1, _) => r == rs1 || r == rs2
}

predicate Stall(prog: seq<Instr>, p: Pipe)
  requires Inv(prog, p)
{
  p.d.Some? && p.e.Some? && p.e.v.ELw? && p.e.v.rd != 0 && Reads(prog[p.d.v], p.e.v.rd)
}

function Commit(x: seq<int>, w: Option<WB>): seq<int>
  requires |x| == 32
{
  match w
  case None => x
  case Some(b) => Wr(x, b.rd, b.val)
}

function MemOut(e: Option<EM>, m: map<int, int>): Option<WB> {
  match e
  case None => None
  case Some(EAlu(rd, v)) => Some(WB(rd, v))
  case Some(ELw(rd, a)) => Some(WB(rd, Load(m, a)))
  case Some(ESw(_, _)) => None
}

function MemNext(e: Option<EM>, m: map<int, int>): map<int, int> {
  match e
  case Some(ESw(a, v)) => m[a := v]
  case _ => m
}

function ExStage(i: Instr, p: Pipe): EM
  requires |p.x| == 32
{
  match i
  case Arith(op, rd, rs1, rs2) => EAlu(rd, Alu(op, Fwd(p, rs1), Fwd(p, rs2)))
  case Addi(rd, rs1, imm) => EAlu(rd, Fwd(p, rs1) + imm)
  case Lui(rd, imm) => EAlu(rd, imm * 4096)
  case Lw(rd, rs1, off) => ELw(rd, Fwd(p, rs1) + off)
  case Sw(rs2, rs1, off) => ESw(Fwd(p, rs1) + off, Fwd(p, rs2))
}

function PStep(prog: seq<Instr>, p: Pipe): Pipe
  requires Inv(prog, p)
{
  var x2 := Commit(p.x, p.w);
  var w2 := MemOut(p.e, p.m);
  var m2 := MemNext(p.e, p.m);
  if Stall(prog, p) then
    Pipe(p.fpc, x2, m2, p.d, None, w2)
  else
    var fetch := p.fpc < |prog|;
    Pipe(if fetch then p.fpc + 1 else p.fpc, x2, m2,
         if fetch then Some(p.fpc) else None,
         match p.d
         case None => None
         case Some(k) => Some(ExStage(prog[k], p)),
         w2)
}

function PRun(prog: seq<Instr>, p: Pipe, n: nat): Pipe
  requires Inv(prog, p)
  ensures Inv(prog, PRun(prog, p, n))
{
  if n == 0 then p else PStep(prog, PRun(prog, p, n - 1))
}
// END SPEC

/* SKELETON · Fwd
  1. Fwd(p, r) is the value EX uses for a source register r of the instruction at d. PStep calls
     it on the OLD state, while two older instructions may still be in flight: one in e
     (through EX, not through MEM) and one in w (not yet in x). The ISA would read r after both
     have landed. The milestone FwdOk states exactly that, against Drain (write Drain first).  R1
  2. Test each latch for "writes r": .Some? before .v, and the constructor test (EAlu?, ELw?,
     ESw?) before a field that only some constructors have. When both latches write r, which
     write is newer?                                                                       R1, R2
  3. A load in e that writes r: its word is not known in EX. Read Stall: that case never reaches
     Fwd, and FwdOk's requires leaves it out, so Fwd may return anything there.
  4. Register 0: what do Rd and Wr do with it? None of your latch tests mentions it.
  Checkpoints (everything else from the solution; each gives "a postcondition could not be
  proved on this return path" twice: at FwdOk, ensures Fwd(p, r) == Rd(Drain(p).x, r), and at
  NormalStep's first case, case Arith). The placeholder 0; reading the register file only
  (Rd(p.x, r)); testing w before e; ignoring w; no r == 0 case. Testing p.e.v.rd without
  p.e.v.EAlu? first: also "destructor 'rd' can only be applied to datatype values constructed
  by 'EAlu' or 'ELw'" and "destructor 'val' can only be applied to datatype values constructed
  by 'EAlu' or 'ESw'", at that line. FwdOk is a test: its body stays empty, and nothing has to
  call it. Try checkpoints on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
function Fwd(p: Pipe, r: Reg): int
  requires |p.x| == 32
// END SPEC
{
  if r == 0 then 0
  else if p.e.Some? && p.e.v.EAlu? && p.e.v.rd == r then p.e.v.val
  else if p.w.Some? && p.w.v.rd == r then p.w.v.val
  else p.x[r]
}

/* SKELETON · Flush
  1. Flush answers: which ISA state does this pipeline state stand for? Finish the work in
     flight, oldest first, and read off the result. The oldest two are in w and e: the
     milestone Drain is the state after them, pc fpc.                                     R1, W1
  2. Drain: land w as WB does. Then e: a result is written like w, a load reads its word from
     memory now, a store changes memory. PStep already has functions for what WB and MEM do:
     use them.                                                                                 R2
  3. Then the instruction at d, if there is one: run prog[k] with the ISA's own Exec on Drain's
     state, registers AND memory (a load at d must see a store in e).                          R2
  4. The pc: the next instruction the ISA runs after those is the next one the pipeline
     fetches (Inv relates d's pc and fpc).
  Checkpoints (Fwd and the proofs from the solution; each error is "a postcondition could not be
  proved on this return path" at NormalStep, ensures Flush(prog, PStep(prog, p)) ==
  IStep(prog, Flush(prog, p)), reported at its first case, case Arith). Flush = Drain(p) (d
  ignored), d run against p.m instead of Drain's memory, d run with pc k instead of fpc, or a
  Drain that keeps p.m (the store in e lost): NormalStep only. The placeholder
  ISA(p.fpc, p.x, p.m): NormalStep, and "assertion might not hold" at Commute's witness 0. A
  Drain that lands e before w, or the placeholder Drain ISA(p.fpc, p.x, p.m): FwdOk, NormalStep
  and that assertion. FlushEmpty passes all of them: it pins only the empty pipeline.
*/

// BEGIN SPEC
function Flush(prog: seq<Instr>, p: Pipe): ISA
  requires Inv(prog, p)
  ensures |Flush(prog, p).x| == 32
// END SPEC
{
  match p.d
  case None => Drain(p)
  case Some(k) => Exec(prog[k], Drain(p))
}

// MILESTONE (optional: change or delete)
// The state once the two oldest instructions in flight have landed: w, then e. pc is fpc.
function Drain(p: Pipe): ISA
  requires |p.x| == 32
  ensures |Drain(p).x| == 32
{
  ISA(p.fpc, Commit(Commit(p.x, p.w), MemOut(p.e, p.m)), MemNext(p.e, p.m))
}

// MILESTONE (optional: change or delete)
// A test for Fwd and Drain: the bypass reads what Drain holds, for every register except the
// one a load in e will write. Its body stays empty.
lemma FwdOk(p: Pipe, r: Reg)
  requires |p.x| == 32
  requires !(p.e.Some? && p.e.v.ELw? && r != 0 && p.e.v.rd == r)
  ensures Fwd(p, r) == Rd(Drain(p).x, r)
{
}

// MILESTONE (optional: change or delete)
// Commute on a cycle that is not a stall: exactly one ISA step.
lemma NormalStep(prog: seq<Instr>, p: Pipe)
  requires Inv(prog, p) && !Stall(prog, p)
  ensures Flush(prog, PStep(prog, p)) == IStep(prog, Flush(prog, p))
{
  // WHY: one goal per instruction at d; in one piece this lemma is over the strict 5M limit.
  match p.d
  case None =>
  case Some(k) =>
    match prog[k]
    case Arith(_, _, _, _) =>
    case Addi(_, _, _) =>
    case Lui(_, _) =>
    case Lw(_, _, _) =>
    case Sw(_, _, _) =>
}

/* SKELETON · Commute
  1. Inv after the cycle: nothing to write, the verifier unfolds PStep and Inv.
  2. The ensures is an exists: the verifier needs its witness, and the witness depends on the
     cycle. Split with if Stall(prog, p) { … } else { … } and give each branch its own: 0 on a
     stall cycle (the bubble and the held d leave the flushed state as it was), 1 otherwise.
                                                                                           R3, R4
  3. The cycle that is not a stall is the large case: the milestone NormalStep (requires
     !Stall, as R3) states it as one IStep, the shape of W1. Call it in the else branch, before
     the witness. NormalStep itself: a match statement on the instruction at d (match p.d,
     then match prog[k], every case empty) gives one goal per instruction.                 R3, W1
  Checkpoints (Fwd, Flush, the milestones and RunRefines from the solution). Empty body: "a
  postcondition could not be proved on this return path", at the exists ensures. Without the
  witness 0: the same error, reported at if Stall(prog, p); without the witness 1, at } else {.
  Without the NormalStep call: "Verification out of resource (Commute)". NormalStep with an
  empty body sits at the learner limit (10M resource units), and spelling decides the side:
  about 9.9M with the solution's definitions; 10.5M, "Verification out of resource
  (NormalStep)", with r == p.e.v.rd for p.e.v.rd == r (and the same for w) in Fwd; 7.8M with
  .(pc := p.fpc) added to Flush's Some case; out of resource with a Drain written as a match on
  p.e. The match statement brings each of them to 2.8M-4.4M, under the strict 5M.
  The size of one piece depends on how Fwd and Flush are written: on equivalent definitions,
  Commute without NormalStep measured from under 4M to over 50M.
*/

// BEGIN SPEC
lemma FlushEmpty(prog: seq<Instr>, p: Pipe)
  requires Inv(prog, p) && p.d.None? && p.e.None? && p.w.None?
  ensures Flush(prog, p) == ISA(p.fpc, p.x, p.m)
{}

lemma Commute(prog: seq<Instr>, p: Pipe)
  requires Inv(prog, p)
  ensures Inv(prog, PStep(prog, p))
  ensures exists k: nat :: k <= 1 && Flush(prog, PStep(prog, p)) == IRun(prog, Flush(prog, p), k)
// END SPEC
{
  if Stall(prog, p) {
    assert Flush(prog, PStep(prog, p)) == IRun(prog, Flush(prog, p), 0);
  } else {
    NormalStep(prog, p);
    assert Flush(prog, PStep(prog, p)) == IRun(prog, Flush(prog, p), 1);
  }
}

/* SKELETON · RunRefines
  1. Induction on n, written by hand ({:induction false}). For n == 0 the ensures is an exists:
     give its witness, 0, with an assert.                                                      R4
  2. For n > 0: the runs put the LAST cycle outermost, so the hypothesis is RunRefines for n - 1
     cycles of the same p (as in M121). Its ensures is an exists: name its k.                  R5
  3. The last cycle is one Commute, at the state after n - 1 cycles (PRun's ensures gives Inv
     there). Its ensures is an exists too: name its step count, j (PRun(prog, p, n) is
     PStep(prog, PRun(prog, p, n - 1))).                                                   R5, W2
  4. The new witness is k + j. When j is 0, k is already in the proof; when j is 1, assert the
     witness k + 1. W2 gets its two cases from W1 instead, and runs the other way round.   R4, W2
  Checkpoints (everything else from the solution). Empty body: "a postcondition could not be
  proved on this return path", at ensures exists k: nat :: k <= n && …. Without the witness 0:
  the same error, reported at if n == 0. Without the witness k + 1: the same error, reported
  at } else {. Without the Commute call: "Verification out of resource (RunRefines)". Without
  the recursive call: "cannot establish the existence of LHS values that satisfy the
  such-that predicate", at the first :| line. M121's W2 call shape RunRefines(prog,
  PStep(prog, p), n - 1): that error too, plus "cannot prove termination; try supplying a
  decreases clause". An if on Stall in place of j, as in W2, also verifies (measured), though
  Commute's ensures alone does not say which cycles step.
*/

// BEGIN SPEC
lemma {:induction false} RunRefines(prog: seq<Instr>, p: Pipe, n: nat)
  requires Inv(prog, p)
  ensures exists k: nat :: k <= n && Flush(prog, PRun(prog, p, n)) == IRun(prog, Flush(prog, p), k)
// END SPEC
{
  if n == 0 {
    assert Flush(prog, PRun(prog, p, 0)) == IRun(prog, Flush(prog, p), 0);
  } else {
    RunRefines(prog, p, n - 1);
    var k: nat :| k <= n - 1 && Flush(prog, PRun(prog, p, n - 1)) == IRun(prog, Flush(prog, p), k);
    Commute(prog, PRun(prog, p, n - 1));
    var j: nat :| j <= 1 && Flush(prog, PRun(prog, p, n)) == IRun(prog, Flush(prog, PRun(prog, p, n - 1)), j);
    if j == 1 {
      assert Flush(prog, PRun(prog, p, n)) == IRun(prog, Flush(prog, p), k + 1);
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Fwd: which value will r hold once w, then e, have landed, and which of the two latches is
    newer (R1)? Flush: M121's Flush with one more latch, and the memory travels with the
    registers (R2). Commute: an if on Stall, a witness per branch (R4), and a case lemma for the
    large branch (R3). RunRefines: M121's induction, with two exists to name (R5) and one to
    give (R4).
H2. Fwd(p, r) == Rd(Drain(p).x, r) whenever e is not a load writing r (FwdOk). Drain lands w
    with Commit, then e with MemOut and MemNext, exactly as one cycle of WB and MEM would.
    Flush runs d's instruction with Exec on Drain(p). Commute: witness 0 on a stall cycle;
    otherwise NormalStep, then witness 1. NormalStep: match on the instruction at d, empty
    cases. RunRefines: for n > 0, recurse on n - 1, name k with :|, call Commute at PRun(prog,
    p, n - 1), name its j with :|; the witness is k + j.
H3. Fwd:    if r == 0 then 0
            else if p.e.Some? && p.e.v.EAlu? && p.e.v.rd == r then p.e.v.val
            else if p.w.Some? && p.w.v.rd == r then p.w.v.val
            else p.x[r]
    Drain:  ISA(p.fpc, Commit(Commit(p.x, p.w), MemOut(p.e, p.m)), MemNext(p.e, p.m))
    Flush:  match p.d case None => Drain(p) case Some(k) => Exec(prog[k], Drain(p))
    NormalStep:  match p.d case None => case Some(k) => match prog[k] case Arith(_, _, _, _) =>
                 case Addi(_, _, _) => case Lui(_, _) => case Lw(_, _, _) => case Sw(_, _, _) =>
    Commute:     if Stall(prog, p) { assert Flush(prog, PStep(prog, p)) == IRun(prog, Flush(prog, p), 0); }
                 else { NormalStep(prog, p);
                        assert Flush(prog, PStep(prog, p)) == IRun(prog, Flush(prog, p), 1); }
    RunRefines (n > 0):  RunRefines(prog, p, n - 1);
                 var k: nat :| k <= n - 1 && Flush(prog, PRun(prog, p, n - 1)) == IRun(prog, Flush(prog, p), k);
                 Commute(prog, PRun(prog, p, n - 1));
                 var j: nat :| j <= 1 && Flush(prog, PRun(prog, p, n)) == IRun(prog, Flush(prog, PRun(prog, p, n - 1)), j);
                 if j == 1 { assert Flush(prog, PRun(prog, p, n)) == IRun(prog, Flush(prog, p), k + 1); }
*/
