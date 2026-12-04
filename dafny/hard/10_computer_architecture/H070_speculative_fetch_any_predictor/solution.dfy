// H070 | Speculative fetch with any branch predictor | 45-90 min | branch prediction, speculative fetch, squash on mispredict, Burch-Dill flushing, refinement with stuttering, exists witness, let such that, function-typed parameter, invariant design, milestones, computer architecture
// GOAL
//   A three-stage pipeline (IF fetch, ID decode, EX execute) that fetches speculatively, guided
//   by ANY branch predictor, refines the ISA it implements: every run from an empty pipeline,
//   seen through Flush, is an ISA run of at most as many steps. The ISA is a named subset of
//   RISC-V: Alu(op, rd, rs1, rs2) with op ADD, SUB or MUL; Beq(rs1, rs2, off), BEQ: go to pc + off
//   if the two registers are equal, else to pc + 1; Jal(rd, off), JAL: rd := pc + 1, go to
//   pc + off. 32 registers hold mathematical integers, x0 hardwired through E105's Rd and Wr. A
//   program prog is a seq<Instr>; pc is an int index into it, and InProg(prog, pc) says
//   0 <= pc < |prog|. IStep runs prog[pc] (Exec for the registers, NextPc for the pc); outside
//   prog it halts (changes nothing), so a jump out of prog, negative targets too, ends the run.
//   IRun(prog, s, k) is k steps, the LAST one outermost.
//   A pipeline state Pipe(fpc, x, f, d) has the fetch pc fpc, the register file x and two
//   latches (Option values; None is an empty latch, a bubble): f (IF/ID) and d (ID/EX). Each
//   holds a Slot(pc, pred): the pc of an instruction in flight and the pc IF predicted would
//   follow it. The branch predictor pred: int -> int is an arbitrary function, a parameter of
//   every step and lemma. WF says x has 32 registers and every latch's pc is in prog; PStep
//   keeps it. One cycle, PStep: EX runs the instruction at d and computes its actual next pc a.
//   If a differs from d's pred (a mispredict), the cycle squashes f and whatever IF fetched, and
//   redirects IF to a. Otherwise f moves to d, and IF fetches fpc into f with prediction
//   pred(fpc) and moves fpc to pred(fpc) (only while fpc is in prog). PRun is n cycles, the LAST
//   one outermost.
//   Write Flush(prog, p): the ISA state reached by completing every instruction in flight that
//   will commit (one that will be squashed does not). Write the invariant Inv (outside the spec;
//   the stub is true) and prove RunRefines: from an empty pipeline, n cycles flush to the ISA
//   state after some k <= n steps. A stutter is a cycle after which Flush is unchanged. Flush
//   takes its ISA step in the cycle where IF fetches an instruction that will commit, not when
//   EX executes it (Flush already counted it). FlushEmpty, FlushOnlyF, FlushOnlyD, FlushOnPath
//   and FlushSquashed are tests with empty bodies, one per latch case: together they pin Flush.
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W2, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Flush, Inv, each MILESTONE and RunRefines have a SKELETON: the order in which those entries
//   are used.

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

function Apply(op: Op, a: int, b: int): int {
  match op
  case Add => a + b
  case Sub => a - b
  case Mul => a * b
}

datatype Instr =
  | Alu(op: Op, rd: Reg, rs1: Reg, rs2: Reg)
  | Beq(rs1: Reg, rs2: Reg, off: int)
  | Jal(rd: Reg, off: int)

function Exec(i: Instr, pc: int, x: seq<int>): seq<int>
  requires |x| == 32
{
  match i
  case Alu(op, rd, rs1, rs2) => Wr(x, rd, Apply(op, Rd(x, rs1), Rd(x, rs2)))
  case Beq(_, _, _) => x
  case Jal(rd, _) => Wr(x, rd, pc + 1)
}

function NextPc(i: Instr, pc: int, x: seq<int>): int
  requires |x| == 32
{
  match i
  case Alu(_, _, _, _) => pc + 1
  case Beq(rs1, rs2, off) => if Rd(x, rs1) == Rd(x, rs2) then pc + off else pc + 1
  case Jal(_, off) => pc + off
}

datatype ISA = ISA(pc: int, x: seq<int>)

predicate InProg(prog: seq<Instr>, pc: int) {
  0 <= pc < |prog|
}

function IStep(prog: seq<Instr>, s: ISA): ISA
  requires |s.x| == 32
{
  if InProg(prog, s.pc) then ISA(NextPc(prog[s.pc], s.pc, s.x), Exec(prog[s.pc], s.pc, s.x)) else s
}

function IRun(prog: seq<Instr>, s: ISA, k: nat): ISA
  requires |s.x| == 32
  ensures |IRun(prog, s, k).x| == 32
{
  if k == 0 then s else IStep(prog, IRun(prog, s, k - 1))
}

datatype Option<T> = None | Some(v: T)

// An instruction in flight: its pc, and the pc IF predicted would follow it.
datatype Slot = Slot(pc: int, pred: int)

datatype Pipe = Pipe(fpc: int, x: seq<int>, f: Option<Slot>, d: Option<Slot>)

ghost predicate WF(prog: seq<Instr>, p: Pipe) {
  && |p.x| == 32
  && (p.f.Some? ==> InProg(prog, p.f.v.pc))
  && (p.d.Some? ==> InProg(prog, p.d.v.pc))
}

// IF: fetch fpc into f with its prediction, and follow the prediction; d is the new ID/EX latch.
function Fetch(prog: seq<Instr>, pred: int -> int, fpc: int, x: seq<int>, d: Option<Slot>): Pipe {
  if InProg(prog, fpc) then Pipe(pred(fpc), x, Some(Slot(fpc, pred(fpc))), d)
  else Pipe(fpc, x, None, d)
}

function PStep(prog: seq<Instr>, pred: int -> int, p: Pipe): Pipe
  requires WF(prog, p)
  ensures WF(prog, PStep(prog, pred, p))
{
  match p.d
  case None => Fetch(prog, pred, p.fpc, p.x, p.f)
  case Some(s) =>
    var a := NextPc(prog[s.pc], s.pc, p.x);
    var x1 := Exec(prog[s.pc], s.pc, p.x);
    if a != s.pred then Pipe(a, x1, None, None)
    else Fetch(prog, pred, p.fpc, x1, p.f)
}

function PRun(prog: seq<Instr>, pred: int -> int, p: Pipe, n: nat): Pipe
  requires WF(prog, p)
  ensures WF(prog, PRun(prog, pred, p, n))
{
  if n == 0 then p else PStep(prog, pred, PRun(prog, pred, p, n - 1))
}
// END SPEC

/* SKELETON · Flush
  1. Flush answers: which ISA state does this pipeline state stand for? Complete the work in
     flight that will commit, oldest first, and read off the state (Burch-Dill flushing, as in
     M121). Read each latch with match, or test .Some? before .v.
  2. The oldest instruction is the one in d: it executes next cycle whatever happens. Complete
     it with the ISA's own step, from the ISA state at its pc with the registers in x.
  3. The instruction in f was fetched on a prediction. It commits only if it is on the correct
     path; otherwise next cycle squashes it, and Flush must ignore it. Decide which, using the
     ISA state step 2 reached. W1's Abs makes the same choice for its one latch; FlushOnPath
     and FlushSquashed state the two outcomes.                                                 W1
  4. With d empty, an instruction in f is the oldest (FlushOnlyF); with both latches empty,
     nothing is in flight and FlushEmpty fixes the answer.
  5. Nothing to prove here: the five Flush tests check one case each, and Commute (a milestone)
     checks that a cycle is a step or a stutter.
  Checkpoints (Inv, the milestones and RunRefines from the solution). Each error is "a
  postcondition could not be proved on this return path"; its related location is the ensures
  of the lemma named. The placeholder ISA(p.fpc, p.x): five errors, at FlushOnlyF, FlushOnlyD,
  FlushOnPath, FlushSquashed and Commute (the line || Flush(prog, PStep(prog, pred, p)) ==
  IStep(prog, Flush(prog, p))). Always completing f after d, or taking one more ISA step after d
  whenever f is full (from the pc d reached, not f's): FlushSquashed and Commute. Completing d
  and ignoring f whenever d is full: FlushOnPath only (Commute passes: that map lags and
  stutters a cycle later). Each latch read at its pc without completing it (a commit-point map):
  the four tests other than FlushEmpty, and not Commute. Not completing f when d is empty:
  FlushOnlyF and Commute. RunInv and RunRefines stay quiet: they use Commute's ensures, which a
  failing Commute still promises. Reading p.f.v without knowing p.f.Some?: "destructor 'v' can
  only be applied to datatype values constructed by 'Some'" at the read, plus FlushOnlyD and
  Commute. Try checkpoints on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
function Flush(prog: seq<Instr>, p: Pipe): ISA
  requires WF(prog, p)
  ensures |Flush(prog, p).x| == 32
// END SPEC
{
  match p.d
  case None =>
    (match p.f
     case None => ISA(p.fpc, p.x)
     case Some(t) => IStep(prog, ISA(t.pc, p.x)))
  case Some(s) =>
    var s1 := IStep(prog, ISA(s.pc, p.x));
    match p.f
    case None => s1
    // WHY: f is on the correct path only if d's actual next pc is f's pc; otherwise it will be squashed.
    case Some(t) => if t.pc == s1.pc then IStep(prog, s1) else s1
}

/* SKELETON · Inv
  Inv is yours: write its body (the stub is true). It must hold at every empty pipeline
  (RunRefines starts there), be kept by every cycle for every predictor (InvStep), and be strong
  enough for Commute. WF is separate and frozen, so Inv need not repeat it. Put one conjunct per
  line, each with a comment naming its role.                                                   R5
  1. Where IF fetches next, relative to the youngest instruction in flight. Two conjuncts: one
     for when f is full, one for when only d is full. Read PStep's Fetch: what it stores in the
     new Slot, and where it moves fpc.
  2. How the two latches relate when both are full: what made IF fetch f's pc.
  3. pred appears nowhere in Inv: nothing is known about it, and the conjuncts hold however bad
     the predictions are.                                                                    R1
  Checkpoints (Flush from the solution, the milestones and RunRefines as in the solution). The
  stub true: "a postcondition could not be proved on this return path" at Commute (related
  location the || line of its ensures). Without the conjunct for a full f: two errors at
  InvStep, the same message with related location ensures Inv(prog, PStep(prog, pred, p)), each
  pointing ("this proposition could not be proved") at one of the other two conjuncts, which
  that cycle no longer keeps. Without the conjunct for only d full, or without the conjunct of
  step 2: the Commute error only.
*/
ghost predicate Inv(prog: seq<Instr>, p: Pipe)
{
  // IF continues at the prediction for the youngest instruction in flight (f when full) ...
  && (p.f.Some? ==> p.fpc == p.f.v.pred)
  // ... or for d, when only d is full.
  && (p.f.None? && p.d.Some? ==> p.fpc == p.d.v.pred)
  // f was fetched at the pc predicted for d.
  && (p.f.Some? && p.d.Some? ==> p.f.v.pc == p.d.v.pred)
}

// MILESTONE (optional: change or delete)
/* SKELETON · InvStep (milestone)
  1. With the right Inv the body is empty: the verifier unfolds PStep, Fetch and Inv, in every
     case (d empty, d mispredicted, d predicted right; IF fetching or not).                   R5
  Checkpoint. A missing conjunct: "a postcondition could not be proved on this return path",
  related location ensures Inv(prog, PStep(prog, pred, p)) and "this proposition could not be
  proved" at the conjunct the cycle no longer keeps.
*/
lemma InvStep(prog: seq<Instr>, pred: int -> int, p: Pipe)
  requires WF(prog, p) && Inv(prog, p)
  ensures Inv(prog, PStep(prog, pred, p))
{
}

// MILESTONE (optional: change or delete)
/* SKELETON · Commute (milestone)
  1. One cycle, seen through Flush, is one ISA step or none (a stutter). With the right Flush
     and Inv the body is empty, as W1's.                                                       W1
  2. When it fails, the error does not say which case. Copy the lemma under a new name and add
     a requires that picks a case (p.d.None?, then p.d.Some? && p.f.None?, …), as in M121's R2:
     the copy verifies exactly when your Flush and Inv are right in that case.
  Checkpoint. A Flush or Inv that is wrong in some case: "a postcondition could not be proved
  on this return path", related location this ensures.
*/
lemma Commute(prog: seq<Instr>, pred: int -> int, p: Pipe)
  requires WF(prog, p) && Inv(prog, p)
  ensures Flush(prog, PStep(prog, pred, p)) == Flush(prog, p)
       || Flush(prog, PStep(prog, pred, p)) == IStep(prog, Flush(prog, p))
{
}

// MILESTONE (optional: change or delete)
/* SKELETON · RunInv (milestone)
  1. Induction on n by hand ({:induction false} turns off Dafny's own attempt). PRun and IRun
     put the LAST step outermost, so the hypothesis is RunInv for n - 1 cycles of the same p: a
     recursive call. W2 is the dual (its runs put the first step innermost).                  W2
  2. n == 0: zero cycles are zero ISA steps, but the verifier never invents the witness 0:
     assert the equation at k = 0.                                                            R2
  3. n > 0: the hypothesis gives an exists. Name its witness k with :|, for the state q after
     n - 1 cycles.                                                                            R3
  4. The last cycle is Commute at q (and InvStep at q for the first ensures). Split on its
     disjunction: a stutter keeps the witness k; a step needs k + 1, which you assert.     R4, W2
     (The verifier also finds the Commute and InvStep facts by unfolding, so those two calls
     are optional; they say what the proof uses.)
  Checkpoints (Flush and Inv from the solution). Empty body: "a postcondition could not be
  proved on this return path", related location the exists ensures. Without the n == 0 assert:
  the same error, at the if n == 0 line; without the k + 1 assert: the same error, at the if
  that tests for a step. Without the recursive call: "cannot establish the existence of LHS
  values that satisfy the such-that predicate" at the :| line, plus "a precondition for this
  call could not be proved" at the InvStep call, once per Inv conjunct about a full latch that
  the verifier cannot prove from nothing (two with the solution's Inv). W2's call shape,
  RunInv(prog, pred, PStep(prog, pred, p), n - 1): those errors, plus "cannot prove termination;
  try supplying a decreases clause" at the call.
*/
lemma {:induction false} RunInv(prog: seq<Instr>, pred: int -> int, p: Pipe, n: nat)
  requires WF(prog, p) && Inv(prog, p)
  ensures Inv(prog, PRun(prog, pred, p, n))
  ensures exists k: nat :: k <= n && Flush(prog, PRun(prog, pred, p, n)) == IRun(prog, Flush(prog, p), k)
{
  if n == 0 {
    assert Flush(prog, PRun(prog, pred, p, 0)) == IRun(prog, Flush(prog, p), 0);
  } else {
    RunInv(prog, pred, p, n - 1);
    var q := PRun(prog, pred, p, n - 1);
    var k: nat :| k <= n - 1 && Flush(prog, q) == IRun(prog, Flush(prog, p), k);
    InvStep(prog, pred, q);
    Commute(prog, pred, q);
    if Flush(prog, PStep(prog, pred, q)) != Flush(prog, q) {
      assert Flush(prog, PRun(prog, pred, p, n)) == IRun(prog, Flush(prog, p), k + 1);
    }
  }
}

/* SKELETON · RunRefines
  1. An empty pipeline satisfies your Inv (every conjunct is about a full latch), and the
     verifier sees that by unfolding.
  2. RunInv from p gives the exists for Flush(prog, p), which is ISA(p.fpc, p.x) by FlushEmpty
     (the verifier unfolds Flush, so no call is needed).                                      W2
  Checkpoint. Empty body: "a postcondition could not be proved on this return path", related
  location ensures exists k: nat :: k <= n && ….
*/

// BEGIN SPEC
lemma FlushEmpty(prog: seq<Instr>, p: Pipe)
  requires WF(prog, p) && p.f.None? && p.d.None?
  ensures Flush(prog, p) == ISA(p.fpc, p.x)
{}

lemma FlushOnlyF(prog: seq<Instr>, p: Pipe)
  requires WF(prog, p) && p.f.Some? && p.d.None?
  ensures Flush(prog, p) == IStep(prog, ISA(p.f.v.pc, p.x))
{}

lemma FlushOnlyD(prog: seq<Instr>, p: Pipe)
  requires WF(prog, p) && p.f.None? && p.d.Some?
  ensures Flush(prog, p) == IStep(prog, ISA(p.d.v.pc, p.x))
{}

lemma FlushOnPath(prog: seq<Instr>, p: Pipe)
  requires WF(prog, p) && p.f.Some? && p.d.Some?
  requires p.f.v.pc == NextPc(prog[p.d.v.pc], p.d.v.pc, p.x)
  ensures Flush(prog, p) == IStep(prog, IStep(prog, ISA(p.d.v.pc, p.x)))
{}

lemma FlushSquashed(prog: seq<Instr>, p: Pipe)
  requires WF(prog, p) && p.f.Some? && p.d.Some?
  requires p.f.v.pc != NextPc(prog[p.d.v.pc], p.d.v.pc, p.x)
  ensures Flush(prog, p) == IStep(prog, ISA(p.d.v.pc, p.x))
{}

lemma RunRefines(prog: seq<Instr>, pred: int -> int, p: Pipe, n: nat)
  requires WF(prog, p) && p.f.None? && p.d.None?
  ensures exists k: nat :: k <= n && Flush(prog, PRun(prog, pred, p, n)) == IRun(prog, ISA(p.fpc, p.x), k)
// END SPEC
{
  RunInv(prog, pred, p, n);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Flush: W1's Abs with two latches, oldest first: d always completes, f only if it is on the
    path d's step reached; the five Flush tests give each case. Inv: read PStep's Fetch and its
    squash test; R5's errors name the conjunct a cycle does not keep. RunInv: W2 with the runs
    turned round: R3 on the hypothesis, R4 on Commute's disjunction, R2 for the witnesses.
H2. Flush: for d == Some(s), s1 := IStep(prog, ISA(s.pc, p.x)); f commits when f's pc is s1.pc.
    For d == None, f (if full) commits. Inv: fpc is f's pred when f is full; fpc is d's pred when
    only d is full; f's pc is d's pred when both are full. RunInv: for n > 0, RunInv at n - 1
    (same p), pick k with :|, Commute at q := PRun(prog, pred, p, n - 1), then witness k or
    k + 1. RunRefines: RunInv at p.
H3. Flush:  match p.d
            case None => (match p.f case None => ISA(p.fpc, p.x)
                                    case Some(t) => IStep(prog, ISA(t.pc, p.x)))
            case Some(s) =>
              var s1 := IStep(prog, ISA(s.pc, p.x));
              match p.f case None => s1
                        case Some(t) => if t.pc == s1.pc then IStep(prog, s1) else s1
    Inv:    && (p.f.Some? ==> p.fpc == p.f.v.pred)
            && (p.f.None? && p.d.Some? ==> p.fpc == p.d.v.pred)
            && (p.f.Some? && p.d.Some? ==> p.f.v.pc == p.d.v.pred)
    RunInv: if n == 0 { assert Flush(prog, PRun(prog, pred, p, 0)) == IRun(prog, Flush(prog, p), 0); }
            else { RunInv(prog, pred, p, n - 1); var q := PRun(prog, pred, p, n - 1);
                   var k: nat :| k <= n - 1 && Flush(prog, q) == IRun(prog, Flush(prog, p), k);
                   InvStep(prog, pred, q); Commute(prog, pred, q);
                   if Flush(prog, PStep(prog, pred, q)) != Flush(prog, q) {
                     assert Flush(prog, PRun(prog, pred, p, n)) == IRun(prog, Flush(prog, p), k + 1); } }
    RunRefines:  RunInv(prog, pred, p, n);
*/
