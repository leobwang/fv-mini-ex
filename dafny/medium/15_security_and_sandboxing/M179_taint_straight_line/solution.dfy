// M179 | Dynamic taint tracking is sound | 12-18 min | relational induction, generalizing a lemma, two-run relation, datatype update
// GOAL
//   Dynamic taint tracking (as in TaintCheck, Newsome & Song 2005) marks every value derived
//   from untrusted input and checks the marks at the sinks. The machine has NRegs = 4
//   registers, numbered 0..3 (a Reg). A state St holds each register's value (val) and taint
//   bit (taint; true = derived from untrusted input), the output written so far (out), and ok
//   (false once the monitor has seen a violation). Wf(s) says val and taint have NRegs
//   entries. Programs are straight-line code, so only explicit flows exist: a value reaches a
//   register by being copied or computed from another. (An implicit flow leaks through WHICH
//   branch runs, e.g. writing a constant only when a tainted value is 0; with no branches there
//   are none, and H108 covers them.) Exec(s, ins, x) runs one instruction: Src d reads the
//   untrusted value x into d and taints d; Const d k loads k, untainted; Add d a b stores
//   val[a] + val[b], tainted if either operand is (OR); Mov d a copies a's value and taint;
//   Out a appends val[a] to out and, if a is tainted, also clears ok (the write happened; the
//   monitor rejects the run). Run(s, p, inp) runs p front to back, and inp[j] is the value
//   instruction j reads if it is a Src (other instructions ignore it). The attacker chooses
//   every untrusted value: i1 and i2 are any two input sequences. Prove TaintSound: from the
//   same start state, if both runs end with ok, their outputs are equal (attacker input never
//   reaches an accepted sink). Your relation and helper lemma go outside the spec. TaintSound
//   is {:induction false}: Dafny's own induction on p cannot prove it and, under a wrong
//   attempt, can run out of resources trying; the attribute turns it off so errors stay plain.
//   On your helper it is optional: without it, Dafny's automatic induction supplies the
//   helper's recursive call; with it (as in the solution), you write that call.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · TaintSound
  1. TaintSound is not an induction hypothesis for itself: after one Src the two runs hold
     different values, so the rest of the two runs no longer starts from ONE state. Outside the
     spec, define a ghost predicate relating two states (one from each run), and prove the
     statement for two related starts instead.                                                 R2
  2. The relation, one conjunct per role (W1 has the last two roles, for one cell):
       both states are well formed: lets the next conjunct index registers                    R3
       while run 1 has raised no alarm, the two outputs are equal: a guarded conjunct         R4
       every register untainted in run 1 holds the same value in both runs: a forall over
       register numbers, guarded by run 1's taint bit                                          R3
     (Equal taint bits in both runs are true as well, but the proof does not need them.)
  3. A helper lemma: from two related states, the two runs of the same program end related.
     Its first parameters change in the recursive call, so it needs a decreases on the
     program's length. Body: for a nonempty program, call it on the rest, from the two states
     after one Exec (each run with its own input). Each Exec keeps the relation with no
     help: the datatype updates unfold by themselves. Automatic induction would supply exactly
     this call; mark the helper {:induction false} (as W1 does) to write it yourself.         R1, R5
  4. TaintSound's body: one call of the helper with the start state as both states. The
     relation holds of (s, s) with no help, and its output conjunct gives the postcondition.   R2
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" at the
  body's opening brace, with the ensures as related location. TaintSound calling itself inside
  `if |p| > 0` on the rest, from the state after run 1's first step: the same error at that
  block's opening brace, plus "cannot prove termination; try supplying a decreases clause" at
  the call. Helper without the decreases: that termination error at the recursive call. Helper
  {:induction false} with an empty body: "a postcondition could not be proved on this return
  path" on the helper, with the relation's conjuncts as related locations. Without the
  attribute, the empty body verifies once the decreases is there (automatic induction supplies
  the call), and fails the same way when the decreases is missing too. Register conjunct missing, or not
  guarded by the taint bit: "a precondition for this call could not be proved" at the
  recursive call, with the helper's requires and one conjunct as related locations (the output
  conjunct when the register conjunct is missing, the forall when it is unguarded). Output
  conjunct unguarded: the same error, pointing at that conjunct; output conjunct missing:
  TaintSound's postcondition error. Without the well-formed conjunct: "index out of range" on
  the register conjunct, and "function precondition could not be proved" at Run and Exec in
  the helper.
*/

// BEGIN SPEC
const NRegs := 4

type Reg = r: int | 0 <= r < NRegs

datatype Instr =
  | Src(d: Reg) | Const(d: Reg, k: int) | Add(d: Reg, a: Reg, b: Reg) | Mov(d: Reg, a: Reg)
  | Out(a: Reg)

datatype St = St(val: seq<int>, taint: seq<bool>, out: seq<int>, ok: bool)

ghost predicate Wf(s: St)
{
  |s.val| == NRegs && |s.taint| == NRegs
}

ghost function Exec(s: St, ins: Instr, x: int): St
  requires Wf(s)
{
  match ins
  case Src(d) => s.(val := s.val[d := x], taint := s.taint[d := true])
  case Const(d, k) => s.(val := s.val[d := k], taint := s.taint[d := false])
  case Add(d, a, b) =>
    s.(val := s.val[d := s.val[a] + s.val[b]], taint := s.taint[d := s.taint[a] || s.taint[b]])
  case Mov(d, a) => s.(val := s.val[d := s.val[a]], taint := s.taint[d := s.taint[a]])
  case Out(a) => s.(out := s.out + [s.val[a]], ok := s.ok && !s.taint[a])
}

ghost function Run(s: St, p: seq<Instr>, inp: seq<int>): St
  requires Wf(s) && |inp| == |p|
  decreases |p|
{
  if |p| == 0 then s else Run(Exec(s, p[0], inp[0]), p[1..], inp[1..])
}

lemma {:induction false} TaintSound(s: St, p: seq<Instr>, i1: seq<int>, i2: seq<int>)
  requires Wf(s) && |i1| == |p| && |i2| == |p|
  ensures Run(s, p, i1).ok && Run(s, p, i2).ok ==> Run(s, p, i1).out == Run(s, p, i2).out
// END SPEC
{
  AgreeRun(s, s, p, i1, i2);
}

// Agree(s1, s2): s1 and s2 are states of two runs of the same program that an observer of the
// untainted data cannot tell apart.
ghost predicate Agree(s1: St, s2: St)
{
  Wf(s1) && Wf(s2)
  && (s1.ok ==> s1.out == s2.out)  // WHY: a tainted Out appends unequal values: equal only while ok
  && forall r :: 0 <= r < NRegs && !s1.taint[r] ==> s1.val[r] == s2.val[r]
}

lemma {:induction false} AgreeRun(s1: St, s2: St, p: seq<Instr>, i1: seq<int>, i2: seq<int>)
  requires Agree(s1, s2) && |i1| == |p| && |i2| == |p|
  ensures Agree(Run(s1, p, i1), Run(s2, p, i2))
  decreases |p|  // WHY: the states change in the recursive call, so the default measure fails
{
  if |p| > 0 {
    AgreeRun(Exec(s1, p[0], i1[0]), Exec(s2, p[0], i2[0]), p[1..], i1[1..], i2[1..]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A same-start statement is not an induction hypothesis: one Src step already makes the two
    states differ (R2's probe). Relate two states instead, prove the two-run lemma from related
    starts (R1), and get TaintSound as its special case (R2).
H2. The relation has three conjuncts: both well formed, outputs equal while run 1 is ok, and
    registers untainted in run 1 equal (R3, R4, W1). The helper needs decreases |p|; its body
    is one recursive call on p[1..] from the two stepped states (R1), which automatic induction
    supplies unless the helper is {:induction false}. TaintSound is one call at (s, s) (R2).
H3. ghost predicate Agree(s1: St, s2: St) {
      Wf(s1) && Wf(s2) && (s1.ok ==> s1.out == s2.out)
      && forall r :: 0 <= r < NRegs && !s1.taint[r] ==> s1.val[r] == s2.val[r] }
    lemma {:induction false} AgreeRun(s1: St, s2: St, p: seq<Instr>, i1: seq<int>, i2: seq<int>)
      requires Agree(s1, s2) && |i1| == |p| && |i2| == |p|
      ensures Agree(Run(s1, p, i1), Run(s2, p, i2))  decreases |p|
    { if |p| > 0 {
        AgreeRun(Exec(s1, p[0], i1[0]), Exec(s2, p[0], i2[0]), p[1..], i1[1..], i2[1..]); } }
    TaintSound's body: AgreeRun(s, s, p, i1, i2);
*/
