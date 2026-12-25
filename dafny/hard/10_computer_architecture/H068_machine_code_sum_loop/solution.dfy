// H068 | Verifying a machine-code loop | 30-60 min | inductive assertions per pc, match on int, opaque and reveal, induction over steps, nonlinear arithmetic lemma, milestones, computer architecture
// GOAL
//   Prove a machine-code loop correct on a toy RISC-V core fixed at xlen = 32 (RV32). A word is
//   an int in 0 .. XLEN - 1, with XLEN = 2^32; Wrap(v) = v % XLEN reduces any int v to a word
//   (% is Euclidean: never negative). The state is the pc (a byte address) and the register file
//   x, 32 ints. Rd(x, r) reads register r, with x0 hardwired to 0; Wr(x, rd, v) writes v to
//   register rd and drops a write to x0. Step runs one instruction. Add and Addi write a sum to
//   rd and go to pc + 4. Beq(rs1, rs2, off) adds off to the pc when its two registers are equal
//   and goes to pc + 4 otherwise. Jal(rd, off) writes pc + 4 to rd and adds off to the pc (with
//   rd = x0 it is a plain jump). Jalr(rd, rs1, imm) jumps to Rd(x, rs1) + imm and writes pc + 4
//   to rd, but when that target is not a multiple of 4 it traps instead: it goes to MTVEC =
//   0x100, the fixed address of the trap handler, and writes nothing. Prog does not use Jalr.
//   Every computed pc and every written value is wrapped. Run(s, prog, n) executes up to n steps
//   of prog, a map from addresses to instructions, and stops early at an address that holds
//   none. Prog adds N + (N - 1) + … + 1 into x10 while it counts x11 down from N:
//      0: x10 := 0           4: if x11 == 0 goto 20     8: x10 := x10 + x11
//     12: x11 := x11 - 1    16: goto 4                  20: nothing there: the program has exited
//   Prove SumLoop, partial correctness: start at pc 0 with N in x11 (N <= 65535, so no sum ever
//   wraps) and any values in the other registers; for EVERY step count k, if the run is at the exit
//   pc 20 after k steps, then x10 holds N * (N + 1) / 2. Nothing is claimed about a run that has
//   not exited. Wrap is opaque: the verifier knows its body only after `reveal Wrap();`. Axiom
//   (the @Axiom attribute, which accepts a lemma without proof) is banned.
// BANNED: Axiom
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used, milestones included.

// BEGIN SPEC
const XLEN: int := 0x1_0000_0000

const MTVEC: int := 0x100

opaque function Wrap(v: int): int { v % XLEN }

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

datatype Instr =
  | Add(rd: Reg, rs1: Reg, rs2: Reg)
  | Addi(rd: Reg, rs1: Reg, imm: int)
  | Beq(rs1: Reg, rs2: Reg, off: int)
  | Jal(rd: Reg, off: int)
  | Jalr(rd: Reg, rs1: Reg, imm: int)

datatype State = State(pc: int, x: seq<int>)

function Step(s: State, i: Instr): State
  requires |s.x| == 32
{
  match i
  case Add(rd, rs1, rs2) =>
    State(Wrap(s.pc + 4), Wr(s.x, rd, Wrap(Rd(s.x, rs1) + Rd(s.x, rs2))))
  case Addi(rd, rs1, imm) =>
    State(Wrap(s.pc + 4), Wr(s.x, rd, Wrap(Rd(s.x, rs1) + imm)))
  case Beq(rs1, rs2, off) =>
    State(if Rd(s.x, rs1) == Rd(s.x, rs2) then Wrap(s.pc + off) else Wrap(s.pc + 4), s.x)
  case Jal(rd, off) =>
    State(Wrap(s.pc + off), Wr(s.x, rd, Wrap(s.pc + 4)))
  case Jalr(rd, rs1, imm) =>
    var t := Wrap(Rd(s.x, rs1) + imm);
    if t % 4 != 0 then State(MTVEC, s.x) else State(t, Wr(s.x, rd, Wrap(s.pc + 4)))
}

function Run(s: State, prog: map<int, Instr>, n: nat): State
  requires |s.x| == 32
  decreases n
{
  if n == 0 || s.pc !in prog then s else Run(Step(s, prog[s.pc]), prog, n - 1)
}

const Prog: map<int, Instr> := map[
  0 := Addi(10, 0, 0),
  4 := Beq(11, 0, 16),
  8 := Add(10, 10, 11),
  12 := Addi(11, 11, -1),
  16 := Jal(0, -12)]
// END SPEC

/* SKELETON · SumLoop
  The inductive assertion method (Floyd's), on machine code: attach an assertion to every pc,
  show that each instruction takes its pc's assertion to the assertion of the pc it goes to, and
  read the answer off the assertion at the exit pc. The milestones below are the pieces.
  1. WrapId (milestone): Wrap leaves a word unchanged. Wrap is opaque, so: one reveal.         R1
  2. TriBound (milestone): Tri(n) = n + (n - 1) + … + 1 (defined below) equals n * (n + 1) / 2
     and stays below XLEN for n <= 65535. Add two helper lemmas, each a {:induction false}
     induction with one recursive call: TriClosed(n), the closed form doubled,
     2 * Tri(n) == n * (n + 1) (no division to worry about), and TriMono(n, m), Tri monotone,
     n <= m ==> Tri(n) <= Tri(m), recursing on m. TriBound then calls TriClosed at n and at
     the literal 65535, and TriMono from n to 65535. W1 is the bound half of this, for Odd
     and 255.                                                                  R2, R3, R4, W1
  3. Assn(N, s) (milestone): |s.x| == 32 and N <= 65535, then `match s.pc`, one assertion per
     pc, and `case _ => false`. At pc 0: x11 holds N. At the loop head (pc 4): x11 lies in
     0 .. N, x10 is not negative, and x10 plus the part of the sum still to be added equals
     Tri(N). At pcs 8, 12 and 16: that fact as it stands after each instruction (at 8 the branch
     was not taken; at 12 x11 has been added in, so the part still to be added is one term
     shorter; at 16 x11 has been counted down). At the exit (pc 20): x10 equals Tri(N).          R5
  4. StepAssn (milestone): call TriBound(N), and WrapId at s.pc + 4 (every instruction here
     builds Wrap(s.pc + 4): as the next pc, as Beq's fall-through, or as the value Jal writes
     to x0, which is dropped), then `match s.pc`. In each case call WrapId at every other
     Wrap term that instruction makes: a branch or jump target, a value it writes. WrapId's
     requires (the value is a word) is where step 3's bounds are spent.                    R6, W2
  5. RunAssn (milestone): follow Run's case split: StepAssn, then the recursive call on the
     next state with k - 1.                                                               R2, W3
  6. SumLoop: RunAssn from s0 (Assn at pc 0 holds there), then TriBound(N), which turns Tri(N)
     into N * (N + 1) / 2.                                                                    W4
  Checkpoints (try each on a copy with tools/check-file <copy>). The stub: 5 errors, all "a
  postcondition could not be proved on this return path": one at ensures Wrap(v) == v, two at
  TriBound's ensures (one per conjunct), two at SumLoop's (|t.x| == 32 and the value of x10;
  with Assn = true nothing is known about the run). WrapId without the reveal: the
  postcondition error at ensures Wrap(v) == v. TriBound without TriClosed(65535), or without
  TriMono(n, 65535): "Verification out of resource (TriBound)". StepAssn
  without TriBound(N), or Assn without "x10 is not negative" at pc 8: "a precondition for this
  call could not be proved" at the WrapId call of case 8, related location requires
  0 <= v < XLEN. StepAssn without WrapId(s.pc + 4): four postcondition errors at ensures
  Assn(N, Step(s, Prog[s.pc])), each with a related location "this proposition could not be
  proved" in Assn, at cases unrelated to the instruction (case 0, case 12, case 20, case _):
  with Wrap(s.pc + 4) unknown the next pc could be anything, so here the related location does
  not name the pc the instruction goes to (unlike W2). The assertion at pc 12 written with
  Tri(s.x[11]) (as if x11 were not yet added in): two such errors, related locations case 12
  (reached from pc 8) and case 16 (reached from pc 12).
  RunAssn without the recursive call: five postcondition errors at its ensures. SumLoop
  without TriBound(N): one postcondition error at its ensures.
*/

// Tri(n) = n + (n - 1) + … + 1 + 0, the n-th triangular number (a helper: change it if you like).
ghost function Tri(n: nat): nat { if n == 0 then 0 else n + Tri(n - 1) }

// MILESTONE (optional: change or delete)
// Wrap leaves a word unchanged.
lemma WrapId(v: int)
  requires 0 <= v < XLEN
  ensures Wrap(v) == v
{
  reveal Wrap();
}

// Helper: the closed form, doubled so that no division appears.
lemma {:induction false} TriClosed(n: nat)
  ensures 2 * Tri(n) == n * (n + 1)
{
  if n > 0 {
    TriClosed(n - 1);
  }
}

// Helper: Tri grows with n.
lemma {:induction false} TriMono(n: nat, m: nat)
  requires n <= m
  ensures Tri(n) <= Tri(m)
  decreases m
{
  if n < m {
    TriMono(n, m - 1);
  }
}

// MILESTONE (optional: change or delete)
// The closed form of Tri, and the bound that keeps every sum below XLEN.
lemma {:induction false} TriBound(n: nat)
  requires n <= 65535
  ensures Tri(n) == n * (n + 1) / 2 && Tri(n) < XLEN
{
  TriClosed(n);
  // WHY: n * (n + 1) <= 65535 * 65536 is nonlinear, out of the verifier's reach. At the literal
  // 65535 the closed form is a plain number, and monotonicity carries that bound down to n.
  TriClosed(65535);
  TriMono(n, 65535);
}

// MILESTONE (optional: change or delete; StepAssn and RunAssn use Assn)
// The assertion attached to each pc of Prog, for the input N.
ghost predicate Assn(N: nat, s: State)
{
  && |s.x| == 32
  && N <= 65535
  && match s.pc
     case 0 => s.x[11] == N
     case 4 => 0 <= s.x[11] <= N && 0 <= s.x[10] && s.x[10] + Tri(s.x[11]) == Tri(N)
     case 8 => 0 < s.x[11] <= N && 0 <= s.x[10] && s.x[10] + Tri(s.x[11]) == Tri(N)
     case 12 => 0 < s.x[11] <= N && 0 <= s.x[10] && s.x[10] + Tri(s.x[11] - 1) == Tri(N)
     case 16 => 0 <= s.x[11] < N && 0 <= s.x[10] && s.x[10] + Tri(s.x[11]) == Tri(N)
     case 20 => s.x[10] == Tri(N)
     case _ => false
}

// MILESTONE (optional: change or delete)
// One instruction of Prog takes the assertion at its pc to the assertion at the next pc.
lemma StepAssn(N: nat, s: State)
  requires |s.x| == 32 && Assn(N, s) && s.pc in Prog
  ensures Assn(N, Step(s, Prog[s.pc]))
{
  TriBound(N);
  WrapId(s.pc + 4);
  match s.pc
  case 0 => WrapId(0);
  case 4 => WrapId(s.pc + 16);
  case 8 => WrapId(s.x[10] + s.x[11]);
  case 12 => WrapId(s.x[11] - 1);
  case 16 => WrapId(s.pc - 12);
}

// MILESTONE (optional: change or delete)
// A run of any length keeps the assertion.
lemma {:induction false} RunAssn(N: nat, s: State, k: nat)
  requires |s.x| == 32 && Assn(N, s)
  ensures Assn(N, Run(s, Prog, k))
  decreases k
{
  if k > 0 && s.pc in Prog {
    StepAssn(N, s);
    RunAssn(N, Step(s, Prog[s.pc]), k - 1);
  }
}

// BEGIN SPEC
lemma SumLoop(s0: State, N: nat, k: nat)
  requires |s0.x| == 32 && s0.pc == 0 && s0.x[11] == N && N <= 65535
  ensures var t := Run(s0, Prog, k); t.pc == 20 ==> |t.x| == 32 && t.x[10] == N * (N + 1) / 2
// END SPEC
{
  RunAssn(N, s0, k);
  TriBound(N);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Assertion per pc, step lemma, run lemma, read-off: R5 and W2–W4 do all four on a
    straight-line program. The loop is new: the assertion at pc 4 must survive one trip round
    the loop, and Tri is the right currency for "the part of the sum still to be added". Every
    bound that WrapId needs comes from TriBound (R2–R4, W1).
H2. At pc 4 the assertion says x10 + Tri(x11) == Tri(N), with 0 <= x11 <= N and 0 <= x10. At
    12, x11 has been added in, so there it is x10 + Tri(x11 - 1) == Tri(N). StepAssn:
    TriBound(N), WrapId(s.pc + 4), then per pc the WrapId call for the target or the written
    value. TriBound: TriClosed(n); TriClosed(65535); TriMono(n, 65535) (step 2's helpers).
H3. Assn: |s.x| == 32 && N <= 65535 && match s.pc
      case 0 => s.x[11] == N
      case 4 => 0 <= s.x[11] <= N && 0 <= s.x[10] && s.x[10] + Tri(s.x[11]) == Tri(N)
      case 8 => 0 < s.x[11] <= N && 0 <= s.x[10] && s.x[10] + Tri(s.x[11]) == Tri(N)
      case 12 => 0 < s.x[11] <= N && 0 <= s.x[10] && s.x[10] + Tri(s.x[11] - 1) == Tri(N)
      case 16 => 0 <= s.x[11] < N && 0 <= s.x[10] && s.x[10] + Tri(s.x[11]) == Tri(N)
      case 20 => s.x[10] == Tri(N)
      case _ => false
    StepAssn's cases: 0 => WrapId(0); 4 => WrapId(s.pc + 16); 8 => WrapId(s.x[10] + s.x[11]);
      12 => WrapId(s.x[11] - 1); 16 => WrapId(s.pc - 12);
    Helpers: TriClosed(n) ensures 2 * Tri(n) == n * (n + 1), body if n > 0 { TriClosed(n - 1); }
             TriMono(n, m) ensures Tri(n) <= Tri(m), body if n < m { TriMono(n, m - 1); }
*/
