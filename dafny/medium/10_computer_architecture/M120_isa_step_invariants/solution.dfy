// M120 | ISA invariants: x0, PC alignment, traps | 15-20 min | opaque and reveal, modular arithmetic lemma, match on datatype, induction over steps, computer architecture
// GOAL
//   A toy RISC-V core (a named subset of RV32I/RV64I) keeps its invariant Inv at every step: x0
//   is zero, the pc is a 4-aligned word (a misaligned jalr traps to the handler address MTVEC
//   instead of jumping there), and every register holds a word. xlen is 32 or 64 (ValidXlen); a
//   word is an int in 0 .. Pow2(xlen) - 1, and Wrap(xlen, v) = v % Pow2(xlen) reduces any int v
//   to a word (% is Euclidean: never negative). The state is the pc (a byte address) and the
//   register file x, 32 ints. Rd(x, r) reads register r, with x0 hardwired to 0; Wr(x, rd, v)
//   writes v to register rd and drops a write to x0. Step runs one instruction. Add and Addi
//   write a sum to rd and go to pc + 4. Beq adds off to the pc when its two registers are equal.
//   Jal writes the return address pc + 4 to rd and adds off to the pc. Jalr jumps to
//   t = Wrap(xlen, Rd(x, rs1) + imm) and writes pc + 4 to rd, but when t is not a multiple of 4
//   it TRAPS: the pc becomes MTVEC = 0x100 and rd is not written. Every new pc and every written
//   value is wrapped; imm and off are unbounded ints. WFInstr: Beq and Jal offsets are multiples
//   of 4. Run(xlen, s, prog, n) executes up to n steps of prog, a map from addresses to
//   instructions, and stops early at an address that holds none. Inv: 32 registers, slot 0
//   holds 0, the pc is a 4-aligned word, every register holds a word. Prove WrapFacts (Wrap
//   gives a word and keeps the remainder mod 4), StepInv (a step keeps Inv) and RunInv (a whole
//   run keeps Inv). Pow2 and Wrap are opaque: the verifier knows their bodies only after
//   `reveal`, and otherwise only Pow2's ensures (Pow2(k) >= 1), plus what you get by calling the
//   frozen lemma XlenFacts (Pow2(xlen) % 4 == 0 and Pow2(xlen) > MTVEC, proved by Pow2Grows)
//   and WrapFacts. A lemma's facts hold only where you call it. RunInv carries
//   {:induction false}: the induction hypothesis is known only where you call RunInv yourself.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The three lemmas below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
opaque function Pow2(k: nat): nat
  ensures Pow2(k) >= 1
{
  if k == 0 then 1 else 2 * Pow2(k - 1)
}

predicate ValidXlen(xlen: nat) { xlen == 32 || xlen == 64 }

const MTVEC: int := 0x100

lemma XlenFacts(xlen: nat)
  requires ValidXlen(xlen)
  ensures Pow2(xlen) % 4 == 0 && Pow2(xlen) > MTVEC
{
  Pow2Grows(xlen);
}

lemma Pow2Grows(k: nat)
  requires k >= 9
  ensures Pow2(k) % 4 == 0 && Pow2(k) > MTVEC
{
  reveal Pow2();
}

opaque function Wrap(xlen: nat, v: int): int { v % Pow2(xlen) }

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

predicate WFInstr(i: Instr) {
  match i
  case Beq(_, _, off) => off % 4 == 0
  case Jal(_, off) => off % 4 == 0
  case _ => true
}

function Step(xlen: nat, s: State, i: Instr): State
  requires |s.x| == 32
{
  match i
  case Add(rd, rs1, rs2) =>
    State(Wrap(xlen, s.pc + 4), Wr(s.x, rd, Wrap(xlen, Rd(s.x, rs1) + Rd(s.x, rs2))))
  case Addi(rd, rs1, imm) =>
    State(Wrap(xlen, s.pc + 4), Wr(s.x, rd, Wrap(xlen, Rd(s.x, rs1) + imm)))
  case Beq(rs1, rs2, off) =>
    State(if Rd(s.x, rs1) == Rd(s.x, rs2) then Wrap(xlen, s.pc + off) else Wrap(xlen, s.pc + 4), s.x)
  case Jal(rd, off) =>
    State(Wrap(xlen, s.pc + off), Wr(s.x, rd, Wrap(xlen, s.pc + 4)))
  case Jalr(rd, rs1, imm) =>
    var t := Wrap(xlen, Rd(s.x, rs1) + imm);
    if t % 4 != 0 then State(MTVEC, s.x) else State(t, Wr(s.x, rd, Wrap(xlen, s.pc + 4)))
}

function Run(xlen: nat, s: State, prog: map<int, Instr>, n: nat): State
  requires |s.x| == 32
  decreases n
{
  if n == 0 || s.pc !in prog then s else Run(xlen, Step(xlen, s, prog[s.pc]), prog, n - 1)
}

ghost predicate Inv(xlen: nat, s: State) {
  && |s.x| == 32
  && s.x[0] == 0
  && 0 <= s.pc < Pow2(xlen) && s.pc % 4 == 0
  && forall r :: 0 <= r < 32 ==> 0 <= s.x[r] < Pow2(xlen)
}
// END SPEC

/* SKELETON · WrapFacts
  1. Wrap is opaque: until `reveal Wrap();` the verifier knows nothing about Wrap(xlen, v).     R1
  2. Call XlenFacts(xlen) for Pow2(xlen) % 4 == 0. After 1 and 2 the first ensures (a word)
     holds already: % by a positive number is in range, and Pow2's ensures says Pow2 >= 1.  R3
  3. The second ensures. Name m := Pow2(xlen) and q := v / m. Wrapping takes away q * m:
     v is q * m plus Wrap(xlen, v). Show that what it takes away is a multiple of 4, by two
     arithmetic asserts: v split into q * m and the remainder, then q * m rewritten so that
     a literal factor 4 shows (m is a multiple of 4). W1 does exactly this with 8.          R2, W1
  Checkpoints. The stub (empty body): three errors, "a postcondition could not be proved on
  this return path", one for each comparison of the ensures (Wrap is opaque). The same three
  without step 1. Steps 1-2 only: "Verification out of resource (WrapFacts)". Step 3 without
  the split assert, or without the rewritten product: the same out-of-resource error. Step 3
  without step 2: "assertion might not hold" on the rewritten product.
*/

// BEGIN SPEC
lemma WrapFacts(xlen: nat, v: int)
  requires ValidXlen(xlen)
  ensures 0 <= Wrap(xlen, v) < Pow2(xlen) && Wrap(xlen, v) % 4 == v % 4
// END SPEC
{
  reveal Wrap();
  XlenFacts(xlen);
  var m := Pow2(xlen);
  var q := v / m;
  assert v == q * m + v % m;
  // WHY: the verifier does not factor a product by itself; with 4 showing, q * m % 4 == 0 is linear.
  assert q * m == 4 * (q * (m / 4));
}

/* SKELETON · StepInv
  1. Facts every case needs, before the match: XlenFacts(xlen), and WrapFacts at s.pc + 4 (the
     next pc of Add and Addi, the fall-through of Beq, the return address of Jal and Jalr).  R3
  2. `match i`: one case per instruction. In each case Step unfolds to that instruction's arm. R4
  3. Wrap is opaque, so every other Wrap(xlen, e) term the arm produces is unknown until you
     call WrapFacts(xlen, e) with that same e: the branch or jump target, the value written.
                                                                                            R3, R4
  4. Alignment of a Beq or Jal target: WFInstr(i) gives off % 4 == 0, Inv gives pc % 4 == 0,
     and WrapFacts's second ensures carries the remainder through the wrap.
  5. Jalr has two paths. The aligned one needs the target to be a word (its alignment is the
     test the trap makes). The trap path sets pc := MTVEC, a word only because
     Pow2(xlen) > MTVEC: that is what step 1's XlenFacts call is for.
  6. x0 needs no step: Wr's arm for rd == 0 returns the register file itself, so slot 0 keeps
     its 0, and any other rd changes slot rd only. The written value must be a word, which is
     why step 3 covers it.                                                                     R5
  Checkpoints ("Related location" names the Inv conjunct; once the match is there, an error is
  reported at the line of the case it belongs to). The stub: four errors, "a postcondition
  could not be proved on this return path", on 0 <= s.pc, s.pc < Pow2(xlen), s.pc % 4 == 0 and
  the forall over the registers. Everything but the XlenFacts call: one error at the Jalr case,
  on s.pc < Pow2(xlen). The Add case left empty: one error there, on the forall over the
  registers. The Jal case left empty: three errors there, on the three pc conjuncts.
*/

// BEGIN SPEC
lemma StepInv(xlen: nat, s: State, i: Instr)
  requires ValidXlen(xlen) && Inv(xlen, s) && WFInstr(i)
  ensures Inv(xlen, Step(xlen, s, i))
// END SPEC
{
  XlenFacts(xlen);
  WrapFacts(xlen, s.pc + 4);
  match i
  case Add(rd, rs1, rs2) => WrapFacts(xlen, Rd(s.x, rs1) + Rd(s.x, rs2));
  case Addi(rd, rs1, imm) => WrapFacts(xlen, Rd(s.x, rs1) + imm);
  case Beq(rs1, rs2, off) => WrapFacts(xlen, s.pc + off);
  case Jal(rd, off) => WrapFacts(xlen, s.pc + off);
  case Jalr(rd, rs1, imm) => WrapFacts(xlen, Rd(s.x, rs1) + imm);
}

/* SKELETON · RunInv
  1. Follow Run's own case split. If n == 0 or s.pc is not in prog, Run returns s, and Inv
     of s is given: nothing to do on that path.
  2. Otherwise Run takes one Step and recurses. Call StepInv for that step (its WFInstr
     requires comes from the forall over prog), then RunInv on the next state with n - 1:
     the induction hypothesis. The frozen `decreases n` makes that call legal; W2 has the
     same shape.                                                                          R6, W2
  Checkpoints. The stub: five errors, "a postcondition could not be proved on this return
  path", on s.x[0] == 0, the three pc conjuncts and the forall over the registers. Step 2
  without the recursive call: five errors of the same kind, at the `if` line. Without the
  StepInv call: four errors "a precondition for this call could not be proved" at the
  recursive call (Inv of the next state).
*/

// BEGIN SPEC
lemma {:induction false} RunInv(xlen: nat, s: State, prog: map<int, Instr>, n: nat)
  requires ValidXlen(xlen) && Inv(xlen, s)
  requires forall a :: a in prog ==> WFInstr(prog[a])
  ensures Inv(xlen, Run(xlen, s, prog, n))
  decreases n
// END SPEC
{
  if n > 0 && s.pc in prog {
    StepInv(xlen, s, prog[s.pc]);
    RunInv(xlen, Step(xlen, s, prog[s.pc]), prog, n - 1);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. WrapFacts: reveal first (R1), then W1 with 4 in place of 8. StepInv: one WrapFacts call per
    Wrap term, case by case (R4). RunInv: the shape of W2.
H2. WrapFacts: reveal Wrap, call XlenFacts, name q := v / Pow2(xlen), and assert the split of v
    and the product with a literal 4 showing (R2). StepInv: XlenFacts and WrapFacts(xlen, s.pc + 4)
    first, then match i with WrapFacts at the target or the written value in each case. RunInv:
    if n > 0 && s.pc in prog { StepInv; the recursive call }.
H3. WrapFacts:  reveal Wrap(); XlenFacts(xlen); var m := Pow2(xlen); var q := v / m;
                assert v == q * m + v % m;  assert q * m == 4 * (q * (m / 4));
    StepInv:  XlenFacts(xlen); WrapFacts(xlen, s.pc + 4); match i
      case Add(rd, rs1, rs2) => WrapFacts(xlen, Rd(s.x, rs1) + Rd(s.x, rs2));
      case Beq(rs1, rs2, off) => WrapFacts(xlen, s.pc + off);   (Addi, Jal, Jalr: the same idea)
    RunInv:  if n > 0 && s.pc in prog { StepInv(xlen, s, prog[s.pc]);
               RunInv(xlen, Step(xlen, s, prog[s.pc]), prog, n - 1); }
*/
