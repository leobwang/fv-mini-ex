/- H127 | 3-stage pipeline with forwarding refines the ISA | 45-75 min | computer architecture, pipeline, forwarding, data hazard, Burch-Dill flushing, invariant, Function.update, Function.iterate, Option, counterexample, milestones, mathlib [R37]
GOAL
  A tiny RISC machine (the ISA) executes one whole instruction per step, the one at `pc`, the program counter:
  `add`, `xor` or `addi`; no branches, no memory. Writes to register 0, called x0, are ignored, so it stays
  zero if it starts at zero, as in `reset`. A 3-stage pipeline does three things in each clock cycle, which is
  atomic: fetch an instruction into the latch `d`, read the operands of the one in `d` and move it to the latch
  `e`, and compute and write the result of the one in `e`. (A latch is a register between two stages; it can be
  empty.) A read in the same cycle as that write misses the new value, a data hazard, so the forwarding unit
  `fwd` takes it from the arithmetic unit. `flush p` is the ISA state that pipeline state `p` stands for:
  execute the instructions in `e` and `d`, fetch nothing. Prove (`f^[n]` is `f` applied `n` times):
  1. `inv_step`: after any cycle the operands in `e` are right (`Inv`). `commute`: from a state with right
     operands, one cycle is one ISA step. `refines`: hence `n` cycles are `n` ISA steps.
  2. `no_forward_bug`, `x0_guard_bug`: without forwarding, or if it forgets that writes to x0 are ignored,
     some program gives a wrong result, even when it starts from `reset`.
BANNED: bv_decide, grind, try?

GUIDE
  Entries R1–R23: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Logic.Function.Iterate

namespace H127

-- BEGIN SPEC
abbrev Word := BitVec 8
abbrev Reg := Fin 8

/-- Write `v` to register `rd`. A write to x0 (register 0) is ignored. -/
def wr (rf : Reg → Word) (rd : Reg) (v : Word) : Reg → Word :=
  if rd = 0 then rf else Function.update rf rd v

/-- `rd` is the destination register, `rs1` and `rs2` are the source registers. -/
inductive Instr where
  | add (rd rs1 rs2 : Reg)
  | xor (rd rs1 rs2 : Reg)
  | addi (rd rs1 : Reg) (imm : Word)

/-- Machine state: the program counter and the register file. -/
structure St where
  pc : Nat
  rf : Reg → Word

/-- Execute one instruction. -/
def exec (i : Instr) (s : St) : St :=
  match i with
  | .add rd rs1 rs2 => ⟨s.pc + 1, wr s.rf rd (s.rf rs1 + s.rf rs2)⟩
  | .xor rd rs1 rs2 => ⟨s.pc + 1, wr s.rf rd (s.rf rs1 ^^^ s.rf rs2)⟩
  | .addi rd rs1 imm => ⟨s.pc + 1, wr s.rf rd (s.rf rs1 + imm)⟩

/-- One step: fetch the instruction at `pc` and execute it. Past the end, the machine has halted. -/
def istep (prog : List Instr) (s : St) : St :=
  match prog[s.pc]? with
  | none => s
  | some i => exec i s
-- END SPEC

-- BEGIN SPEC
/-- The destination register. -/
def dst : Instr → Reg
  | .add rd _ _ => rd
  | .xor rd _ _ => rd
  | .addi rd _ _ => rd

/-- The first source register. -/
def src1 : Instr → Reg
  | .add _ rs1 _ => rs1
  | .xor _ rs1 _ => rs1
  | .addi _ rs1 _ => rs1

/-- The second source register. `addi` has none: the hardware reads x0, and `alu` ignores the value. -/
def src2 : Instr → Reg
  | .add _ _ rs2 => rs2
  | .xor _ _ rs2 => rs2
  | .addi _ _ _ => 0

/-- The arithmetic unit: the result of an instruction whose source registers hold `a` and `b`. -/
def alu : Instr → Word → Word → Word
  | .add _ _ _, a, b => a + b
  | .xor _ _ _, a, b => a ^^^ b
  | .addi _ _ imm, a, _ => a + imm

/-- The latch before the last stage: an instruction and the values read for its two source registers. -/
abbrev Latch := Option (Instr × Word × Word)

/-- Pipeline state: the pc of the next fetch, the register file, the latch `d` with the instruction
fetched in the last cycle, and the latch `e` with the instruction before it and its operands. -/
structure Pipe where
  pc : Nat
  rf : Reg → Word
  d : Option Instr
  e : Latch

/-- Write back: the register file after the last stage has computed and written the result. -/
def wb : Latch → (Reg → Word) → (Reg → Word)
  | none, rf => rf
  | some (j, a, b), rf => wr rf (dst j) (alu j a b)

/-- Read register `r` with forwarding: if the instruction in `e` is about to write `r`, take its result
from the arithmetic unit, and otherwise read the register file. A write to x0 is never forwarded. -/
def fwd : Latch → (Reg → Word) → Reg → Word
  | none, rf, r => rf r
  | some (j, a, b), rf, r => if dst j ≠ 0 ∧ dst j = r then alu j a b else rf r

/-- One clock cycle. All stages work on the old state `p`; `read` is the circuit that reads a register. -/
def pstep (read : Latch → (Reg → Word) → Reg → Word) (prog : List Instr) (p : Pipe) : Pipe where
  pc := match prog[p.pc]? with
    | none => p.pc
    | some _ => p.pc + 1
  rf := wb p.e p.rf
  d := prog[p.pc]?
  e := match p.d with
    | none => none
    | some i => some (i, read p.e p.rf (src1 i), read p.e p.rf (src2 i))

/-- The registers after executing the instruction in a latch as the ISA would, if there is one. -/
def complete : Option Instr → (Reg → Word) → (Reg → Word)
  | none, rf => rf
  | some i, rf => (exec i ⟨0, rf⟩).rf

/-- The ISA state that `p` stands for: complete the instruction in `e`, then the one in `d`, and fetch
nothing. The operands stored in `e` are not used (`Prod.fst` keeps only the instruction). -/
def flush (p : Pipe) : St := ⟨p.pc, complete p.d (complete (p.e.map Prod.fst) p.rf)⟩

/-- The invariant: the operands stored in `e` are the values of its source registers. -/
def Inv (p : Pipe) : Prop :=
  ∀ i a b, p.e = some (i, a, b) → a = p.rf (src1 i) ∧ b = p.rf (src2 i)
-- END SPEC

/- SKELETON · fwd_ok   (milestone 1: used by `inv_step`)
  Forwarding returns the value that the register will hold after the write-back.
  1. Two cases for the latch `e`. Empty: both sides are `rf r`:                      R1, rfl
  2. An instruction `j` with operands `a`, `b`: unfold all three definitions, and
     clean up (only to make the goal readable):                                      R2, R15
       ⊢ (if dst j ≠ 0 ∧ dst j = r then alu j a b else rf r) =
           (if dst j = 0 then rf else Function.update rf (dst j) (alu j a b)) r
  3. Case split on `dst j = 0`. If so, both sides are `rf r`:                        R3 → R4
  4. If not, case split on `dst j = r`:                                              R3
       equal: put `dst j` in place of `r`; the update is read where it was written:  R5 → R4 (R6)
       different: the update does not touch `r`. Mind the direction of the `≠`:      R4, R7
-/
-- MILESTONE (optional: change or delete)
theorem fwd_ok (e : Latch) (rf : Reg → Word) (r : Reg) : fwd e rf r = wb e rf r := by
  obtain _ | ⟨j, a, b⟩ := e
  · rfl
  · unfold fwd wb wr
    dsimp only
    by_cases h0 : dst j = 0
    · simp [h0]
    · by_cases hr : dst j = r
      · subst hr
        simp [h0]
      · -- WHY `Ne.symm`: `update_of_ne` wants (register read) ≠ (register written).
        simp [h0, hr, Function.update_of_ne (Ne.symm hr)]

/- SKELETON · inv_step
  Whatever state the cycle starts from, the operands it stores are right. Prove milestone 1 first.
  1. Take `p` apart, with two cases for `d`: empty, or an instruction `i`:           R8
  2. In both, introduce the variables of `Inv`; `h` says what the new `e` is:        R9
       `d` empty:  `h` says `none = some _`:                                         R10
       `d` has `i`:  `h` says which instruction and operands were stored:            R11
         Checkpoint: the goal is an `∧` of two equations. In the shape Lean prints, the
         new state is written out in full; up to computation the two sides of the first
         are  fwd e rf (src1 i)  and  wb e rf (src1 i)
  3. Both equations are milestone 1, for two different registers:                    R12
-/
-- BEGIN SPEC
theorem inv_step (prog : List Instr) (p : Pipe) : Inv (pstep fwd prog p) :=
-- END SPEC
  by
    obtain ⟨pc, rf, _ | i, e⟩ := p
    · intro j a b h
      contradiction
    · intro j a b h
      cases h
      exact ⟨fwd_ok e rf (src1 i), fwd_ok e rf (src2 i)⟩

/- SKELETON · exec_eq   (milestone 2: used by `wb_ok` and `commute`)
  The ISA's `exec` is the hardware's read, compute, write.
  1. One case per kind of instruction; each is a computation:                        R13
-/
-- MILESTONE (optional: change or delete)
theorem exec_eq (i : Instr) (pc : Nat) (rf : Reg → Word) :
    exec i ⟨pc, rf⟩ = ⟨pc + 1, wr rf (dst i) (alu i (rf (src1 i)) (rf (src2 i)))⟩ := by
  cases i <;> rfl

/- SKELETON · wb_ok   (milestone 3: used by `commute`)
  With right operands, the write-back does what the ISA does. This is where `Inv` is used.
  1. Take `p` apart, with two cases for `e`. Empty: a computation:                   R8, rfl
  2. An instruction `j` with operands `a`, `b`: apply `h` to them, and clean up the
     two equations:                                                                  R14 → R15
       ha : a = rf (src1 j)
       hb : b = rf (src2 j)
  3. Put the right sides in place of `a` and `b`:                                    R5 twice
  4. Evaluate both sides, with milestone 2 for `exec`. Name `Option.map` too:        R16
-/
-- MILESTONE (optional: change or delete)
theorem wb_ok (p : Pipe) (h : Inv p) : wb p.e p.rf = complete (p.e.map Prod.fst) p.rf := by
  obtain ⟨pc, rf, d, _ | ⟨j, a, b⟩⟩ := p
  · rfl
  · obtain ⟨ha, hb⟩ := h j a b rfl
    dsimp only at ha hb
    subst ha
    subst hb
    simp only [wb, complete, Option.map, exec_eq]

/- SKELETON · commute
  Prove milestones 2 and 3 first. Both sides execute three instructions in all: the ones in
  `e` and `d` of `p`, and the one at `p.pc`. `flush` completes at most two of them.
  1. The instruction that is in `e` after the cycle was in `d` before it:            have
       hd : (pstep fwd prog p).e.map Prod.fst = p.d
       proof: unfold `pstep`, two cases for `p.d`, both compute:                     R2, R17, rfl
  2. Unfold `flush` on both sides. Rewrite with `hd`, and with milestone 3 from
     right to left:                                                                  R2, R18
       Checkpoint: ⊢ { pc := (pstep fwd prog p).pc,
                       rf := complete (pstep fwd prog p).d (complete p.d (pstep fwd prog p).rf) } =
                     istep prog { pc := p.pc, rf := complete p.d (wb p.e p.rf) }
  3. Unfold `pstep` and `istep`, and clean up (only to make the goal readable). Now
     both sides look up `prog[p.pc]?`:                                               R2, R15
  4. Two cases for that expression. Past the end: a computation:                     R17, rfl
     An instruction `i`: evaluate both sides, with milestone 2 for `exec`:           R16
-/
-- BEGIN SPEC
theorem commute (prog : List Instr) (p : Pipe) (h : Inv p) :
    flush (pstep fwd prog p) = istep prog (flush p) :=
-- END SPEC
  by
    have hd : (pstep fwd prog p).e.map Prod.fst = p.d := by
      unfold pstep
      cases p.d <;> rfl
    unfold flush
    rw [hd, ← wb_ok p h]
    unfold pstep istep
    dsimp only
    cases prog[p.pc]? with
    | none => rfl
    | some i => simp only [complete, exec_eq]

/- SKELETON · refines
  1. Induct on `n`, for every start state `p`:                                       R19
  2. n = 0: a computation:                                                           rfl
  3. n + 1: peel off the first cycle on the left and the first step on the right:    R20 twice
       ⊢ flush ((pstep fwd prog)^[n] (pstep fwd prog p)) = (istep prog)^[n] (istep prog (flush p))
  4. Rewrite with `ih` at the state after the first cycle, which satisfies `Inv` by
     `inv_step`, and then with `commute`:                                            R18 twice
-/
-- BEGIN SPEC
theorem refines (prog : List Instr) (n : Nat) (p : Pipe) (h : Inv p) :
    flush ((pstep fwd prog)^[n] p) = (istep prog)^[n] (flush p) :=
-- END SPEC
  by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      rw [ih (pstep fwd prog p) (inv_step prog p), commute prog p h]

-- BEGIN SPEC
/-- The start state: all registers are zero and the pipeline is empty. -/
def reset : Pipe := ⟨0, fun _ => 0, none, none⟩

/-- No forwarding: always read the register file. -/
def noFwd : Latch → (Reg → Word) → Reg → Word
  | _, rf, r => rf r

/-- Forwarding that forgets that a write to x0 is ignored. -/
def fwdX0 : Latch → (Reg → Word) → Reg → Word
  | none, rf, r => rf r
  | some (j, a, b), rf, r => if dst j = r then alu j a b else rf r
-- END SPEC

/- SKELETON · no_forward_bug
  1. On paper: find a program of two instructions whose second one needs the result of the first, and
     the cycle in which the wrong value reaches the register file. The table at the top of
     cheatsheet.md shows what happens in which cycle.
  2. Give the program and the number of cycles, and assume that the states are equal: R21
       h : flush ((pstep noFwd prog)^[n] reset) = (istep prog)^[n] (flush reset)
  3. The states contain functions, so they cannot be compared by evaluation. Take the
     one register that is wrong out of both sides of `h`:                            R22
  4. That is an equation between two different 8-bit numbers:                        R23
-/
-- BEGIN SPEC
theorem no_forward_bug :
    ∃ prog n, flush ((pstep noFwd prog)^[n] reset) ≠ (istep prog)^[n] (flush reset) :=
-- END SPEC
  by
    refine ⟨[.addi 1 0 5, .add 2 1 1], 4, fun h => ?_⟩
    have h2 := congrArg (fun s => s.rf 2) h
    exact absurd h2 (by decide)

/- SKELETON · x0_guard_bug
  1. On paper: find a program of two instructions where the first one tries to write a nonzero value
     to x0 and the second one reads x0.
  2. Then as in `no_forward_bug`:                                                    R21, R22, R23
-/
-- BEGIN SPEC
theorem x0_guard_bug :
    ∃ prog n, flush ((pstep fwdX0 prog)^[n] reset) ≠ (istep prog)^[n] (flush reset) :=
-- END SPEC
  by
    refine ⟨[.addi 0 0 5, .add 1 0 0], 4, fun h => ?_⟩
    have h2 := congrArg (fun s => s.rf 1) h
    exact absurd h2 (by decide)

end H127

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Which register file does the instruction after `e` have to see? The one after the write-back, `wb e rf`.
    `fwd e rf r` is one entry of it, computed early: compare the `if` in `fwd` with the `if` in `wr`, and
    see why `fwd` needs `dst j ≠ 0`. For the bugs: the second instruction reads in cycle 3, works on the
    state before cycle 3, and writes in cycle 4. After 3 cycles `flush` still hides the wrong operand,
    because it does not use the operands stored in `e`.
H2. Milestone 1 is a case split on `dst j = 0` and then on `dst j = r` (R3–R7), and `inv_step` is milestone 1
    twice (R12). `commute` compares three instructions. The oldest is in `e`: milestone 3, the only use of
    `Inv`. The second is in `d`, and moves to `e`: the fact `hd`. The third is fetched: milestone 2.
    `refines` is an induction with `generalizing p`, because the state changes in the first cycle (R19).
    For the bugs, compare one register: `congrArg (fun s => s.rf _) h` (R22).
H3. Milestone 1, last case: give `simp` the facts `h0`, `hr` and `Function.update_of_ne (Ne.symm hr)` (R4, R7).
    `inv_step`, second case: after `cases h` (R11) the two parts are `fwd_ok e rf (src1 i)` and
    `fwd_ok e rf (src2 i)`. Milestone 3: `h j a b rfl` gives the two equations (R14). `commute`: the key line is
    `rw [hd, ← wb_ok p h]` (R18); after it, both sides differ only in how they treat the fetched instruction.
    `refines`, n + 1: the state after the first cycle is `pstep fwd prog p`, and `inv_step prog p` is the
    proof of `Inv` that `ih` asks for.
    `no_forward_bug`: `[.addi 1 0 5, .add 2 1 1]` with 4 cycles; the ISA puts 10 into register 2, the pipeline
    without forwarding 0. `x0_guard_bug`: start the program with `.addi 0 0 5`.
-/
