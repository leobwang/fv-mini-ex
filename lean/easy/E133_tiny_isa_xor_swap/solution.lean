/- E133 | Running the tiny ISA: XOR swap and aliasing | 3 min | ISA semantics, symbolic execution, Function.update, BitVec xor, simp, mathlib
GOAL
  A tiny RISC machine has 8 registers holding 8-bit words, a program (a list of instructions) and a
  program counter `pc`, the index of the next instruction. Register 0, called x0, is always zero in
  hardware, so writes to it are ignored. `run prog n s` is the state after `n` steps from state `s`.
  With `^^^` the bitwise exclusive or, `swapProg a b` is `a := a ^^^ b; b := a ^^^ b; a := a ^^^ b`.
  Prove that it swaps two different registers `a`, `b` (neither is x0) and changes no other
  register, and that when both names are the same register (aliasing), it erases the value to 0.
BANNED: bv_decide

GUIDE
  Entries R1–R10: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Logic.Function.Basic

namespace E133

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
  | beq (rs1 rs2 : Reg) (off : Int)

/-- Machine state: the program counter and the register file. -/
structure St where
  pc : Nat
  rf : Reg → Word

/-- Execute one instruction. A taken branch adds `off` to the pc of the branch itself. -/
def exec (i : Instr) (s : St) : St :=
  match i with
  | .add rd rs1 rs2 => ⟨s.pc + 1, wr s.rf rd (s.rf rs1 + s.rf rs2)⟩
  | .xor rd rs1 rs2 => ⟨s.pc + 1, wr s.rf rd (s.rf rs1 ^^^ s.rf rs2)⟩
  | .addi rd rs1 imm => ⟨s.pc + 1, wr s.rf rd (s.rf rs1 + imm)⟩
  | .beq rs1 rs2 off =>
    if s.rf rs1 = s.rf rs2 then ⟨((s.pc : Int) + off).toNat, s.rf⟩ else ⟨s.pc + 1, s.rf⟩

/-- One step: fetch the instruction at `pc` and execute it. Past the end, the machine has halted. -/
def istep (prog : List Instr) (s : St) : St :=
  match prog[s.pc]? with
  | none => s
  | some i => exec i s

/-- `n` steps. -/
def run (prog : List Instr) : Nat → St → St
  | 0, s => s
  | n + 1, s => run prog n (istep prog s)
-- END SPEC

-- BEGIN SPEC
def swapProg (a b : Reg) : List Instr := [.xor a a b, .xor b a b, .xor a a b]
-- END SPEC

/- SKELETON · xor_swap
  1. Prove the xor fact once, BEFORE splitting, so every goal gets it:      have
       cancel : ∀ x y : Word, x ^^^ y ^^^ y = x        proof: intro x y, R7 → R8 → R9
  2. Split the four claims:                                                 refine ⟨?_, ?_, ?_, ?_⟩
  3. In each goal, run the program with one `simp [...]` that gets
       the names `run, istep, swapProg, exec`                              R1, R2, R3
       for a register read, also `wr` and the facts `ha`, `hb`             R4
       and which registers differ: `hab` in both directions                R5, R6
     The pc goal closes. The last goal (every other register) closes after
     `intro r hra hrb` when `simp` also gets `hra`, `hrb`. Left over:
       register a:  rf a ^^^ rf b ^^^ (rf a ^^^ rf b ^^^ rf b) = rf b
       register b:  rf a ^^^ rf b ^^^ rf b = rf a
  4. Register b: use the fact:                                              rw [cancel]
     Register a: use it, swap the two operands, use it again:               rw [cancel], R10, rw [cancel]
-/
-- BEGIN SPEC
theorem xor_swap (rf : Reg → Word) (a b : Reg) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (run (swapProg a b) 3 ⟨0, rf⟩).pc = 3 ∧
    (run (swapProg a b) 3 ⟨0, rf⟩).rf a = rf b ∧
    (run (swapProg a b) 3 ⟨0, rf⟩).rf b = rf a ∧
    ∀ r, r ≠ a → r ≠ b → (run (swapProg a b) 3 ⟨0, rf⟩).rf r = rf r :=
-- END SPEC
  by
    have cancel : ∀ x y : Word, x ^^^ y ^^^ y = x := by
      intro x y
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [run, istep, swapProg, exec]
    · simp [run, istep, swapProg, exec, wr, ha, hb, hab, hab.symm]
      rw [cancel, BitVec.xor_comm (rf a) (rf b), cancel]
    · simp [run, istep, swapProg, exec, wr, ha, hb, hab.symm]
      rw [cancel]
    · intro r hra hrb
      simp [run, istep, swapProg, exec, wr, ha, hb, hra, hrb]

/- SKELETON · xor_swap_alias
  1. Run the program with the four names, as before:                        R1, R2, R3
     The first instruction is now `a := a ^^^ a`, which `simp` turns into 0 (R8):
       wr (wr (wr rf a 0#8) a 0#8) a (0#8) a = 0#8
  2. Read the register back. `simp` needs `wr` and `ha`:                    R4, R5
     Steps 1 and 2 also work as a single `simp`.
-/
-- BEGIN SPEC
theorem xor_swap_alias (rf : Reg → Word) (a : Reg) (ha : a ≠ 0) :
    (run (swapProg a a) 3 ⟨0, rf⟩).rf a = 0 :=
-- END SPEC
  by simp [run, istep, swapProg, exec, wr, ha]

end E133

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Run the three instructions on paper, writing x, y for the values in `a`, `b` at the start. Which
    fact about `^^^` makes the second instruction leave x in `b`? What does the first one do if `a`
    and `b` are the same register?
H2. The program and the step count are concrete, so `simp` can run the machine once it may unfold
    `run`, `istep`, `swapProg`, `exec` (R1–R3). To read a register it also needs `wr` and the facts
    that decide each comparison of register numbers (R4–R6). What is left is about `^^^` (R7–R10).
H3. The fact: `intro x y; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]`.
    The run: `simp [run, istep, swapProg, exec, wr, ha, hb, hab, hab.symm]`.
    Register a, after that: `rw [cancel, BitVec.xor_comm (rf a) (rf b), cancel]`.
-/
