/- M207 | x0 stays zero on every run | 10-15 min | computer architecture, ISA semantics, induction generalizing, split, cases, Function.update, mathlib
GOAL
  A tiny RISC machine has 8 registers holding 8-bit words, a program (a list of instructions) and a
  program counter `pc`, the index of the next instruction. Register 0, called x0, is hardwired to zero:
  a write to it is ignored. A step executes one whole instruction, and `run prog n s` is the state after
  `n` steps from state `s`. The instruction set is only `add`, `xor` (bitwise exclusive or, written `^^^`),
  `addi` (add a constant) and `beq` (branch if equal). Prove that running `m + n` steps is running `m`
  steps and then `n` more, and that if x0 holds 0 at the start, it holds 0 after any number of steps of
  any program, branches included.
BANNED: bv_decide, grind, try?

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Logic.Function.Basic

namespace M207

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

/- SKELETON · run_add
  1. Induct on `m`, the steps that run first, for every start state `s`:    R1
  2. Case 0: drop the `0 +`:                                                R2
       ⊢ run prog n s = run prog n (run prog 0 s)
     Zero steps change nothing:                                             R3
  3. Case k + 1: move the `+ 1` to the end of the sum:                      R4
       ⊢ run prog (k + n + 1) s = run prog n (run prog (k + 1) s)
     Take the first step on the left, then on the right:                    R3 twice
       ⊢ run prog (k + n) (istep prog s) = run prog n (run prog k (istep prog s))
  4. This is the induction hypothesis at the state `istep prog s`:          R5
-/
-- BEGIN SPEC
theorem run_add (prog : List Instr) (m n : Nat) (s : St) :
    run prog (m + n) s = run prog n (run prog m s) :=
-- END SPEC
  by
    induction m generalizing s with
    | zero => rw [Nat.zero_add, run]
    | succ k ih => rw [Nat.add_right_comm, run, run, ih]

/- SKELETON · run_x0
  1. First prove that a write never changes what a read of x0 returns:      have
       hwr : ∀ (rf : Reg → Word) (rd : Reg) (v : Word), wr rf rd v 0 = rf 0
     Introduce the three variables, unfold `wr`, then split its `if`:       intro, R6, R7
       `rd = 0`: the write is ignored:                                      rfl
       `hrd : ¬rd = 0`: register 0 is not the one written:                  R8
  2. Then prove that one step never changes x0:                             have
       hstep : ∀ s : St, (istep prog s).rf 0 = s.rf 0
     Introduce the state, unfold `istep`, then split its `match`:           intro, R6, R9
       halted (`none`): the state is the same:                              rfl
       an instruction `i`: one goal per kind, then execute it:              R10, R11
         `add`, `xor`, `addi`: a read of x0 after a write:                  rw [hwr]
         `beq`: split its `if`; neither branch changes the registers:       R7, rfl
  3. Induct on `n`, for every start state `s`:                              R1
       0 steps: unfold `run`; the goal is `h`:                              R3
       k + 1 steps: unfold `run`:                                           R3
         ⊢ (run prog k (istep prog s)).rf 0 = 0
       Apply `ih` at `istep prog s`. It needs `(istep prog s).rf 0 = 0`,
       which follows from `hstep s` and `h`:                                R12, R13
-/
-- BEGIN SPEC
theorem run_x0 (prog : List Instr) (n : Nat) (s : St) (h : s.rf 0 = 0) :
    (run prog n s).rf 0 = 0 :=
-- END SPEC
  by
    have hwr : ∀ (rf : Reg → Word) (rd : Reg) (v : Word), wr rf rd v 0 = rf 0 := by
      intro rf rd v
      unfold wr
      split
      · rfl
      · rename_i hrd
        rw [Function.update_of_ne (Ne.symm hrd)]
    have hstep : ∀ s : St, (istep prog s).rf 0 = s.rf 0 := by
      intro s
      unfold istep
      split
      · rfl
      · rename_i i hi
        cases i with
        | add | xor | addi => simp only [exec]; rw [hwr]
        | beq => simp only [exec]; split <;> rfl
    -- WHY: `generalizing s` carries `h` along, so `ih` asks for `s.rf 0 = 0` at the state it is used on.
    induction n generalizing s with
    | zero => rw [run]; exact h
    | succ k ih => rw [run]; exact ih _ ((hstep s).trans h)

end M207

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `run` takes its first step and then recurses from a new state. So an induction hypothesis about the
    state `s` alone is useless: it must hold for every state (R1). For x0, ask what one step can do to
    register 0. Which instructions write a register at all, and what does `wr` do when that is x0?
H2. run_add: induct on `m`, not `n`. R4 makes the left side start with `… + 1`, so that `run` can unfold
    (R3); then the hypothesis fits (R5). run_x0: prove the fact about `wr` (R6–R8), use it for the fact
    about one `istep` (R6, R9–R11, and R7 for `beq`), and only then induct on `n` (R1, R3, R12, R13).
H3. run_add, case k + 1: `rw [Nat.add_right_comm, run, run, ih]`.
    hwr, case `hrd : ¬rd = 0`: `rw [Function.update_of_ne (Ne.symm hrd)]`.
    hstep, after `unfold istep; split`: in the second goal `rename_i i hi; cases i`, then
    `simp only [exec]` in each case. run_x0, case k + 1: `rw [run]; exact ih _ ((hstep s).trans h)`.
-/
