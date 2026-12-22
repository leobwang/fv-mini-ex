/- M208 | A countdown loop terminates and multiplies | 15-20 min | computer architecture, ISA semantics, loop invariant, termination, induction generalizing, BitVec, toNat, omega, ring, mathlib
GOAL
  A tiny RISC machine has 8 registers of 8-bit words and a program counter `pc`, the index of the next
  instruction. Writes to register 0 (x0) are ignored, so if it starts at zero it stays zero. One step is
  one whole instruction, and `run prog k s` is the state after `k` steps from state `s`.
  `loopProg` multiplies by repeated addition: while register 1 is not 0, add register 3 to register 2 and
  subtract 1 from register 1. Prove that, started at `pc` 0 with zero in register 0 and a number `n < 256`
  in register 1, it terminates: after some number `k` of steps `pc` is 4, just past the program, register 1
  is 0, `n * (register 3)` has been added to register 2 (mod 256, as `+` and `*` on 8-bit words are), and
  registers 0 and 3 are unchanged. (In `exec`, `^^^` is bitwise xor, and `Int.toNat` turns the integer
  branch target back into a `Nat`; a negative target would become 0.)
BANNED: bv_decide

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Data.BitVec
import Mathlib.Tactic.Ring

namespace M208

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
/-- `0xFF#8` is 255, which is -1 mod 256. The first instruction leaves the loop (0 + 4 = 4) when
register 1 is zero. The last one compares x0 with itself, so it always jumps back (3 - 3 = 0). -/
def loopProg : List Instr :=
  [.beq 1 0 4,         -- 0: if r1 = 0, go to 4
   .add 2 2 3,         -- 1: r2 := r2 + r3
   .addi 1 1 0xFF#8,   -- 2: r1 := r1 - 1
   .beq 0 0 (-3)]      -- 3: go to 0
-- END SPEC

/- SKELETON · loop_correct
  1. Induct on `n`, for every register file `rf` at once:                         R1
  2. n = 0: one step leaves the loop. Give the witness: refine ⟨1, ?_⟩
     Run that step with one `simp` that gets the four names `run, istep,
     loopProg, exec` and the facts `h0`, `h1`:                                    R2, R3, R4, R5
  3. n + 1: before touching `ih`, prove three facts with `have`:
       hne : rf 1 ≠ 0#8                          the loop is entered
         proof: rw [h1], intro h, then                                            R7 → R8 → R9
       dec : rf 1 + 0xFF#8 = BitVec.ofNat 8 n    adding 255 subtracts 1
         proof: rw [h1], then                                                     R10 → R8 → R9
       body : ∀ k, run loopProg (k + 4) ⟨0, rf⟩ =
           run loopProg k ⟨0, wr (wr rf 2 (rf 2 + rf 3)) 1 (BitVec.ofNat 8 n)⟩
         the four steps of one trip come off the front of the run
         proof: intro k, then one `simp` as in step 2, that gets the four
         names, `wr` and the facts `h0`, `hne`, `dec`:                            R2–R6
  4. Use `ih` at the register file on the right of `body`. Its two register
     facts close by `simp` with `wr` (the first also needs `h0`):                 R11, R6
  5. That gives `k` steps for the remaining n trips. One more trip in front:
     refine ⟨k + 4, ?_⟩, then rw [body]
  6. Read the registers: unfold `wr` in the fact from `ih`, then give that
     fact and `wr` to `simp`:                                                     R12, R6
     Checkpoint: four of the five claims are closed. Register 2 is left:
       ⊢ rf 2 + rf 3 + BitVec.ofNat 8 n * rf 3 = rf 2 + BitVec.ofNat 8 (n + 1) * rf 3
  7. Split `BitVec.ofNat 8 (n + 1)`, then finish the algebra:                     R13, R14
-/
-- BEGIN SPEC
theorem loop_correct (n : Nat) (hn : n < 256) (rf : Reg → Word)
    (h0 : rf 0 = 0) (h1 : rf 1 = BitVec.ofNat 8 n) :
    ∃ k, let s := run loopProg k ⟨0, rf⟩
      s.pc = 4 ∧ s.rf 0 = 0 ∧ s.rf 1 = 0 ∧
      s.rf 2 = rf 2 + BitVec.ofNat 8 n * rf 3 ∧ s.rf 3 = rf 3 :=
-- END SPEC
  by
    induction n generalizing rf with
    | zero =>
      refine ⟨1, ?_⟩
      simp [run, istep, loopProg, exec, h0, h1]
    | succ n ih =>
      -- WHY `0#8` and not `0`: `simp` writes the branch test as `rf 1 = 0#8`.
      have hne : rf 1 ≠ 0#8 := by
        rw [h1]
        intro h
        have h' := congrArg BitVec.toNat h
        simp at h'
        omega
      have dec : rf 1 + 0xFF#8 = BitVec.ofNat 8 n := by
        rw [h1]
        apply BitVec.eq_of_toNat_eq
        simp
        omega
      have body : ∀ k, run loopProg (k + 4) ⟨0, rf⟩ =
          run loopProg k ⟨0, wr (wr rf 2 (rf 2 + rf 3)) 1 (BitVec.ofNat 8 n)⟩ := by
        intro k
        simp [run, istep, loopProg, exec, wr, h0, hne, dec]
      obtain ⟨k, hk⟩ := ih (by omega) (wr (wr rf 2 (rf 2 + rf 3)) 1 (BitVec.ofNat 8 n))
        (by simp [wr, h0]) (by simp [wr])
      refine ⟨k + 4, ?_⟩
      rw [body]
      simp [wr] at hk
      simp [wr, hk]
      have hs : BitVec.ofNat 8 (n + 1) = BitVec.ofNat 8 n + 1 := BitVec.ofNat_add n 1
      rw [hs]
      ring

end M208

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Run the loop on paper for n = 0 and n = 2, and write down `pc` and registers 1, 2, 3 each time `pc`
    is 0. After one trip the machine is again at the start of the same loop, with a different register
    file and a smaller count. Which number is the induction on, and what must `ih` not fix (R1)?
H2. One trip is 4 steps, and leaving the loop takes 1. So the witness is 1 for n = 0, and `k + 4` when `ih`
    gives `k` (R11). `body` is a run of a concrete program: `simp` does it (R2–R6) once `hne` decides the
    first branch and `dec` names the new count. Both of those are facts about numbers: go to `toNat`
    (R7, R10), let `simp` write the `% 256` (R8), finish with `omega` (R9).
H3. `induction n generalizing rf with`. In the case n + 1:
    body: `intro k; simp [run, istep, loopProg, exec, wr, h0, hne, dec]`.
    `obtain ⟨k, hk⟩ := ih (by omega) (wr (wr rf 2 (rf 2 + rf 3)) 1 (BitVec.ofNat 8 n)) (by simp [wr, h0])
    (by simp [wr])`, then `refine ⟨k + 4, ?_⟩`, `rw [body]`, `simp [wr] at hk`, `simp [wr, hk]`.
    Register 2: `have hs : BitVec.ofNat 8 (n + 1) = BitVec.ofNat 8 n + 1 := BitVec.ofNat_add n 1`,
    then `rw [hs]` and `ring`.
-/
