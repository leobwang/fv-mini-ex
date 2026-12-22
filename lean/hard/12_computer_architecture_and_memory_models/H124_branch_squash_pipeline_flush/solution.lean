/- H124 | Burch-Dill flushing for a 2-stage pipeline with branch squash | 30-45 min | computer architecture, pipeline, branch squash, Burch-Dill flushing, stuttering refinement, invariant, match, split, induction generalizing, omega, milestones, mathlib
GOAL
  A tiny RISC machine (the ISA) executes one whole instruction per step; `pc`, the program counter, is the
  index of the next one. A 2-stage pipeline overlaps the work: in one clock cycle it executes the
  instruction fetched in the last cycle, which waits in a register called the latch, and fetches the next
  one. It always fetches the instruction right after the latched one, betting that a branch is not taken. If
  a latched branch is taken (`redirect`), the bet was wrong: the cycle fetches nothing (a squash) and jumps.
  `flush p` is the ISA state that pipeline state `p` stands for: finish the latched instruction, fetch
  nothing. The ISA has only `add`, `xor`, `addi` and `beq` (branch if equal); register 0 is always zero.
  A cycle is atomic, memory is not modeled, and past the end of the program both machines halt. Prove:
  1. `inv_step`: every cycle ends in a state that satisfies the invariant `Inv`: a latched instruction is the
     program's instruction at its own pc `q`, and the next fetch is at `q + 1`.
  2. `commute`: from a state `p` with `Inv`, a cycle of the pipeline is `k p` steps of the ISA, where `k p` is
     0 for a squash, else 1.
  3. `progress`: the cycle after a squash is not a squash.
  4. `refines`: from an empty latch, `n` cycles are `m` ISA steps for some `m` with `m ≤ n ≤ 2 * m`:
     squashes cannot pile up. (Once the program has ended, a cycle still counts as an ISA step,
     and that step changes nothing.)
BANNED: bv_decide, grind, try?

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Logic.Function.Basic

namespace H124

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
/-- Pipeline state: the pc of the next fetch, the register file, and the latch. The latch holds the
instruction fetched in the last cycle together with its own pc, or `none` after a squash or a halt. -/
structure Pipe where
  pc : Nat
  rf : Reg → Word
  latch : Option (Nat × Instr)

/-- `some t` if the latch holds a taken branch with target `t`, and `none` otherwise. -/
def redirect : Option (Nat × Instr) → (Reg → Word) → Option Nat
  | some (q, .beq rs1 rs2 off), rf => if rf rs1 = rf rs2 then some ((q : Int) + off).toNat else none
  | _, _ => none

/-- Write back: the register file after executing the latched instruction, if there is one. -/
def wb : Option (Nat × Instr) → (Reg → Word) → (Reg → Word)
  | some (q, i), rf => (exec i ⟨q, rf⟩).rf
  | none, rf => rf

/-- Fetch the instruction at `pc` into the latch. Past the end there is nothing to fetch. -/
def fetch (prog : List Instr) (pc : Nat) (rf : Reg → Word) : Pipe :=
  match prog[pc]? with
  | some i => ⟨pc + 1, rf, some (pc, i)⟩
  | none => ⟨pc, rf, none⟩

/-- One clock cycle. Taken branch: go to the target and fetch nothing (squash). Otherwise: write back the
latched instruction and fetch the next one. -/
def pstep (prog : List Instr) (p : Pipe) : Pipe :=
  match redirect p.latch p.rf with
  | some t => ⟨t, p.rf, none⟩
  | none => fetch prog p.pc (wb p.latch p.rf)

/-- `n` cycles. -/
def prun (prog : List Instr) : Nat → Pipe → Pipe
  | 0, p => p
  | n + 1, p => prun prog n (pstep prog p)

/-- The ISA state that `p` stands for: complete the latched instruction, and fetch nothing. -/
def flush (p : Pipe) : St :=
  match p.latch with
  | some (q, i) => exec i ⟨q, p.rf⟩
  | none => ⟨p.pc, p.rf⟩

/-- The number of ISA steps that the next cycle amounts to: 0 for a squash, 1 otherwise. -/
def k (p : Pipe) : Nat :=
  match redirect p.latch p.rf with
  | some _ => 0
  | none => 1

/-- The invariant: a latched instruction is the program's instruction at its own pc `q`, and the next
fetch is at `q + 1` (the bet that a branch is not taken). -/
def Inv (prog : List Instr) (p : Pipe) : Prop :=
  ∀ q i, p.latch = some (q, i) → prog[q]? = some i ∧ p.pc = q + 1
-- END SPEC

/- SKELETON · inv_step
  Whatever state the cycle starts from, it ends in one that satisfies `Inv`.
  1. Unfold `pstep`, then split its `match`: squash, or fetch:                       R1, R2
       squash:  ⊢ Inv prog { pc := t✝, rf := p.rf, latch := none }
       fetch:   ⊢ Inv prog (fetch prog p.pc (wb p.latch p.rf))
  2. Squash: introduce the variables of `Inv`. The latch is empty, so the hypothesis
     says `none = some _`:                                                           R3 → R4
  3. Fetch: unfold and split `fetch` in the same way:                                R1, R2
       an instruction was fetched; name it `j`, and the equation `hj`:               R2
         hj : prog[p.pc]? = some j
       introduce the variables; the hypothesis says which `q` and `i` are latched:   R3 → R5
       ⊢ prog[p.pc]? = some j ∧ { … }.pc = p.pc + 1        `hj`, and a computation
       nothing was fetched: as in step 2:                                            R3 → R4
-/
-- BEGIN SPEC
theorem inv_step (prog : List Instr) (p : Pipe) : Inv prog (pstep prog p) :=
-- END SPEC
  by
    unfold pstep
    split
    · intro q i hq
      contradiction
    · unfold fetch
      split
      · rename_i j hj
        intro q i hq
        cases hq
        exact ⟨hj, rfl⟩
      · intro q i hq
        contradiction

/- SKELETON · redirect_some   (milestone 1: used by `commute`, squash case)
  If the branch is taken, flushing gives the target and unchanged registers.
  1. Take `p` apart: an empty latch, or an instruction `i` with its pc `q`:          R6
  2. Empty latch: `hr` says `none = some t`:                                         R4
  3. Instruction: only `beq` can redirect. One case for it, one for all others:      R7
       the others: `hr` says `none = some t` again:                                  R4
       `beq a b off`: evaluate `redirect` in `hr`, take `hr` apart, then evaluate
       the goal with the two parts:                                                  R8 → R9 → R10
       Checkpoint (after R8):  hr : rf a = rf b ∧ (↑q + off).toNat = t
-/
-- MILESTONE (optional: change or delete)
theorem redirect_some (p : Pipe) (t : Nat) (hr : redirect p.latch p.rf = some t) :
    flush p = ⟨t, p.rf⟩ := by
  obtain ⟨pc, rf, _ | ⟨q, i⟩⟩ := p
  · contradiction
  · cases i with
    | beq a b off =>
      simp [redirect] at hr
      obtain ⟨hab, ht⟩ := hr
      simp [flush, exec, hab, ht]
    | _ => contradiction

/- SKELETON · redirect_none   (milestone 2: used by `commute`, fetch case)
  If no branch is taken, flushing gives the pc of the next fetch. This is where `Inv` is used.
  1. Take `p` apart as in milestone 1. Empty latch: a computation:                   R6, rfl
  2. Instruction `i` with pc `q`: apply `h` to them. Its second part says that the
     fetch pc is `q + 1`; put that in place of `pc` everywhere:                      R11
       ⊢ flush { pc := q + 1, rf := rf, latch := some (q, i) } = …
  3. One case for `beq`, one for all others:                                         R7
       the others: both sides compute to the same state:                             rfl
       `beq a b off`: evaluate `redirect` in `hr`, then the goal with it:            R8 → R10
       Checkpoint (after R8):  hr : ¬rf a = rf b
-/
-- MILESTONE (optional: change or delete)
theorem redirect_none (prog : List Instr) (p : Pipe) (h : Inv prog p)
    (hr : redirect p.latch p.rf = none) : flush p = ⟨p.pc, wb p.latch p.rf⟩ := by
  obtain ⟨pc, rf, _ | ⟨q, i⟩⟩ := p
  · rfl
  · obtain ⟨_, rfl⟩ := h q i rfl
    cases i with
    | beq a b off =>
      simp [redirect] at hr
      simp [flush, wb, exec, hr]
    | _ => rfl

/- SKELETON · flush_fetch   (milestone 3: used by `commute`, fetch case)
  Fetching and then flushing is one step of the ISA.
  1. Unfold `fetch` and `istep`. Both are a `match` on `prog[pc]?`, but the second
     one is written `prog[{ pc := pc, rf := rf }.pc]?`:                              R1
  2. Case split on `prog[pc]?`. Use `cases`, which finds both; `split` (R2) decides
     only the first. Both cases compute:                                             R12, rfl
-/
-- MILESTONE (optional: change or delete)
theorem flush_fetch (prog : List Instr) (pc : Nat) (rf : Reg → Word) :
    flush (fetch prog pc rf) = istep prog ⟨pc, rf⟩ := by
  unfold fetch istep
  cases prog[pc]? <;> rfl

/- SKELETON · commute
  Prove milestones 1, 2 and 3 first.
  1. Unfold `pstep` and `k`. Both are a `match` on `redirect p.latch p.rf`, so one
     `split` decides both. Name the target `t` and the equation `ht`:                R1, R2
       squash:  ht : redirect p.latch p.rf = some t
                ⊢ flush { pc := t, rf := p.rf, latch := none } = run prog 0 (flush p)
       fetch:   ht : redirect p.latch p.rf = none
                ⊢ flush (fetch prog p.pc (wb p.latch p.rf)) = run prog 1 (flush p)
  2. Squash: rewrite `flush p` with milestone 1; the rest is a computation:          R13, rfl
  3. Fetch: rewrite with milestone 3 on the left and milestone 2 on the right; the
     rest is a computation:                                                          R13 twice, rfl
       Checkpoint: ⊢ istep prog S = run prog 1 S
                   with S = { pc := p.pc, rf := wb p.latch p.rf }
-/
-- BEGIN SPEC
theorem commute (prog : List Instr) (p : Pipe) (h : Inv prog p) :
    flush (pstep prog p) = run prog (k p) (flush p) :=
-- END SPEC
  by
    unfold pstep k
    split
    · rename_i t ht
      rw [redirect_some p t ht]
      rfl
    · rename_i ht
      rw [flush_fetch, redirect_none prog p h ht]
      rfl

/- SKELETON · progress
  The cycle after a squash is not a squash: the latch is empty.
  1. Unfold `k` in `h` only, and split its `match`:                                  R14
       squash:  ht : redirect p.latch p.rf = some t, h : 0 = 0
       fetch:   h : 1 = 0, which is impossible:                                      R4
  2. Squash: unfold `pstep` in the goal and put `ht` into its `match`; the rest is a
     computation:                                                                    R1, R15, rfl
-/
-- BEGIN SPEC
theorem progress (prog : List Instr) (p : Pipe) (h : k p = 0) : k (pstep prog p) = 1 :=
-- END SPEC
  by
    unfold k at h
    split at h
    · rename_i t ht
      unfold pstep
      rw [ht]
      rfl
    · contradiction

/- SKELETON · sim   (milestone 4: used by `refines`)
  `refines` for any start state with `Inv`. The bound `n ≤ 2 * m` alone fails when the first cycle is a
  squash, so it is replaced by one that counts the next cycle too.
  1. Before the induction, prove that `k` is 0 or 1 (unfold, split, one side each):  R1, R2, R16
       hk : ∀ p : Pipe, k p = 0 ∨ k p = 1
  2. Induct on `n`, for every start state `p`:                                       R17
  3. n = 0: no cycles, no ISA steps. The bound needs `hk p`:                         R20
  4. n + 1: use `ih` at the state after the first cycle, `pstep prog p`. It
     satisfies `Inv` by `inv_step`. Take the result apart:                           R18
       h1 : m ≤ n
       h2 : n + k (pstep prog p) ≤ 2 * m + 1
       h3 : flush (prun prog n (pstep prog p)) = run prog m (flush (pstep prog p))
     Replace the last `flush (pstep prog p)` in h3 with `commute`:                   R13
  5. Two cases for `hk p`:                                                           R19
       k p = 0:  the same `m` works. The bound needs `progress`:                     R15, R20
       k p = 1:  one more ISA step, so `m + 1`:                                      R15, R20
       Checkpoint, with `h0 : k p = 1` put into h3:
         h3 : flush (prun prog n (pstep prog p)) = run prog m (run prog 1 (flush p))
     In both cases h3 then proves the last part, up to computation.
-/
-- MILESTONE (optional: change or delete)
theorem sim (prog : List Instr) (n : Nat) (p : Pipe) (h : Inv prog p) :
    ∃ m, m ≤ n ∧ n + k p ≤ 2 * m + 1 ∧
      flush (prun prog n p) = run prog m (flush p) := by
  have hk : ∀ p : Pipe, k p = 0 ∨ k p = 1 := by
    intro p
    unfold k
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  induction n generalizing p with
  | zero =>
    have h0 := hk p
    exact ⟨0, by omega, by omega, rfl⟩
  | succ n ih =>
    obtain ⟨m, h1, h2, h3⟩ := ih (pstep prog p) (inv_step prog p)
    rw [commute prog p h] at h3
    rcases hk p with h0 | h0
    · -- WHY `progress`: a squash uses a cycle but no ISA step, so the next cycle must make up for it.
      have h4 := progress prog p h0
      rw [h0] at h3
      exact ⟨m, by omega, by omega, h3⟩
    · rw [h0] at h3
      exact ⟨m + 1, by omega, by omega, h3⟩

/- SKELETON · refines
  Prove milestone 4 first. Let P be the start state, `⟨pc₀, rf, none⟩ : Pipe`.
  1. `have h0 : Inv prog P`: the latch is empty, so nothing is claimed:              R3 → R4
  2. Apply milestone 4 to P and take the result apart:                               R18
       h2 : n + k P ≤ 2 * m + 1
  3. `k P` is 1, by computation. With that, h2 is the bound:                         R20
-/
-- BEGIN SPEC
theorem refines (prog : List Instr) (n pc₀ : Nat) (rf : Reg → Word) :
    ∃ m, m ≤ n ∧ n ≤ 2 * m ∧
      flush (prun prog n ⟨pc₀, rf, none⟩) = run prog m ⟨pc₀, rf⟩ :=
-- END SPEC
  by
    have h0 : Inv prog ⟨pc₀, rf, none⟩ := by
      intro q i hq
      contradiction
    obtain ⟨m, h1, h2, h3⟩ := sim prog n ⟨pc₀, rf, none⟩ h0
    have h4 : k ⟨pc₀, rf, none⟩ = 1 := rfl
    exact ⟨m, h1, by omega, h3⟩

end H124

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Run one cycle on paper in three situations: an empty latch, an `add` in the latch, a taken `beq` in the
    latch. Write down `flush` before and after. In the third the two are equal: `flush` already took the
    branch, and the cycle only catches up. For `refines`: how many squashes can `n` cycles contain, if the
    cycle after a squash never squashes? What goes wrong for `n = 1` if the first cycle is a squash?
H2. `commute` splits on `redirect p.latch p.rf` once, for both sides (R1, R2). Milestones 1 and 2 say what
    `flush p` is in the two cases, and milestone 3 turns the fetch into `istep` (R13). `Inv` is needed in
    milestone 2 only (R11). `refines` is not inductive as stated, because after the first cycle the latch is
    not empty. Prove `sim` instead (R17–R20): it holds for every state with `Inv`, and its bound
    `n + k p ≤ 2 * m + 1` survives a squash because of `progress`.
H3. `inv_step`, after a fetch: `rename_i j hj; intro q i hq; cases hq; exact ⟨hj, rfl⟩`.
    Milestone 1: `obtain ⟨pc, rf, _ | ⟨q, i⟩⟩ := p`; for `beq`: `simp [redirect] at hr`,
    `obtain ⟨hab, ht⟩ := hr`, `simp [flush, exec, hab, ht]`. Milestone 2: `obtain ⟨_, rfl⟩ := h q i rfl`;
    for `beq`: `simp [redirect] at hr`, `simp [flush, wb, exec, hr]`.
    `commute`, fetch: `rw [flush_fetch, redirect_none prog p h ht]; rfl`.
    `sim`, n + 1: `obtain ⟨m, h1, h2, h3⟩ := ih (pstep prog p) (inv_step prog p)`,
    `rw [commute prog p h] at h3`, `rcases hk p with h0 | h0`. If `h0 : k p = 0`:
    `have h4 := progress prog p h0`, `rw [h0] at h3`, `exact ⟨m, by omega, by omega, h3⟩`.
-/
