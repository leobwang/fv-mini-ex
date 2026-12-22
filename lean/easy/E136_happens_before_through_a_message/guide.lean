/- Guide for E136 (Happens-before through a message).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use the guide's own objects below, NOT the exercise's `Exec`, `Step`, `HB` and `X₁`:
a road network `Roads` whose field `ferry` lists ferry crossings, the one-move relation `Move`
(drive one block along a street, or take a ferry), its chains `Reach`, and the network `R₀`.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics up to E033, in particular `structure`, `inductive`, `apply` and `exact`.
-/
import Mathlib

namespace E136Guide

/-- A position: street `s` (one of three) and block `b` along it. -/
abbrev Pos := Fin 3 × ℕ

/-- A road network: `ferry q = some p` means a ferry runs from `p` to `q`; `none` means no ferry
arrives at `q`. -/
structure Roads where
  ferry : Pos → Option Pos

/-- One move: drive one block along street `s`, or take a ferry. The ferry's premise is named `hf`. -/
inductive Move (R : Roads) : Pos → Pos → Prop
  | drive (s : Fin 3) (b : ℕ) : Move R (s, b) (s, b + 1)
  | sail (p q : Pos) (hf : R.ferry q = some p) : Move R p q

/-- `Reach R p q`: a chain of one or more moves leads from `p` to `q`. -/
def Reach (R : Roads) : Pos → Pos → Prop := Relation.TransGen (Move R)

/-- One ferry, from street 2 block 4 to street 0 block 1. -/
def R₀ : Roads where
  ferry q := if q = (0, 1) then some (2, 4) else none

/-! # Part R · Reference entries -/

/-! ## Chains of steps: `Relation.TransGen` -/

/-! ### R1. `unfold Reach` · goal: the name `Reach R` → its body `Relation.TransGen (Move R)` -/
example (R : Roads) (p q : Pos) (h : Relation.TransGen (Move R) p q) : Reach R p q := by
  unfold Reach
  exact h

/-! ### R2. `apply Relation.TransGen.single` · goal: a chain of one step → that step
`Relation.TransGen.single : r a b → Relation.TransGen r a b`. -/
example {α : Type} (r : α → α → Prop) (a b : α) (hab : r a b) : Relation.TransGen r a b := by
  apply Relation.TransGen.single
  exact hab

/-! ### R3. `apply Relation.TransGen.head (b := m)` · goal list: a chain `a → c` → the first step
`a → m` and the rest of the chain `m → c`
`Relation.TransGen.head : r a b → Relation.TransGen r b c → Relation.TransGen r a c` (Mathlib).
The middle point `m` is not in the goal, so name it: `(b := m)`. -/
example {α : Type} (r : α → α → Prop) (a m c : α) (ham : r a m) (hmc : Relation.TransGen r m c) :
    Relation.TransGen r a c := by
  apply Relation.TransGen.head (b := m)
  exact ham
  exact hmc

/-! ## One step: the constructors of an inductive relation -/

/-! ### R4. `exact Move.drive s b` · closes `Move R (s, b) (s, b + 1)`
With numbers: `Move.drive 2 4 : Move R (2, 4) (2, 4 + 1)`, and Lean accepts it for the goal
`Move R (2, 4) (2, 5)` because `4 + 1` computes to `5`. -/
example (R : Roads) : Move R (2, 4) (2, 5) := by
  exact Move.drive 2 4

/-! ### R5. `apply Move.sail` · goal: `Move R p q` → the premise `R.ferry q = some p`
`apply` fills `p` and `q` from the goal; what is left is the constructor's named premise `hf`. -/
example (R : Roads) (p q : Pos) (h : R.ferry q = some p) : Move R p q := by
  apply Move.sail
  exact h

/-! ### R6. `simp [R₀]` · closes `R₀.ferry (0, 1) = some (2, 4)`
`R₀` unfolds to its fields, `R₀.ferry (0, 1)` becomes `if (0, 1) = (0, 1) then … else …`, and `simp`
takes the true branch. `rfl` and `decide` also work here. -/
example : R₀.ferry (0, 1) = some (2, 4) := by
  simp [R₀]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Drive, ferry, drive: (2, 3) → (2, 4) → (0, 1) → (0, 2)
R1, then R3 with R4 for the first step, R3 again with R5 → R6 for the ferry, and R2 → R4 last. -/
example : Reach R₀ (2, 3) (0, 2) := by
  unfold Reach
  apply Relation.TransGen.head (b := (2, 4))
  · exact Move.drive 2 3
  apply Relation.TransGen.head (b := (0, 1))
  · apply Move.sail
    simp [R₀]
  apply Relation.TransGen.single
  exact Move.drive 0 1

/-! ### W2. The same chain as one term
`.head s rest` puts step `s` in front of chain `rest`; each step fixes the next point, so no
`(b := …)` is needed. -/
example : Reach R₀ (2, 3) (0, 2) := by
  exact .head (Move.drive 2 3) (.head (Move.sail _ _ (by simp [R₀])) (.single (Move.drive 0 1)))

end E136Guide
