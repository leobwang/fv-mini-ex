/- Guide for E140 (A distance-vector round is never worse than a neighbour's offer).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
R1, W1 and W2 use the shop prices below, NOT the exercise's network.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

namespace E140Guide

/-- The lowest of `m` prices; `⊤` (infinity) is the price of an item that is sold out. -/
noncomputable def lowest {m : ℕ} (price : Fin m → ℕ∞) : ℕ∞ := Finset.univ.inf price

/-- The lowest price after a fee of 1 per item. A closed shop sells nothing. -/
noncomputable def toPay {m : ℕ} (closed : Prop) [Decidable closed] (price : Fin m → ℕ∞) : ℕ∞ :=
  if closed then ⊤ else Finset.univ.inf (fun i => price i + 1)

/-! # Part R · Reference entries -/

/-! ### R1. `unfold lowest` · goal: a defined name applied to its arguments → its body -/
example {m : ℕ} (price : Fin m → ℕ∞) (P : ℕ∞ → Prop) (h : P (Finset.univ.inf price)) :
    P (lowest price) := by
  unfold lowest
  exact h

/-! ### R2. `rw [if_neg hq]` · goal: `if q then a else b` → `b`, given `hq : ¬q` -/
example {α : Type} (q : Prop) [Decidable q] (a b : α) (hq : ¬q) (P : α → Prop) (h : P b) :
    P (if q then a else b) := by
  rw [if_neg hq]
  exact h

/-! ### R3. `apply Finset.inf_le` · goal: `s.inf f ≤ f b` → `b ∈ s` -/
example {α β : Type} [SemilatticeInf α] [OrderTop α] (s : Finset β) (f : β → α) (b : β)
    (h : b ∈ s) : s.inf f ≤ f b := by
  apply Finset.inf_le
  exact h

/-! ### R4. `exact Finset.mem_univ b` · closes `b ∈ Finset.univ` -/
example {β : Type} [Fintype β] (b : β) : b ∈ (Finset.univ : Finset β) := by
  exact Finset.mem_univ b

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. In an open shop you pay at most the price of any item, plus the fee: R1, R2, R3, R4 -/
example {m : ℕ} (closed : Prop) [Decidable closed] (price : Fin m → ℕ∞) (ho : ¬closed)
    (i : Fin m) : toPay closed price ≤ price i + 1 := by
  unfold toPay
  rw [if_neg ho]
  apply Finset.inf_le
  exact Finset.mem_univ i

/-! ### W2. `decide` computes a `noncomputable` minimum when every value is concrete -/
example : lowest ![5, 2, ⊤] = 2 := by
  decide

example : toPay False ![5, 2, ⊤] = 3 := by
  decide

end E140Guide
