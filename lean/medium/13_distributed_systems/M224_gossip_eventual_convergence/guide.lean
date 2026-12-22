/- Guide for M224 (Fair gossip makes CRDT replicas converge).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (prices, water tanks, workers).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace M224Guide

/-- Toy trace: `x t` is a number at time `t`, and every step doubles it. -/
def Doubling (x : ℕ → ℕ) : Prop := ∀ t, x (t + 1) = 2 * x t

/-- Toy trace: `best t` is the lowest price seen before day `t`; day `t` brings the price `offer t`. -/
def BestPrice (best offer : ℕ → ℤ) : Prop := ∀ t, best (t + 1) = best t ⊓ offer t

/-- Toy trace: `x t i` is the water level of tank `i` at time `t`. Step `t` sets tank `k t` to the level
of tank `m t`; the other tanks keep theirs. -/
def Levelling (x : ℕ → Fin 4 → ℕ) (k m : ℕ → Fin 4) : Prop :=
  ∀ t, x (t + 1) = Function.update (x t) (k t) (x t (m t))

/-! # Part R · Reference entries -/

/-! ## Time: induction from a starting point, and one step of a trace -/

/-! ### R1. `induction t, hst using Nat.le_induction with …` · goal list: start at `s`, then one step
`hst : s ≤ t` says where the induction starts. `=> ?_` leaves a case open for later; you can also write
its proof right after the `=>` (W1). -/
example (Q : ℕ → Prop) (s t : ℕ) (hst : s ≤ t) (h₀ : Q s) (h₁ : ∀ t, s ≤ t → Q t → Q (t + 1)) :
    Q t := by
  induction t, hst using Nat.le_induction with
    | base => ?_
    | succ t hst ih => ?_
  exact h₀
  exact h₁ t hst ih

/-! ### R2. `exact le_rfl` · closes `a ≤ a` -/
example {α : Type} [Preorder α] (a : α) : a ≤ a := by
  exact le_rfl

/-! ### R3. `rw [hx t]` with `hx : ∀ t, x (t + 1) = …` · goal: the state at `t + 1` → the step's result
It also works when the `∀` is hidden in a definition, here `Doubling`. -/
example (x : ℕ → ℕ) (hx : Doubling x) (t : ℕ) (P : ℕ → Prop) (h : P (2 * x t)) : P (x (t + 1)) := by
  rw [hx t]
  exact h

/-! ## `Function.update f a v`: the function `f`, except that `a` now has the value `v` -/

/-! ### R4. `rw [Function.update_apply]` · goal: the updated function at `i` → an `if` -/
example {α : Type} (f : Fin 4 → α) (a i : Fin 4) (v : α) (P : α → Prop)
    (h : P (if i = a then v else f i)) : P (Function.update f a v i) := by
  rw [Function.update_apply]
  exact h

/-! ### R5. `split_ifs with hi` · goal list: one goal per branch; context gains the condition `hi` -/
example {α : Type} (A : Prop) [Decidable A] (u v : α) (P : α → Prop) (h₁ : A → P u)
    (h₂ : ¬A → P v) : P (if A then u else v) := by
  split_ifs with hi
  · exact h₁ hi
  · exact h₂ hi

/-! ## Below a merge -/

/-! ### R6. `apply le_sup_of_le_left` / `le_sup_of_le_right` · goal: `a ≤ b ⊔ c` → `a ≤ b` / `a ≤ c`
In one step: `exact le_sup_of_le_left h` with `h : a ≤ b`. -/
example {α : Type} [SemilatticeSup α] (a b c : α) (h : a ≤ b) : a ≤ b ⊔ c := by
  apply le_sup_of_le_left
  exact h

example {α : Type} [SemilatticeSup α] (a b c : α) (h : a ≤ c) : a ≤ b ⊔ c := by
  apply le_sup_of_le_right
  exact h

/-! ## A fact about all indices at every time -/

/-! ### R7. `induction t generalizing i with …` · goal list; `ih` holds for every `i` -/
example (Q : ℕ → Fin 4 → Prop) (h₀ : ∀ i, Q 0 i) (h₁ : ∀ t, (∀ i, Q t i) → ∀ i, Q (t + 1) i)
    (t : ℕ) (i : Fin 4) : Q t i := by
  induction t generalizing i with
    | zero => ?_
    | succ t ih => ?_
  exact h₀ i
  exact h₁ t ih i

/-! ## The join of finitely many values, `Finset.univ.sup f`, and a merge as the smaller side -/

/-! ### R8. `Finset.le_sup (Finset.mem_univ i)` · a proof of `f i ≤ Finset.univ.sup f` · closes the goal
`Finset.univ` is the set of all elements of a finite type; `Finset.mem_univ i` says `i` is one of them. -/
example {ι α : Type} [Fintype ι] [SemilatticeSup α] [OrderBot α] (f : ι → α) (i : ι) :
    f i ≤ Finset.univ.sup f := by
  exact Finset.le_sup (Finset.mem_univ i)

/-! ### R9. `apply sup_le` · goal `a ⊔ b ≤ c` → two goals, `a ≤ c` and `b ≤ c` -/
example {α : Type} [SemilatticeSup α] (a b c : α) (h₁ : a ≤ c) (h₂ : b ≤ c) : a ⊔ b ≤ c := by
  apply sup_le
  · exact h₁
  · exact h₂

/-! ## Cases, witnesses, and one function for many witnesses -/

/-! ### R10. `by_cases hA : A` · goal list: the same goal twice, once with `A` and once with `¬A` -/
example (A G : Prop) (h₁ : A → G) (h₂ : ¬A → G) : G := by
  by_cases hA : A
  · exact h₁ hA
  · exact h₂ hA

/-! ### R11. `obtain ⟨t, ht⟩ := e` with `e : ∃ t, Q t` · context gains the witness `t` and `ht : Q t` -/
example (Q : ℕ → Prop) (G : Prop) (e : ∃ t, Q t) (h : ∀ t, Q t → G) : G := by
  obtain ⟨t, ht⟩ := e
  exact h t ht

/-! ### R12. `rw [Function.update_self]` · goal: the updated function at `a` itself → the new value -/
example {α : Type} (f : Fin 4 → α) (a : Fin 4) (v : α) (P : α → Prop) (h : P v) :
    P (Function.update f a v a) := by
  rw [Function.update_self]
  exact h

/-! ### R13. `choose τ hτ using e` with `e : ∀ i, ∃ t, D i t` · context: `e` → a function `τ` with
`hτ : ∀ i, D i (τ i)` -/
example {ι : Type} (D : ι → ℕ → Prop) (G : Prop) (e : ∀ i, ∃ t, D i t)
    (h : ∀ τ : ι → ℕ, (∀ i, D i (τ i)) → G) : G := by
  choose τ hτ using e
  exact h τ hτ

/-! ### R14. `intro t ht` on `∀ t ≥ T, …` · context gains `t` and `ht : t ≥ T`
`t ≥ T` is the same as `T ≤ t`, so `ht` can be used as either. -/
example (Q : ℕ → Prop) (T : ℕ) (h : ∀ t, T ≤ t → Q t) : ∀ t ≥ T, Q t := by
  intro t ht
  exact h t ht

/-! ## Combining inequalities -/

/-! ### R15. `apply le_antisymm` · goal `a = b` → two goals, `a ≤ b` and `b ≤ a` -/
example {α : Type} [PartialOrder α] (a b : α) (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by
  apply le_antisymm
  · exact h₁
  · exact h₂

/-! ### R16. `apply Finset.sup_le` · goal: `Finset.univ.sup f ≤ c` → every `f b` is `≤ c` -/
example {ι α : Type} [Fintype ι] [SemilatticeSup α] [OrderBot α] (f : ι → α) (c : α)
    (h : ∀ b, f b ≤ c) : Finset.univ.sup f ≤ c := by
  apply Finset.sup_le
  intro b hb
  exact h b

/-! ### R17. `exact le_trans h₁ h₂` with `h₁ : a ≤ b`, `h₂ : b ≤ c` · closes `a ≤ c` -/
example {α : Type} [Preorder α] (a b c : α) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  exact le_trans h₁ h₂

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The best price never goes up: R1, R2, R3
A fact about two times `s ≤ t`. `inf_le_of_left_le` plays the part of R6 for `⊓`, the smaller of two. -/
example (best offer : ℕ → ℤ) (hb : BestPrice best offer) (s t : ℕ) (hst : s ≤ t) :
    best t ≤ best s := by
  induction t, hst using Nat.le_induction with
    | base => exact le_rfl
    | succ t hst ih => ?_
  rw [hb t]
  exact inf_le_of_left_le ih

/-! ### W2. Copying levels between tanks never exceeds the highest first level: R7, R3 → R4 → R5
The new level of tank `k t` comes from another tank, `m t`, so `ih` must hold for every tank. -/
example (x : ℕ → Fin 4 → ℕ) (k m : ℕ → Fin 4) (hx : Levelling x k m) (h₀ : ∀ i, x 0 i ≤ 9)
    (t : ℕ) (i : Fin 4) : x t i ≤ 9 := by
  induction t generalizing i with
    | zero => exact h₀ i
    | succ t ih => ?_
  rw [hx t]
  rw [Function.update_apply]
  split_ifs with hi
  · exact ih (m t)
  · exact ih i

/-! ### W3. One deadline for all workers: R13, R14, R8, R17
Each worker finishes at some time and stays finished. By the latest of these times, all are finished. -/
example {ι : Type} [Fintype ι] (Done : ι → ℕ → Prop) (hdone : ∀ i, ∃ t, Done i t)
    (hstay : ∀ i s t, s ≤ t → Done i s → Done i t) : ∃ T, ∀ t ≥ T, ∀ i, Done i t := by
  choose τ hτ using hdone
  refine ⟨Finset.univ.sup τ, ?_⟩
  intro t ht i
  have hle : τ i ≤ t := le_trans (Finset.le_sup (Finset.mem_univ i)) ht
  exact hstay i (τ i) t hle (hτ i)

/-! ### W4. If one value is above all the others, it is the join: R15, R16, R8 -/
example {ι : Type} [Fintype ι] (f : ι → ℕ) (k : ι) (hk : ∀ i, f i ≤ f k) :
    Finset.univ.sup f = f k := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    exact hk i
  · exact Finset.le_sup (Finset.mem_univ k)

end M224Guide
