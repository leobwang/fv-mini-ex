/- Guide for M391 (Interval reachability over-approximates a monotone system).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. `G` is a
goal that the step leaves alone. A hypothesis `h` or `g` is only there to finish the example.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

open Matrix

namespace M391Guide

/-- The guide's own property with a hidden `∀`: larger inputs give smaller outputs. -/
def Flips (g : ℝ → ℝ) : Prop := ∀ a b, a ≤ b → g b ≤ g a

/-- The guide's own iterate: apply `g`, then add `d`, `k` times, starting at `a`. -/
def trail (g : ℝ → ℝ) (d : ℝ) (k : ℕ) (a : ℝ) : ℝ := (fun y => g y + d)^[k] a

/-- The guide's own vector function. -/
def shift {ι : Type} (v b : ι → ℝ) : ι → ℝ := v + b

/-! # Part R · Reference entries -/

/-! ## Opening `∀` and `≤` -/

/-! ### R1. `intro` through a definition · goal `Flips g` → its variables and hypotheses in the context -/
example (g : ℝ → ℝ) (h : ∀ a b, a ≤ b → g b ≤ g a) : Flips g := by
  intro a b hab
  exact h a b hab

/-! ### R2. `intro i` on `v ≤ v'` · goal: `≤` between vectors → `≤` at one entry `i` -/
example {ι : Type} (v v' : ι → ℝ) (h : ∀ i, v i ≤ v' i) : v ≤ v' := by
  intro i
  exact h i

/-! ### R3. `hv j` for `hv : v ≤ v'` · context gains the inequality at entry `j` -/
example {ι : Type} (v v' : ι → ℝ) (hv : v ≤ v') (j : ι) (G : Prop) (g : v j ≤ v' j → G) : G := by
  have hj : v j ≤ v' j := hv j
  exact g hj

/-! ## Induction over an iterate -/

/-! ### R4. `induction k with` · goal → a goal for `0` and a goal for `k + 1` that has `ih`
Usually you write each proof after its `=>` (W1). Here `?_` postpones both, so that you see two goals. -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) (k : ℕ) : P k := by
  induction k with
    | zero => ?_
    | succ k ih => ?_
  · exact h0
  · exact hs k ih

/-! ### R5. `Function.iterate_succ_apply'` · goal: `g^[k + 1] a` → `g (g^[k] a)`, the last step outside -/
example {α : Type} (g : α → α) (k : ℕ) (a : α) (P : α → Prop) (h : P (g (g^[k] a))) :
    P (g^[k + 1] a) := by
  rw [Function.iterate_succ_apply']
  exact h

/-! ### R6. The same lemma as a term, for a named iterate · context gains the step equation
`exact` and `have … := …` see through the name `trail`; `rw` does not. -/
example (g : ℝ → ℝ) (d a : ℝ) (k : ℕ) (G : Prop)
    (h : trail g d (k + 1) a = g (trail g d k a) + d → G) : G := by
  have hs : trail g d (k + 1) a = g (trail g d k a) + d := Function.iterate_succ_apply' _ _ _
  exact h hs

example (g : ℝ → ℝ) (d a : ℝ) (h : 0 ≤ a) : 0 ≤ trail g d 0 a := by
  exact h

/-! ### R7. `rw [hs]` with `hs : ∀ k, …` · goal: `s (k + 1)` → the right side of the equation -/
example (s : ℕ → ℝ) (g : ℝ → ℝ) (hs : ∀ k, s (k + 1) = g (s k)) (k : ℕ) (P : ℝ → Prop)
    (h : P (g (s k))) : P (s (k + 1)) := by
  rw [hs]
  exact h

/-! ### R8. `⟨_, _⟩`, `.1`, `.2` · closes `A ∧ B`; takes the halves of a hypothesis `A ∧ B` -/
example (A B : Prop) (Q : ℕ → Prop) (h : A ∧ B) (hq : ∀ k, Q k ∧ A) (k : ℕ) : Q k ∧ B := by
  exact ⟨(hq k).1, h.2⟩

/-! ### R9. Use a property with a hidden `∀`: `hg _ _ hab` · closes the goal -/
example (g : ℝ → ℝ) (hg : Flips g) (a b : ℝ) (hab : a ≤ b) : g b ≤ g a := by
  exact hg _ _ hab

/-! ## One entry of a matrix-vector product -/

/-! ### R10. `simp only [f, Pi.add_apply]` · goal: entry `i` of a named sum of vectors → a sum of numbers -/
example {ι : Type} (v b : ι → ℝ) (i : ι) (P : ℝ → Prop) (h : P (v i + b i)) : P (shift v b i) := by
  simp only [shift]
  simp only [Pi.add_apply]
  exact h

/-! ### R11. `mulVec`, `dotProduct` · goal: entry `i` of `M *ᵥ v` → a sum of products -/
example {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (v : Fin q → ℝ) (i : Fin p) (P : ℝ → Prop)
    (h : P (∑ j, M i j * v j)) : P ((M *ᵥ v) i) := by
  simp only [mulVec]
  simp only [dotProduct]
  exact h

/-! ## Comparing sums -/

/-! ### R12. `add_le_add` · goal `a + b ≤ c + d` → two goals -/
example (a b c d : ℝ) (h₁ : a ≤ c) (h₂ : b ≤ d) : a + b ≤ c + d := by
  refine add_le_add ?_ ?_
  · exact h₁
  · exact h₂

/-! ### R13. `Finset.sum_le_sum` · goal: `≤` between two sums → `≤` between their terms -/
example {ι : Type} [Fintype ι] (s t : ι → ℝ) (h : ∀ j, s j ≤ t j) : ∑ j, s j ≤ ∑ j, t j := by
  refine Finset.sum_le_sum fun j _ => ?_
  exact h j

/-! ### R14. `mul_le_mul_of_nonneg_left` · closes `a * b ≤ a * c` from `b ≤ c` and `0 ≤ a` -/
example (a b c : ℝ) (hbc : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c := by
  exact mul_le_mul_of_nonneg_left hbc ha

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A fact about every step of an iterate: R4, R6, `rw`, then one use of the step's property -/
example (g : ℝ → ℝ) (d a : ℝ) (hd : 0 ≤ d) (ha : 0 ≤ a) (hg : ∀ y, 0 ≤ y → 0 ≤ g y) (k : ℕ) :
    0 ≤ trail g d k a := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    have hs : trail g d (k + 1) a = g (trail g d k a) + d := Function.iterate_succ_apply' _ _ _
    rw [hs]
    exact add_nonneg (hg _ ih) hd

/-- The case `k + 1` of W1 on its own. -/
example (g : ℝ → ℝ) (d a : ℝ) (hd : 0 ≤ d) (hg : ∀ y, 0 ≤ y → 0 ≤ g y) (k : ℕ)
    (ih : 0 ≤ trail g d k a) : 0 ≤ trail g d (k + 1) a := by
  have hs : trail g d (k + 1) a = g (trail g d k a) + d := Function.iterate_succ_apply' _ _ _
  rw [hs]
  exact add_nonneg (hg _ ih) hd

/-! ### W2. Two dot products with a common right vector: R11, R13, then R3
Here the common factor is on the right, so the last lemma ends in `_right`. -/
example {q : ℕ} (v v' c : Fin q → ℝ) (hv : v ≤ v') (hc : ∀ j, 0 ≤ c j) : v ⬝ᵥ c ≤ v' ⬝ᵥ c := by
  simp only [dotProduct]
  refine Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_right (hv j) (hc j)

end M391Guide
