/- Guide for E184 (A yaw rotation lies in SO(3)).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on matrices that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

open Matrix

namespace E184Guide

/-! # Part R · Reference entries -/

/-! ## Membership → equations -/

/-! ### R1. `Matrix.mem_specialOrthogonalGroup_iff` · goal: membership in SO(3) → a conjunction -/
example (A : Matrix (Fin 3) (Fin 3) ℝ) (h : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ A.det = 1) :
    A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  exact h

/-! ### R2. `Matrix.mem_orthogonalGroup_iff'` · goal: membership in O(3) → an equation
Without the prime, the lemma gives `A * Aᵀ = 1` instead. -/
example (A : Matrix (Fin 3) (Fin 3) ℝ) (h : Aᵀ * A = 1) : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  exact h

/-! ## Matrix equation → entries -/

/-! ### R3. `ext i j` (lemma `Matrix.ext`) · goal `M = N` → context gains `i j`, goal is one entry -/
example {α : Type} (M N : Matrix (Fin 3) (Fin 3) α) (h : ∀ i j, M i j = N i j) : M = N := by
  ext i j
  exact h i j

/-! ### R4. `fin_cases i` · context loses `i : Fin 3`; goal → one goal per value of `i`
`(fun i => i) ⟨0, ⋯⟩` is how Lean prints the index `0`. -/
example (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i
  exacts [h0, h1, h2]

/-! ## Evaluating one entry -/

/-! ### R5. Unfold a definition: `simp only [D]` · goal: `D a` → the body of `D` at `a` -/
def D (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![a, 0, 0; 0, 1, 0; 0, 0, 1]
example (a : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ → Prop) (h : P !![a, 0, 0; 0, 1, 0; 0, 0, 1]) :
    P (D a) := by
  simp only [D]
  exact h

/-! ### R6. `Matrix.mul_apply` · goal: entry of a product → a sum over the middle index -/
example {α : Type} [Mul α] [AddCommMonoid α] (M N : Matrix (Fin 3) (Fin 3) α) (i k : Fin 3)
    (P : α → Prop) (h : P (∑ j, M i j * N j k)) : P ((M * N) i k) := by
  rw [Matrix.mul_apply]
  exact h

/-! ### R7. `Fin.sum_univ_three` · goal: a sum over `Fin 3` → three terms -/
example {β : Type} [AddCommMonoid β] (f : Fin 3 → β) (P : β → Prop) (h : P (f 0 + f 1 + f 2)) :
    P (∑ i, f i) := by
  rw [Fin.sum_univ_three]
  exact h

/-! ### R8. `Matrix.transpose_apply` · goal: entry `(i, j)` of `Mᵀ` → entry `(j, i)` of `M` -/
example {α : Type} (M : Matrix (Fin 3) (Fin 3) α) (i j : Fin 3) (P : α → Prop) (h : P (M j i)) :
    P (Mᵀ i j) := by
  rw [Matrix.transpose_apply]
  exact h

/-! ### R9. Entry of a literal `!![…] i j`: `simp` (`Matrix.of_apply`, `Matrix.cons_val_…`) · goal -/
example {α : Type} (a b c d e f g h' k : α) (P : α → Prop) (h : P f) :
    P (!![a, b, c; d, e, f; g, h', k] 1 2) := by
  simp
  exact h

/-! ### R10. `Matrix.one_apply_eq`, `Matrix.one_apply_ne` · goal: entries of the identity `1` -/
example (P : ℝ → Prop) (h1 : P 1) (h0 : P 0) :
    P ((1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2) ∧ P ((1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2) := by
  simp
  exact ⟨h1, h0⟩

/-! ## Determinant and trigonometry -/

/-! ### R11. `Matrix.det_fin_three` · goal: a 3×3 determinant → six signed products of entries -/
example (A : Matrix (Fin 3) (Fin 3) ℝ) (P : ℝ → Prop)
    (h : P (A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2
      + A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0)) : P A.det := by
  rw [Matrix.det_fin_three]
  exact h

/-! ### R12. `linarith [Real.sin_sq_add_cos_sq x]` · closes a goal that follows from `sin² + cos² = 1`
The lemma is `Real.sin x ^ 2 + Real.cos x ^ 2 = 1`. `linarith` matches `s * s` with `s ^ 2` by itself. -/
example (x : ℝ) : 1 - Real.sin x * Real.sin x = Real.cos x * Real.cos x := by
  linarith [Real.sin_sq_add_cos_sq x]

/-! # Part W · Worked combinations (not the exercise's matrix) -/

/-! ### W1. One entry of a product `Aᵀ * A`, one step at a time: R6, R7, R8, then R5 with R9 -/
def A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 2, 0; 0, 1, 0; 0, 0, 1]
example : (Aᵀ * A) 0 1 = 2 := by
  rw [Matrix.mul_apply]
  rw [Fin.sum_univ_three]
  simp only [Matrix.transpose_apply]
  simp [A]

/-! ### W2. The mirror `F`, which flips z, is orthogonal but not a rotation: its determinant is `-1`.
So the second half of R1's conjunction is a real condition. -/
def F : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, -1]
example : F ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [F, Matrix.mul_apply, Fin.sum_univ_three]

example : F.det = -1 := by
  simp [F, Matrix.det_fin_three]

end E184Guide
