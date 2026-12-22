/- Guide for E162 (A quadratic Lyapunov candidate).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`C` stands for "the rest of your goal": the step changes only the part shown inside `C (…)`. (Other guides
call it `P`; here `P` is the exercise's matrix.) A hypothesis `h` in an entry is only there to finish the
example; it shows what the goal became.
Part W: worked combinations on a matrix that is NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

open Matrix

namespace E162Guide

/-! # Part R · Reference entries -/

/-! ## From names and notation to a sum -/

/-! ### R1. Unfold a definition: `simp only [f]` · goal: `f x` → the body of `f` at `x` -/
def f (x : Fin 2 → ℝ) : ℝ := x ⬝ᵥ x
example (x : Fin 2 → ℝ) (C : ℝ → Prop) (h : C (x ⬝ᵥ x)) : C (f x) := by
  simp only [f]
  exact h

/-! ### R2. `dotProduct` · goal: `v ⬝ᵥ w` → `∑ i, v i * w i` -/
example {α : Type} [Mul α] [AddCommMonoid α] (v w : Fin 2 → α) (C : α → Prop)
    (h : C (∑ i, v i * w i)) : C (v ⬝ᵥ w) := by
  simp only [dotProduct]
  exact h

/-! ### R3. `Matrix.mulVec` · goal: `(M *ᵥ v) i` → the dot product of row `i` of `M` with `v` -/
example {α : Type} [NonUnitalNonAssocSemiring α] (M : Matrix (Fin 2) (Fin 2) α) (v : Fin 2 → α)
    (i : Fin 2) (C : α → Prop) (h : C ((fun j => M i j) ⬝ᵥ v)) : C ((M *ᵥ v) i) := by
  simp only [Matrix.mulVec]
  exact h

/-! ### R4. `Fin.sum_univ_two` · goal: a sum over `Fin 2` → two terms -/
example {β : Type} [AddCommMonoid β] (g : Fin 2 → β) (C : β → Prop) (h : C (g 0 + g 1)) :
    C (∑ i, g i) := by
  simp only [Fin.sum_univ_two]
  exact h

/-! ## Evaluating -/

/-! ### R5. Entry of a literal `!![a, b; c, d] i j`: `simp` (`Matrix.of_apply`, `Matrix.cons_val_…`) · goal -/
example {α : Type} (a b c d : α) (C : α → Prop) (h : C c) : C (!![a, b; c, d] 1 0) := by
  simp
  exact h

/-! ### R6. `ring` · closes an equation of polynomials that holds by multiplying out -/
example (a b : ℝ) : a * (a + b) + b * (a + b) = (a + b) ^ 2 := by
  ring

/-! # Part W · Worked combinations (not the exercise's matrix) -/

/-! ### W1. `x ⬝ᵥ (K *ᵥ x)` one step at a time: R2, R3, R2, R4, then R1 with R5, then R6
`K` is antisymmetric (`Kᵀ = -K`), and its form is zero at every `x`. Only the symmetric part of a matrix
counts in a quadratic form, which is why a Lyapunov matrix is taken symmetric. -/
def K : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
example (x : Fin 2 → ℝ) : x ⬝ᵥ (K *ᵥ x) = 0 := by
  simp only [dotProduct]
  simp only [Matrix.mulVec]
  simp only [dotProduct]
  simp only [Fin.sum_univ_two]
  simp [K]
  ring

/-! ### W2. Without `dotProduct` in the list, `simp` takes another route: `vecHead x` is `x 0` and
`vecHead (vecTail x)` is `x 1`. Unfold those two names to get back. -/
example (x : Fin 2 → ℝ) : x ⬝ᵥ (K *ᵥ x) = 0 := by
  simp [K]
  simp [vecHead, vecTail]
  ring

end E162Guide
