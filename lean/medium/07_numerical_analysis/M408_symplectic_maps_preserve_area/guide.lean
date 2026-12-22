/- Guide for M408 (Symplectic maps preserve area).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `k` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (another map, a scaling).
Assumed: Lean basics.
-/
import Mathlib

open Matrix MeasureTheory

namespace M408Guide

/-! # Part R · Reference entries -/

/-! ## Vectors, matrices, and their products -/

/-! ### R1. `ext x i` · goal `f = g` (vector-valued functions) → context gains `x i`, goal is one component -/
example (f g : (Fin 2 → ℝ) → Fin 2 → ℝ) (k : ∀ x i, f x i = g x i) : f = g := by
  ext x i
  exact k x i

/-! ### R2. Unfold a definition: `simp only [d]` · goal: the name `d` → its body; a `let` is inlined -/
def d (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let s := x 0 + x 1
  ![s, 2 * s]
example (x : Fin 2 → ℝ) (P : (Fin 2 → ℝ) → Prop) (k : P ![x 0 + x 1, 2 * (x 0 + x 1)]) : P (d x) := by
  simp only [d]
  exact k

/-! ### R3. Component of a literal `![a, b] 1` (`Matrix.cons_val_…`) · goal -/
example (a b : ℝ) (P : ℝ → Prop) (k : P b) : P (![a, b] 1) := by
  simp
  exact k

/-! ### R4. `Matrix.mulVec` · goal: a component of `M *ᵥ x` → row `i` of `M` dotted with `x` -/
example (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) (i : Fin 2) (P : ℝ → Prop)
    (k : P ((fun j => M i j) ⬝ᵥ x)) : P ((M *ᵥ x) i) := by
  simp only [Matrix.mulVec]
  exact k

/-! ### R5. `dotProduct` · goal: `v ⬝ᵥ w` → a sum of products -/
example (v w : Fin 2 → ℝ) (P : ℝ → Prop) (k : P (∑ i, v i * w i)) : P (v ⬝ᵥ w) := by
  simp only [dotProduct]
  exact k

/-! ### R6. `Fin.sum_univ_two` · goal: a sum over `Fin 2` → two terms -/
example (f : Fin 2 → ℝ) (P : ℝ → Prop) (k : P (f 0 + f 1)) : P (∑ i, f i) := by
  rw [Fin.sum_univ_two]
  exact k

/-! ### R7. `Matrix.det_fin_two_of` · goal: the determinant of a 2×2 literal → `a * d - b * c` -/
example (a b c d : ℝ) (P : ℝ → Prop) (k : P (a * d - b * c)) : P (!![a, b; c, d].det) := by
  rw [Matrix.det_fin_two_of]
  exact k

/-! ## Linear maps and area -/

/-! ### R8. `LinearMap.det_toLin'` · right to left: a matrix determinant → that of its linear map -/
example (M : Matrix (Fin 2) (Fin 2) ℝ) (P : ℝ → Prop) (k : P (LinearMap.det (Matrix.toLin' M))) :
    P M.det := by
  rw [← LinearMap.det_toLin' M]
  exact k

/-! ### R9. `Measure.addHaar_image_linearMap` · context gains: `f` multiplies area by `|det f|` -/
example (f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (S : Set (Fin 2 → ℝ)) (G : Prop)
    (k : volume (f '' S) = ENNReal.ofReal |LinearMap.det f| * volume S → G) : G := by
  have hf := Measure.addHaar_image_linearMap volume f S
  exact k hf

/-! ### R10. `toLin' M` as a function *is* `fun x => M *ᵥ x` · goal restated with `change`
The two sides are equal by unfolding, so `exact` accepts one where the other is expected. -/
example (M : Matrix (Fin 2) (Fin 2) ℝ) (P : ((Fin 2 → ℝ) → Fin 2 → ℝ) → Prop)
    (k : P (Matrix.toLin' M)) : P (fun x => M *ᵥ x) := by
  change P (Matrix.toLin' M)
  exact k

/-! ### R11. `rw [t.2.1]` · goal: rewrite with the middle equation of a conjunction `t` -/
example {α : Type} (a a' b b' c c' : α) (t : a = a' ∧ b = b' ∧ c = c') (P : α → Prop) (k : P b') :
    P b := by
  rw [t.2.1]
  exact k

/-! ### R12. `abs_one`, `ENNReal.ofReal_one`, `one_mul` · goal: the factor `ENNReal.ofReal |1|` goes away -/
example (a : ENNReal) (P : ENNReal → Prop) (k : P a) : P (ENNReal.ofReal |1| * a) := by
  rw [abs_one]
  rw [ENNReal.ofReal_one]
  rw [one_mul]
  exact k

/-! ## The strict inequality -/

/-! ### R13. `positivity` · closes `0 < e`; it finds `a ≠ 0` in the context and uses it for `a ^ 2` -/
example (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : 0 < a ^ 2 * b ^ 2 := by
  positivity

/-! ### R14. `abs_of_pos` · `0 < a → |a| = a` · goal: the absolute value goes away -/
example (a : ℝ) (ha : 0 < a) (P : ℝ → Prop) (k : P a) : P |a| := by
  rw [abs_of_pos ha]
  exact k

/-! ### R15. `ENNReal.one_lt_ofReal`, then `linarith` · goal: an inequality in `ENNReal` → one in `ℝ` -/
example (r : ℝ) (hr : 0 < r) : 1 < ENNReal.ofReal (1 + r) := by
  rw [ENNReal.one_lt_ofReal]
  linarith

/-! ### R16. `ENNReal.mul_lt_mul_left`, then `one_mul` · context: `1 < c` becomes `a < c * a` -/
example (a c : ENNReal) (h0 : a ≠ 0) (hfin : a ≠ ⊤) (h1 : 1 < c) : a < c * a := by
  have h2 := ENNReal.mul_lt_mul_left h0 hfin h1
  rw [one_mul] at h2
  exact h2

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A map given by formulas is a matrix: R1, then `simp` with R2–R6, then `ring` -/
def mix (a : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let s := x 0 + a * x 1
  ![s, a * s]
def mixMat (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, a; a, a ^ 2]
example (a : ℝ) : mix a = fun x => mixMat a *ᵥ x := by
  ext x i
  fin_cases i
  · simp [mix, mixMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [mix, mixMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-! Without R4–R6 in the list, `simp` stops at `vecHead x` and `vecHead (vecTail x)`, its names for
`x 0` and `x 1`. `ring` cannot match them with `x 0` and `x 1`; unfolding the names repairs it. -/
example (a : ℝ) (x : Fin 2 → ℝ) : mix a x 1 = (mixMat a *ᵥ x) 1 := by
  simp [mix, mixMat]
  simp [vecHead, vecTail]
  ring

/-! ### W2. A determinant with parameters: unfold, R7, `ring` -/
example (a : ℝ) : (mixMat a).det = 0 := by
  rw [mixMat]
  rw [Matrix.det_fin_two_of]
  ring

/-! ### W3. The scaling `(q, p) ↦ (2q, 3p)` multiplies area by 6: R9, R8 left to right, R7, `norm_num` -/
example (S : Set (Fin 2 → ℝ)) :
    volume (Matrix.toLin' !![2, 0; 0, 3] '' S) = ENNReal.ofReal 6 * volume S := by
  rw [Measure.addHaar_image_linearMap]
  rw [LinearMap.det_toLin']
  rw [Matrix.det_fin_two_of]
  norm_num

end M408Guide
