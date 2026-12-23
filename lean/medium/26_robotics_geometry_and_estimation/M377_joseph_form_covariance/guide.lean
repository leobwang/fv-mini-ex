/- Guide for M377 (Joseph-form covariance: always PSD, and the short form at the optimal gain).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`C` stands for "the rest of your goal": the step changes only the part shown inside `C (…)` (the
exercise uses `P` for a covariance). In entries that add or change a hypothesis, `G` is the whole goal and
`g` only finishes the example. A hypothesis `h` is there for the same reason: it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

open Matrix

namespace M377Guide

/-! # Part R · Reference entries -/

/-! ## Positive semidefinite matrices -/

/-! ### R1. `PosSemidef.mul_mul_conjTranspose_same` · context gains: `B * M * Bᴴ` is PSD -/
example {p q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (hM : M.PosSemidef)
    (G : Prop) (g : (B * M * Bᴴ).PosSemidef → G) : G := by
  have h := hM.mul_mul_conjTranspose_same B
  exact g h

/-! ### R2. `conjTranspose_eq_transpose_of_trivial` at `h` · context: over ℝ, `Bᴴ` → `Bᵀ` -/
example {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ) (D : Matrix (Fin q) (Fin p) ℝ → Prop) (G : Prop)
    (g : D Bᵀ → G) (h : D Bᴴ) : G := by
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact g h

/-! ### R3. Unfold a definition: `rw [twice]` · goal: `twice M` → its body -/
def twice {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ := M + M
example {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (C : Matrix (Fin p) (Fin p) ℝ → Prop) (h : C (M + M)) :
    C (twice M) := by
  rw [twice]
  exact h

/-! ### R4. `PosSemidef.add` · goal `(M + N).PosSemidef` → one goal per summand -/
example {p : ℕ} (M N : Matrix (Fin p) (Fin p) ℝ) (hM : M.PosSemidef) (hN : N.PosSemidef) :
    (M + N).PosSemidef := by
  apply PosSemidef.add
  exact hM
  exact hN

/-! ## Positive definite matrices -/

/-! ### R5. `PosDef.posSemidef_add` · goal `(M + N).PosDef` → `M` PSD, `N` positive definite -/
example {p : ℕ} (M N : Matrix (Fin p) (Fin p) ℝ) (hM : M.PosSemidef) (hN : N.PosDef) :
    (M + N).PosDef := by
  apply PosDef.posSemidef_add
  exact hM
  exact hN

/-! ## The inverse -/

/-! ### R6. `PosDef.isUnit` · context gains: a positive definite matrix is invertible -/
example {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (hM : M.PosDef) (G : Prop) (g : IsUnit M → G) :
    G := by
  have h := hM.isUnit
  exact g h

/-! ### R7. `isUnit_iff_isUnit_det` at `h` · context: `M` invertible → `M.det` invertible -/
example {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (G : Prop) (g : IsUnit M.det → G) (h : IsUnit M) :
    G := by
  rw [isUnit_iff_isUnit_det] at h
  exact g h

/-! ### R8. `Matrix.mul_assoc` · goal: a product is grouped to the right -/
example {p q r s : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin q) (Fin r) ℝ)
    (D : Matrix (Fin r) (Fin s) ℝ) (C : Matrix (Fin p) (Fin s) ℝ → Prop) (h : C (A * (B * D))) :
    C (A * B * D) := by
  rw [Matrix.mul_assoc]
  exact h

/-! ### R9. `nonsing_inv_mul` · goal: `M⁻¹ * M` → `1`, given that `M.det` is invertible -/
example {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (hM : IsUnit M.det)
    (C : Matrix (Fin p) (Fin p) ℝ → Prop) (h : C 1) : C (M⁻¹ * M) := by
  rw [nonsing_inv_mul _ hM]
  exact h

/-! ### R10. `Matrix.mul_one` · goal: the identity matrix disappears on the right -/
example {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (C : Matrix (Fin p) (Fin q) ℝ → Prop) (h : C A) :
    C (A * (1 : Matrix (Fin q) (Fin q) ℝ)) := by
  rw [Matrix.mul_one]
  exact h

/-! ## Solving for one product -/

/-! ### R11. `Matrix.mul_add` at `h` · context: multiply out a sum on the right -/
example {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (M N : Matrix (Fin q) (Fin r) ℝ)
    (D : Matrix (Fin p) (Fin r) ℝ → Prop) (G : Prop) (g : D (A * M + A * N) → G)
    (h : D (A * (M + N))) : G := by
  rw [Matrix.mul_add] at h
  exact g h

/-! ### R12. `add_sub_cancel_left` · goal: `a + b - a` → `b` -/
example {A : Type} [AddCommGroup A] (a b : A) (C : A → Prop) (h : C b) : C (a + b - a) := by
  rw [add_sub_cancel_left]
  exact h

/-! ## Transposes -/

/-! ### R13. `transpose_sub` · goal: `ᵀ` moves into a difference -/
example {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) (C : Matrix (Fin q) (Fin p) ℝ → Prop)
    (h : C (Aᵀ - Bᵀ)) : C (A - B)ᵀ := by
  rw [transpose_sub]
  exact h

/-! ### R14. `transpose_one` · goal: the identity matrix is its own transpose -/
example {p : ℕ} (C : Matrix (Fin p) (Fin p) ℝ → Prop) (h : C 1) :
    C (1 : Matrix (Fin p) (Fin p) ℝ)ᵀ := by
  rw [transpose_one]
  exact h

/-! ### R15. `transpose_mul` · goal: `ᵀ` moves into a product and reverses the order -/
example {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin q) (Fin r) ℝ)
    (C : Matrix (Fin r) (Fin p) ℝ → Prop) (h : C (Bᵀ * Aᵀ)) : C (A * B)ᵀ := by
  rw [transpose_mul]
  exact h

/-! ## Multiplying out -/

/-! ### R16. `Matrix.mul_sub` · goal: multiply out a difference on the right -/
example {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (M N : Matrix (Fin q) (Fin r) ℝ)
    (C : Matrix (Fin p) (Fin r) ℝ → Prop) (h : C (A * M - A * N)) : C (A * (M - N)) := by
  rw [Matrix.mul_sub]
  exact h

/-! ### R17. `Matrix.sub_mul` · goal: multiply out a difference on the left -/
example {p q r : ℕ} (M N : Matrix (Fin p) (Fin q) ℝ) (A : Matrix (Fin q) (Fin r) ℝ)
    (C : Matrix (Fin p) (Fin r) ℝ → Prop) (h : C (M * A - N * A)) : C ((M - N) * A) := by
  rw [Matrix.sub_mul]
  exact h

/-! ### R18. `Matrix.one_mul` · goal: the identity matrix disappears on the left -/
example {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (C : Matrix (Fin p) (Fin q) ℝ → Prop) (h : C A) :
    C ((1 : Matrix (Fin p) (Fin p) ℝ) * A) := by
  rw [Matrix.one_mul]
  exact h

/-! ### R19. `abel` · closes an identity that only reorders and cancels `+` and `-` -/
example {A : Type} [AddCommGroup A] (a b c : A) : a - b - (c - b) = a - c := by
  abel

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. PSD facts chained in term style: R1, R2, R4 -/
example {p q : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (N : Matrix (Fin q) (Fin q) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) (hM : M.PosSemidef) (hN : N.PosSemidef) :
    (M + B * N * Bᵀ).PosSemidef := by
  have h := hN.mul_mul_conjTranspose_same B
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact hM.add h

/-! ### W2. Cancel an inverse: R6, R7, then R9, R18 -/
example {p q : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin p) (Fin q) ℝ) (hM : M.PosDef) :
    M⁻¹ * M * A = A := by
  have hu := hM.isUnit
  rw [isUnit_iff_isUnit_det] at hu
  rw [nonsing_inv_mul _ hu]
  rw [Matrix.one_mul]

/-! ### W3. Solve `A * (M + N) = B` for `A * N`: R11, `rw [← h]`, R12 -/
example {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (M N : Matrix (Fin q) (Fin r) ℝ)
    (B : Matrix (Fin p) (Fin r) ℝ) (h : A * (M + N) = B) : A * N = B - A * M := by
  rw [Matrix.mul_add] at h
  rw [← h]
  rw [add_sub_cancel_left]

/-! ### W4. Multiply out with one `simp only`, then `abel`: R13–R19 -/
example {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    (1 - A) * B * (1 - A)ᵀ + A * B = B - B * Aᵀ + A * B * Aᵀ := by
  rw [transpose_sub, transpose_one]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  abel

end M377Guide
