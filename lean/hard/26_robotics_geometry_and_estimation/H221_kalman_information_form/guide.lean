/- Guide for H221 (The information form of the Kalman update equals the covariance form).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`C` stands for "the rest of your goal": the step changes only the part shown inside `C (…)` (the
exercise uses `P` for a covariance). In entries that add or change a hypothesis, `G` is the whole goal and
`g` only finishes the example; `D` stands for "the rest of a hypothesis". In the other entries the
hypothesis `h` only shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics. M377 (Joseph-form covariance) is a good warm-up.
-/
import Mathlib

open Matrix

namespace H221Guide

/-! # Part R · Reference entries -/

/-! ## Positive semidefinite and positive definite matrices -/

/-! ### R1. `PosDef.posSemidef` · context gains: positive definite implies PSD -/
example {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (hM : M.PosDef) (G : Prop) (g : M.PosSemidef → G) :
    G := by
  have h := hM.posSemidef
  exact g h

/-! ### R2. `PosSemidef.mul_mul_conjTranspose_same` · context gains: `B * M * Bᴴ` is PSD -/
example {p q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) (B : Matrix (Fin p) (Fin q) ℝ) (hM : M.PosSemidef)
    (G : Prop) (g : (B * M * Bᴴ).PosSemidef → G) : G := by
  have h := hM.mul_mul_conjTranspose_same B
  exact g h

/-! ### R3. `conjTranspose_eq_transpose_of_trivial` at `h` · context: over ℝ, `Bᴴ` → `Bᵀ` -/
example {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ) (D : Matrix (Fin q) (Fin p) ℝ → Prop) (G : Prop)
    (g : D Bᵀ → G) (h : D Bᴴ) : G := by
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact g h

/-! ### R4. Unfold a definition: `rw [twice]` · goal: `twice M` → its body -/
def twice {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ := M + M
example {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (C : Matrix (Fin p) (Fin p) ℝ → Prop) (h : C (M + M)) :
    C (twice M) := by
  rw [twice]
  exact h

/-! ### R5. `add_comm` · goal: the two summands swap -/
example {A : Type} [AddCommMonoid A] (a b : A) (C : A → Prop) (h : C (b + a)) : C (a + b) := by
  rw [add_comm]
  exact h

/-! ### R6. `PosDef.add_posSemidef` · goal `(M + N).PosDef` → `M` positive definite, `N` PSD -/
example {p : ℕ} (M N : Matrix (Fin p) (Fin p) ℝ) (hM : M.PosDef) (hN : N.PosSemidef) :
    (M + N).PosDef := by
  apply PosDef.add_posSemidef
  exact hM
  exact hN

/-! ### R7. `PosDef.isUnit` · context gains: a positive definite matrix is invertible -/
example {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (hM : M.PosDef) (G : Prop) (g : IsUnit M → G) :
    G := by
  have h := hM.isUnit
  exact g h

/-! ### R8. `isUnit_iff_isUnit_det` at `h` · context: `M` invertible → `M.det` invertible -/
example {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (G : Prop) (g : IsUnit M.det → G) (h : IsUnit M) :
    G := by
  rw [isUnit_iff_isUnit_det] at h
  exact g h

/-! ## Cancelling an inverse -/

/-! ### R9. `Matrix.mul_assoc` · goal: a product is grouped to the right -/
example {p q r s : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin q) (Fin r) ℝ)
    (E : Matrix (Fin r) (Fin s) ℝ) (C : Matrix (Fin p) (Fin s) ℝ → Prop) (h : C (A * (B * E))) :
    C (A * B * E) := by
  rw [Matrix.mul_assoc]
  exact h

/-! ### R10. `nonsing_inv_mul_cancel_left` · goal: `M⁻¹ * (M * A)` → `A` -/
example {p q : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin p) (Fin q) ℝ) (hM : IsUnit M.det)
    (C : Matrix (Fin p) (Fin q) ℝ → Prop) (h : C A) : C (M⁻¹ * (M * A)) := by
  rw [nonsing_inv_mul_cancel_left _ _ hM]
  exact h

/-! ### R11. `add_sub_cancel_right` · goal: `a + b - b` → `a` -/
example {A : Type} [AddCommGroup A] (a b : A) (C : A → Prop) (h : C a) : C (a + b - b) := by
  rw [add_sub_cancel_right]
  exact h

/-! ### R12. `Matrix.mul_sub` · goal: multiply out a difference on the right -/
example {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (M N : Matrix (Fin q) (Fin r) ℝ)
    (C : Matrix (Fin p) (Fin r) ℝ → Prop) (h : C (A * M - A * N)) : C (A * (M - N)) := by
  rw [Matrix.mul_sub]
  exact h

/-! ### R13. `Matrix.sub_mul` · goal: multiply out a difference on the left -/
example {p q r : ℕ} (M N : Matrix (Fin p) (Fin q) ℝ) (A : Matrix (Fin q) (Fin r) ℝ)
    (C : Matrix (Fin p) (Fin r) ℝ → Prop) (h : C (M * A - N * A)) : C ((M - N) * A) := by
  rw [Matrix.sub_mul]
  exact h

/-! ### R14. `nonsing_inv_mul` · goal: `M⁻¹ * M` → `1`, given that `M.det` is invertible -/
example {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (hM : IsUnit M.det)
    (C : Matrix (Fin p) (Fin p) ℝ → Prop) (h : C 1) : C (M⁻¹ * M) := by
  rw [nonsing_inv_mul _ hM]
  exact h

/-! ### R15. `mul_nonsing_inv` · goal: `M * M⁻¹` → `1`, given that `M.det` is invertible -/
example {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (hM : IsUnit M.det)
    (C : Matrix (Fin p) (Fin p) ℝ → Prop) (h : C 1) : C (M * M⁻¹) := by
  rw [mul_nonsing_inv _ hM]
  exact h

/-! ### R16. `Matrix.one_mul` · goal: the identity matrix disappears on the left -/
example {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (C : Matrix (Fin p) (Fin q) ℝ → Prop) (h : C A) :
    C ((1 : Matrix (Fin p) (Fin p) ℝ) * A) := by
  rw [Matrix.one_mul]
  exact h

/-! ### R17. `Matrix.mul_one` · goal: the identity matrix disappears on the right -/
example {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (C : Matrix (Fin p) (Fin q) ℝ → Prop) (h : C A) :
    C (A * (1 : Matrix (Fin q) (Fin q) ℝ)) := by
  rw [Matrix.mul_one]
  exact h

/-! ### R18. `abel` · closes an identity that only reorders and cancels `+` and `-` -/
example {A : Type} [AddCommGroup A] (a b c : A) : a - b - (c - b) = a - c := by
  abel

/-! ## Multiplying out and regrouping -/

/-! ### R19. `Matrix.add_mul` · goal: multiply out a sum on the left -/
example {p q r : ℕ} (M N : Matrix (Fin p) (Fin q) ℝ) (A : Matrix (Fin q) (Fin r) ℝ)
    (C : Matrix (Fin p) (Fin r) ℝ → Prop) (h : C (M * A + N * A)) : C ((M + N) * A) := by
  rw [Matrix.add_mul]
  exact h

/-! ### R20. `← Matrix.mul_assoc A` · goal: a product that starts with `A` is grouped to the left -/
example {p q r s : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin q) (Fin r) ℝ)
    (E : Matrix (Fin r) (Fin s) ℝ) (C : Matrix (Fin p) (Fin s) ℝ → Prop) (h : C (A * B * E)) :
    C (A * (B * E)) := by
  rw [← Matrix.mul_assoc A]
  exact h

/-! ### R21. `Matrix.mul_zero` · goal: a matrix times the zero matrix → `0` -/
example {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (C : Matrix (Fin p) (Fin r) ℝ → Prop) (h : C 0) :
    C (A * (0 : Matrix (Fin q) (Fin r) ℝ)) := by
  rw [Matrix.mul_zero]
  exact h

/-! ### R22. `Matrix.zero_mul` · goal: the zero matrix times a matrix → `0` -/
example {p q r : ℕ} (A : Matrix (Fin q) (Fin r) ℝ) (C : Matrix (Fin p) (Fin r) ℝ → Prop) (h : C 0) :
    C ((0 : Matrix (Fin p) (Fin q) ℝ) * A) := by
  rw [Matrix.zero_mul]
  exact h

/-! ### R23. `add_zero` · goal: `a + 0` → `a` -/
example {A : Type} [AddCommGroup A] (a : A) (C : A → Prop) (h : C a) : C (a + 0) := by
  rw [add_zero]
  exact h

/-! ## Proving that a matrix is the inverse -/

/-! ### R24. `inv_eq_right_inv` · goal `M⁻¹ = N` → `M * N = 1` -/
example {p : ℕ} (M N : Matrix (Fin p) (Fin p) ℝ) (h : M * N = 1) : M⁻¹ = N := by
  apply inv_eq_right_inv
  exact h

/-! ## Solving for one product -/

/-! ### R25. `Matrix.mul_add` at `h` · context: multiply out a sum on the right -/
example {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (M N : Matrix (Fin q) (Fin r) ℝ)
    (D : Matrix (Fin p) (Fin r) ℝ → Prop) (G : Prop) (g : D (A * M + A * N) → G)
    (h : D (A * (M + N))) : G := by
  rw [Matrix.mul_add] at h
  exact g h

/-! ### R26. `add_sub_cancel_left` · goal: `a + b - a` → `b` -/
example {A : Type} [AddCommGroup A] (a b : A) (C : A → Prop) (h : C b) : C (a + b - a) := by
  rw [add_sub_cancel_left]
  exact h

/-! ## Inverse of a positive definite matrix -/

/-! ### R27. `PosDef.inv` · context gains: the inverse is positive definite too -/
example {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (hM : M.PosDef) (G : Prop) (g : M⁻¹.PosDef → G) :
    G := by
  have h := hM.inv
  exact g h

/-! ### R28. `transpose_transpose` at `h` · context: `Bᵀᵀ` → `B` -/
example {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ) (D : Matrix (Fin p) (Fin q) ℝ → Prop) (G : Prop)
    (g : D B → G) (h : D Bᵀᵀ) : G := by
  rw [transpose_transpose] at h
  exact g h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. From positive definite to an invertible determinant: R5, R6, R7, R8 -/
example {p : ℕ} (M N : Matrix (Fin p) (Fin p) ℝ) (hM : M.PosSemidef) (hN : N.PosDef) :
    IsUnit (M + N).det := by
  have h : (N + M).PosDef := hN.add_posSemidef hM
  rw [add_comm] at h
  have hu := h.isUnit
  rw [isUnit_iff_isUnit_det] at hu
  exact hu

/-! ### W2. The shape lemma with a transposed matrix in the place of `B`: R2, R3, R28 -/
example {p q : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin p) (Fin q) ℝ) (hM : M.PosSemidef) :
    (Aᵀ * M * A).PosSemidef := by
  have h := hM.mul_mul_conjTranspose_same Aᵀ
  rw [conjTranspose_eq_transpose_of_trivial] at h
  rw [transpose_transpose] at h
  exact h

/-! ### W3. Multiply out, then cancel an inverse in the middle of a product: R12, R13, R14, R16 -/
example {p : ℕ} (M N K : Matrix (Fin p) (Fin p) ℝ) (hM : IsUnit M.det) :
    M⁻¹ * (N - M) * K = M⁻¹ * N * K - K := by
  rw [Matrix.mul_sub]
  rw [Matrix.sub_mul]
  rw [nonsing_inv_mul _ hM]
  rw [Matrix.one_mul]

/-! ### W4. Regroup so that a known product appears: R20, `rw [h]` -/
example {p q r s : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin q) (Fin r) ℝ)
    (N : Matrix (Fin p) (Fin r) ℝ) (E : Matrix (Fin r) (Fin s) ℝ) (h : A * B = N) :
    A * (B * E) = N * E := by
  rw [← Matrix.mul_assoc A]
  rw [h]

/-! ### W5. Pull a common factor out on both sides: one `simp only` with R12, R13, R9, then R18 -/
example {p q : ℕ} (E : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin p) (Fin q) ℝ)
    (M N : Matrix (Fin q) (Fin q) ℝ) (B : Matrix (Fin q) (Fin p) ℝ) :
    E + A * M * B - (A * N * B + A * M * (N * B)) = E + A * (M - N - M * N) * B := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-! ### W6. The inverse of a product, by multiplying out: R24, R9, R20, R15, R16 -/
example {p : ℕ} (M N : Matrix (Fin p) (Fin p) ℝ) (hM : IsUnit M.det) (hN : IsUnit N.det) :
    (M * N)⁻¹ = N⁻¹ * M⁻¹ := by
  apply inv_eq_right_inv
  rw [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc N]
  rw [mul_nonsing_inv _ hN]
  rw [Matrix.one_mul]
  rw [mul_nonsing_inv _ hM]

/-! ### W7. Solve `A * (M + N) = B` for `A * N`: R25, `rw [← h]`, R26 -/
example {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) (M N : Matrix (Fin q) (Fin r) ℝ)
    (B : Matrix (Fin p) (Fin r) ℝ) (h : A * (M + N) = B) : B - A * M = A * N := by
  rw [Matrix.mul_add] at h
  rw [← h]
  rw [add_sub_cancel_left]

end H221Guide
