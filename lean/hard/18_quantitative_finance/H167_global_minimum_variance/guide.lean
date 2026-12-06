/- Guide for H167 (The global minimum-variance portfolio).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `A`                any square real matrix `Matrix (Fin k) (Fin k) ℝ` (with `A.PosDef` or
                     `IsUnit A.det` where an entry needs it);
  `b x y u v`        any vectors `Fin k → ℝ`, and `t` any real scalar;
  `tilt A b`         the guide's own definition `2 • (A⁻¹ *ᵥ b)`, used to practise `unfold`.
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), `linarith` (E035), and M287 (variance as a measure of risk).
-/
import Mathlib

namespace H167Guide

open Matrix

/-! # Part R · Reference entries -/

/-! ## Positive definite matrices -/

/-! ### R1. `one_ne_zero` · context gains `h1 : 1 ≠ 0` for the all-ones vector
`[NeZero k]` (`k ≥ 1`) is what makes the all-ones vector differ from the zero vector. -/
example {k : ℕ} [NeZero k] (G : Prop) (g : (1 : Fin k → ℝ) ≠ 0 → G) : G := by
  have h1 : (1 : Fin k → ℝ) ≠ 0 := one_ne_zero
  exact g h1

/-! ### R2. `Matrix.PosDef.inv` · context gains `A⁻¹.PosDef` from `hA : A.PosDef` -/
example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) (G : Prop) (g : A⁻¹.PosDef → G) :
    G := by
  have hi := hA.inv
  exact g hi

/-! ### R3. `Matrix.PosDef.dotProduct_mulVec_pos` · context gains `0 < star x ⬝ᵥ A *ᵥ x`
The statement is `A.PosDef → x ≠ 0 → 0 < star x ⬝ᵥ A *ᵥ x`. -/
example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) (x : Fin k → ℝ) (hx : x ≠ 0)
    (G : Prop) (g : 0 < star x ⬝ᵥ A *ᵥ x → G) : G := by
  have h := hA.dotProduct_mulVec_pos hx
  exact g h

/-! ### R4. `rw [star_trivial] at h` · context: `star x` → `x` inside `h` (over ℝ, `star` does nothing) -/
example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) (h : 0 < star x ⬝ᵥ A *ᵥ x) :
    0 < x ⬝ᵥ A *ᵥ x := by
  rw [star_trivial] at h
  exact h

/-! ## Inverses and products with vectors -/

/-! ### R5. `Matrix.PosDef.isUnit`, `Matrix.isUnit_iff_isUnit_det` · context gains `IsUnit A.det`
`hA.isUnit : IsUnit A`, and `(isUnit_iff_isUnit_det A).1` turns it into `IsUnit A.det`. -/
example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) (G : Prop) (g : IsUnit A.det → G) :
    G := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hA.isUnit
  exact g hdet

/-! ### R6. `unfold f` · goal: the defined name `f` → its body -/
noncomputable def tilt {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) : Fin k → ℝ :=
  2 • (A⁻¹ *ᵥ b)
example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (b : Fin k → ℝ) (P : (Fin k → ℝ) → Prop)
    (h : P (2 • (A⁻¹ *ᵥ b))) : P (tilt A b) := by
  unfold tilt
  exact h

/-! ### R7. `Matrix.mulVec_smul` · goal: `A *ᵥ (t • v)` → `t • A *ᵥ v` (the scalar comes out) -/
example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) (v : Fin k → ℝ) (P : (Fin k → ℝ) → Prop)
    (h : P (t • (A *ᵥ v))) : P (A *ᵥ (t • v)) := by
  rw [mulVec_smul]
  exact h

/-! ### R8. `Matrix.mulVec_mulVec` · goal: `A *ᵥ (B *ᵥ v)` → `(A * B) *ᵥ v` -/
example {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) (P : (Fin k → ℝ) → Prop)
    (h : P ((A * B) *ᵥ v)) : P (A *ᵥ (B *ᵥ v)) := by
  rw [mulVec_mulVec]
  exact h

/-! ### R9. `Matrix.mul_nonsing_inv` · goal: `A * A⁻¹` → `1`; side goal `IsUnit A.det` unless given
Write `rw [mul_nonsing_inv A hdet]` to supply it (second example). -/
example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hdet : IsUnit A.det) (P : Matrix (Fin k) (Fin k) ℝ → Prop)
    (h : P 1) : P (A * A⁻¹) := by
  rw [mul_nonsing_inv]
  exact h
  exact hdet

example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hdet : IsUnit A.det) (P : Matrix (Fin k) (Fin k) ℝ → Prop)
    (h : P 1) : P (A * A⁻¹) := by
  rw [mul_nonsing_inv A hdet]
  exact h

/-! ### R10. `Matrix.one_mulVec` · goal: `1 *ᵥ v` → `v` (the identity matrix does nothing) -/
example {k : ℕ} (v : Fin k → ℝ) (P : (Fin k → ℝ) → Prop) (h : P v) :
    P ((1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ v) := by
  rw [one_mulVec]
  exact h

/-! ## Dot products, sums and scalars -/

/-! ### R11. `one_dotProduct` · `1 ⬝ᵥ v = ∑ i, v i`; right to left: goal `∑ i, v i` → `1 ⬝ᵥ v` -/
example {k : ℕ} (v : Fin k → ℝ) (P : ℝ → Prop) (h : P (1 ⬝ᵥ v)) : P (∑ i, v i) := by
  rw [← one_dotProduct]
  exact h

/-! ### R12. `dotProduct_smul` · goal: `v ⬝ᵥ t • u` → `t • (v ⬝ᵥ u)` (the scalar comes out) -/
example {k : ℕ} (t : ℝ) (u v : Fin k → ℝ) (P : ℝ → Prop) (h : P (t • (v ⬝ᵥ u))) :
    P (v ⬝ᵥ t • u) := by
  rw [dotProduct_smul]
  exact h

/-! ### R13. `smul_eq_mul` · goal: `a • b` between two reals → `a * b` -/
example (a b : ℝ) (P : ℝ → Prop) (h : P (a * b)) : P (a • b) := by
  rw [smul_eq_mul]
  exact h

/-! ### R14. `inv_mul_cancel₀` · `a ≠ 0 → a⁻¹ * a = 1` · goal: `a⁻¹ * a` → `1` -/
example (a : ℝ) (ha : a ≠ 0) (P : ℝ → Prop) (h : P 1) : P (a⁻¹ * a) := by
  rw [inv_mul_cancel₀ ha]
  exact h

/-! ### R15. `h.ne'` · from `h : 0 < a`, the term `h.ne' : a ≠ 0` -/
example (a : ℝ) (ha : 0 < a) (G : Prop) (g : a ≠ 0 → G) : G := by
  have hne := ha.ne'
  exact g hne

/-! ### R16. `dotProduct_one` · goal: `v ⬝ᵥ 1` → `∑ i, v i` -/
example {k : ℕ} (v : Fin k → ℝ) (P : ℝ → Prop) (h : P (∑ i, v i)) : P (v ⬝ᵥ 1) := by
  rw [dotProduct_one]
  exact h

/-! ### R17. `mul_one` · goal: `a * 1` → `a` -/
example (a : ℝ) (P : ℝ → Prop) (h : P a) : P (a * 1) := by
  rw [mul_one]
  exact h

/-! ## Symmetry: transposes -/

/-! ### R18. `Matrix.conjTranspose_eq_transpose_of_trivial` · `Aᴴ = Aᵀ` over ℝ
Right to left, it turns the goal `Aᵀ = B` into `Aᴴ = B`. -/
example {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) (h : Aᴴ = B) : Aᵀ = B := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact h

/-! ### R19. `Matrix.PosDef.isHermitian`, `Matrix.IsHermitian.eq` · `hA.isHermitian.eq : Aᴴ = A` -/
example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) : Aᴴ = A := by
  exact hA.isHermitian.eq

/-! ### R20. `Matrix.dotProduct_mulVec` · goal: `x ⬝ᵥ A *ᵥ y` → `x ᵥ* A ⬝ᵥ y`
`x ᵥ* A` is the row vector `x` times `A`. -/
example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (x y : Fin k → ℝ) (P : ℝ → Prop)
    (h : P (x ᵥ* A ⬝ᵥ y)) : P (x ⬝ᵥ A *ᵥ y) := by
  rw [dotProduct_mulVec]
  exact h

/-! ### R21. `dotProduct_comm` · goal: `u ⬝ᵥ v` → `v ⬝ᵥ u` (the first dot product `rw` finds) -/
example {k : ℕ} (u v : Fin k → ℝ) (P : ℝ → Prop) (h : P (v ⬝ᵥ u)) : P (u ⬝ᵥ v) := by
  rw [dotProduct_comm]
  exact h

/-! ### R22. `Matrix.vecMul_transpose` · `x ᵥ* Aᵀ = A *ᵥ x`; right to left: `A *ᵥ x` → `x ᵥ* Aᵀ` -/
example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) (P : (Fin k → ℝ) → Prop)
    (h : P (x ᵥ* Aᵀ)) : P (A *ᵥ x) := by
  rw [← vecMul_transpose]
  exact h

/-! ## Expanding a quadratic form -/

/-! ### R23. `Matrix.mulVec_sub` · goal: `A *ᵥ (u - v)` → `A *ᵥ u - A *ᵥ v` -/
example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (u v : Fin k → ℝ) (P : (Fin k → ℝ) → Prop)
    (h : P (A *ᵥ u - A *ᵥ v)) : P (A *ᵥ (u - v)) := by
  rw [mulVec_sub]
  exact h

/-! ### R24. `dotProduct_sub`, `sub_dotProduct` · goal: a difference inside `⬝ᵥ` comes out
`dotProduct_sub : x ⬝ᵥ (u - v) = x ⬝ᵥ u - x ⬝ᵥ v` (right side),
`sub_dotProduct : (u - v) ⬝ᵥ y = u ⬝ᵥ y - v ⬝ᵥ y` (left side). -/
example {k : ℕ} (x u v : Fin k → ℝ) (P : ℝ → Prop) (h : P (x ⬝ᵥ u - x ⬝ᵥ v)) :
    P (x ⬝ᵥ (u - v)) := by
  rw [dotProduct_sub]
  exact h

example {k : ℕ} (u v y : Fin k → ℝ) (P : ℝ → Prop) (h : P (u ⬝ᵥ y - v ⬝ᵥ y)) :
    P ((u - v) ⬝ᵥ y) := by
  rw [sub_dotProduct]
  exact h

/-! ## Inequalities and contradiction -/

/-! ### R25. `Matrix.PosDef.posSemidef`, `Matrix.PosSemidef.dotProduct_mulVec_nonneg` · context gains
`0 ≤ star x ⬝ᵥ A *ᵥ x`, for every `x` (no `x ≠ 0` needed) -/
example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) (x : Fin k → ℝ) (G : Prop)
    (g : 0 ≤ star x ⬝ᵥ A *ᵥ x → G) : G := by
  have h := hA.posSemidef.dotProduct_mulVec_nonneg x
  exact g h

/-! ### R26. `linarith` · closes a linear (in)equality, or `False`, from hypotheses in context
It treats every non-linear piece (here `x ⬝ᵥ A *ᵥ x`) as an unknown, and does not see through
`star`. -/
example (a q : ℝ) (h : 0 ≤ q) : a ≤ a + q := by
  linarith

/-! ### R27. `by_contra hne` · goal `a = b` → goal `False`, with `hne : ¬a = b` in context -/
example {k : ℕ} (u v : Fin k → ℝ) (h : ¬u = v → False) : u = v := by
  by_contra hne
  exact h hne

/-! ### R28. `sub_ne_zero` · `a - b ≠ 0 ↔ a ≠ b`; `sub_ne_zero.2 hne : a - b ≠ 0` -/
example {k : ℕ} (u v : Fin k → ℝ) (hne : ¬u = v) (G : Prop) (g : u - v ≠ 0 → G) : G := by
  have hd := sub_ne_zero.2 hne
  exact g hd

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Positivity of a quadratic form, without `star`: R3 → R4 -/
example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) (x : Fin k → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ A *ᵥ x := by
  have h := hA.dotProduct_mulVec_pos hx
  rw [star_trivial] at h
  exact h

/-! ### W2. Undo an inverse through a scalar: R6 → R7 → R8 → R9 → R10 -/
example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hdet : IsUnit A.det) (b : Fin k → ℝ) :
    A *ᵥ tilt A b = 2 • b := by
  unfold tilt
  rw [mulVec_smul]
  rw [mulVec_mulVec]
  rw [mul_nonsing_inv A hdet]
  rw [one_mulVec]

/-! ### W3. Moving a matrix across a dot product transposes it: R20 → R21 → R22 -/
example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (x y : Fin k → ℝ) :
    x ⬝ᵥ Aᵀ *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [dotProduct_mulVec]
  rw [dotProduct_comm]
  rw [vecMul_transpose]

/-! ### W4. The sum of a scaled vector: R11 → R12 → R13 → R11 -/
example {k : ℕ} (t : ℝ) (v : Fin k → ℝ) : ∑ i, (t • v) i = t * ∑ i, v i := by
  rw [← one_dotProduct]
  rw [dotProduct_smul]
  rw [smul_eq_mul]
  rw [one_dotProduct]

/-! ### W5. Expanding `(u - v) ⬝ᵥ A *ᵥ (u - v)`: R23 → R24, then `ring` -/
example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (u v : Fin k → ℝ) :
    (u - v) ⬝ᵥ A *ᵥ (u - v) = u ⬝ᵥ A *ᵥ u - u ⬝ᵥ A *ᵥ v - v ⬝ᵥ A *ᵥ u + v ⬝ᵥ A *ᵥ v := by
  rw [mulVec_sub]
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct]
  ring

/-! ### W6. "A non-positive quadratic form forces equal vectors": R27 → R28 → R3 → R4 → R26 -/
example {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef) (u v : Fin k → ℝ)
    (h : (u - v) ⬝ᵥ A *ᵥ (u - v) ≤ 0) : u = v := by
  by_contra hne
  have hpos := hA.dotProduct_mulVec_pos (sub_ne_zero.2 hne)
  rw [star_trivial] at hpos
  linarith

end H167Guide
