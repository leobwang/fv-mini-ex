/- Guide for H168 (The tangency portfolio maximises the Sharpe ratio).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `A`, `B`          square real matrices indexed by any finite type `n` (placeholders);
  `x y u v z`       real vectors `n → ℝ` (placeholders);
  `rms a b`         the root mean square `√((a ^ 2 + b ^ 2) / 2)` of two numbers.
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), M126 (Mathlib matrices, `Real.sqrt`), and H167 (the same
positive-definite, inverse and symmetry API as R1–R12 here).
-/
import Mathlib

namespace H168Guide

open Matrix

/-- The root mean square of two numbers. -/
noncomputable def rms (a b : ℝ) : ℝ := Real.sqrt ((a ^ 2 + b ^ 2) / 2)

/-! # Part R · Reference entries -/

/-! ## Inverting a matrix -/

/-! ### R1. `hA.isUnit` and `Matrix.isUnit_iff_isUnit_det` · context gains `hdet : IsUnit A.det`
A positive-definite matrix is invertible (`hA.isUnit : IsUnit A`), and a matrix is invertible
exactly when its determinant is (`IsUnit A ↔ IsUnit A.det`). -/
example {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.PosDef) (G : Prop)
    (g : IsUnit A.det → G) : G := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  exact g hdet

/-! ### R2. `Matrix.mulVec_mulVec` · `A *ᵥ (B *ᵥ v) = (A * B) *ᵥ v` · goal: two products → one -/
example {n : Type} [Fintype n] (A B : Matrix n n ℝ) (v : n → ℝ) (P : (n → ℝ) → Prop)
    (h : P ((A * B) *ᵥ v)) : P (A *ᵥ (B *ᵥ v)) := by
  rw [Matrix.mulVec_mulVec]
  exact h

/-! ### R3. `Matrix.mul_nonsing_inv` · `IsUnit A.det → A * A⁻¹ = 1` · goal: `A * A⁻¹` → `1` -/
example {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hdet : IsUnit A.det)
    (P : Matrix n n ℝ → Prop) (h : P 1) : P (A * A⁻¹) := by
  rw [Matrix.mul_nonsing_inv A hdet]
  exact h

/-! ### R4. `Matrix.one_mulVec` · `1 *ᵥ v = v` · goal: the identity matrix disappears -/
example {n : Type} [Fintype n] [DecidableEq n] (v : n → ℝ) (P : (n → ℝ) → Prop) (h : P v) :
    P (1 *ᵥ v) := by
  rw [Matrix.one_mulVec]
  exact h

/-! ## Symmetry -/

/-! ### R5. `hA.isHermitian.eq` · `Aᴴ = A` for a positive-definite `A` · closes the goal -/
example {n : Type} [Fintype n] (A : Matrix n n ℝ) (hA : A.PosDef) : Aᴴ = A := by
  exact hA.isHermitian.eq

/-! ### R6. `Matrix.conjTranspose_eq_transpose_of_trivial` · `Aᴴ = Aᵀ` over `ℝ`
Right to left (`rw [← …]`) it turns the transpose `Aᵀ` into the conjugate transpose `Aᴴ`. -/
example {n : Type} (A : Matrix n n ℝ) (P : Matrix n n ℝ → Prop) (h : P Aᴴ) : P Aᵀ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact h

/-! ### R7. `have h := Matrix.vecMul_transpose A x` · context gains `h : x ᵥ* Aᵀ = A *ᵥ x` -/
example {n : Type} [Fintype n] (A : Matrix n n ℝ) (x : n → ℝ) (G : Prop)
    (g : x ᵥ* Aᵀ = A *ᵥ x → G) : G := by
  have h := Matrix.vecMul_transpose A x
  exact g h

/-! ### R8. `rw [hA] at h` · context: `h` is rewritten; the goal is unchanged -/
example {n : Type} [Fintype n] (A : Matrix n n ℝ) (x : n → ℝ) (hA : Aᵀ = A)
    (h : x ᵥ* Aᵀ = A *ᵥ x) (G : Prop) (g : x ᵥ* A = A *ᵥ x → G) : G := by
  rw [hA] at h
  exact g h

/-! ### R9. `Matrix.dotProduct_mulVec` · `x ⬝ᵥ A *ᵥ y = x ᵥ* A ⬝ᵥ y` · goal: `A` moves left -/
example {n : Type} [Fintype n] (A : Matrix n n ℝ) (x y : n → ℝ) (P : ℝ → Prop)
    (h : P (x ᵥ* A ⬝ᵥ y)) : P (x ⬝ᵥ A *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec]
  exact h

/-! ### R10. `dotProduct_comm` · `x ⬝ᵥ y = y ⬝ᵥ x` · goal: the two factors swap
Plain `rw [dotProduct_comm]` swaps the first dot product it finds. Name both vectors to pick
one: `rw [dotProduct_comm u v]`. -/
example {n : Type} [Fintype n] (x y : n → ℝ) (P : ℝ → Prop) (h : P (y ⬝ᵥ x)) :
    P (x ⬝ᵥ y) := by
  rw [dotProduct_comm]
  exact h

example {n : Type} [Fintype n] (x y u v : n → ℝ) (P : ℝ → Prop) (h : P (x ⬝ᵥ y + v ⬝ᵥ u)) :
    P (x ⬝ᵥ y + u ⬝ᵥ v) := by
  rw [dotProduct_comm u v]
  exact h

/-! ## Positive definiteness -/

/-! ### R11. `hA.inv` · context: from `hA : A.PosDef`, `hA.inv : A⁻¹.PosDef` -/
example {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.PosDef) (G : Prop)
    (g : A⁻¹.PosDef → G) : G := by
  have hB := hA.inv
  exact g hB

/-! ### R12. `hA.dotProduct_mulVec_pos hx` · `x ≠ 0 → 0 < star x ⬝ᵥ A *ᵥ x`
Over `ℝ`, `star x` is `x`; `simpa using …` removes it and closes the goal. -/
example {n : Type} [Fintype n] (A : Matrix n n ℝ) (hA : A.PosDef) (x : n → ℝ) (hx : x ≠ 0)
    (G : Prop) (g : 0 < star x ⬝ᵥ A *ᵥ x → G) : G := by
  have h := hA.dotProduct_mulVec_pos hx
  exact g h

example {n : Type} [Fintype n] (A : Matrix n n ℝ) (hA : A.PosDef) (x : n → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ (A *ᵥ x) := by
  simpa using hA.dotProduct_mulVec_pos hx

/-! ### R13. `generalize B *ᵥ y = u at h ⊢` · context and goal: `B *ᵥ y` → a new variable `u`
Only the hypotheses listed after `at` (and the goal, `⊢`) change. -/
example {n : Type} [Fintype n] (B : Matrix n n ℝ) (y : n → ℝ) (P Q : (n → ℝ) → Prop)
    (h : Q (B *ᵥ y)) (g : ∀ u, Q u → P u) : P (B *ᵥ y) := by
  generalize B *ᵥ y = u at h ⊢
  exact g u h

/-! ### R14. `hA.posSemidef.dotProduct_mulVec_nonneg z` · `0 ≤ star z ⬝ᵥ A *ᵥ z` for EVERY `z`
`hA.posSemidef` weakens `A.PosDef` to `A.PosSemidef`; no `z ≠ 0` is needed. -/
example {n : Type} [Fintype n] (A : Matrix n n ℝ) (hA : A.PosDef) (z : n → ℝ) (G : Prop)
    (g : 0 ≤ star z ⬝ᵥ A *ᵥ z → G) : G := by
  have h0 := hA.posSemidef.dotProduct_mulVec_nonneg z
  exact g h0

/-! ### R15. `star_trivial` · `star a = a` over `ℝ` · here in a hypothesis: `rw [star_trivial] at h` -/
example {n : Type} [Fintype n] (A : Matrix n n ℝ) (z : n → ℝ) (h : 0 ≤ star z ⬝ᵥ A *ᵥ z)
    (G : Prop) (g : 0 ≤ z ⬝ᵥ A *ᵥ z → G) : G := by
  rw [star_trivial] at h
  exact g h

/-! ## Multiplying out -/

/-! ### R16. `Matrix.mulVec_sub` · `A *ᵥ (x - y) = A *ᵥ x - A *ᵥ y` -/
example {n : Type} [Fintype n] (A : Matrix n n ℝ) (x y : n → ℝ) (P : (n → ℝ) → Prop)
    (h : P (A *ᵥ x - A *ᵥ y)) : P (A *ᵥ (x - y)) := by
  rw [Matrix.mulVec_sub]
  exact h

/-! ### R17. `Matrix.mulVec_smul` · `A *ᵥ (c • x) = c • A *ᵥ x` · the scalar moves out -/
example {n : Type} [Fintype n] (A : Matrix n n ℝ) (c : ℝ) (x : n → ℝ) (P : (n → ℝ) → Prop)
    (h : P (c • A *ᵥ x)) : P (A *ᵥ (c • x)) := by
  rw [Matrix.mulVec_smul]
  exact h

/-! ### R18. `simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]`
goal (or `at h`): a dot product of combinations → numbers times dot products. The lemmas:
`x ⬝ᵥ (y - z) = x ⬝ᵥ y - x ⬝ᵥ z`, `(x - y) ⬝ᵥ z = x ⬝ᵥ z - y ⬝ᵥ z`,
`x ⬝ᵥ (c • y) = c • (x ⬝ᵥ y)`, `(c • x) ⬝ᵥ y = c • (x ⬝ᵥ y)`, `c • a = c * a`. -/
example {n : Type} [Fintype n] (c d : ℝ) (x y u v : n → ℝ) (P : ℝ → Prop)
    (h : P (d * (c * x ⬝ᵥ u - y ⬝ᵥ u) - (c * x ⬝ᵥ v - y ⬝ᵥ v))) :
    P ((c • x - y) ⬝ᵥ (d • u - v)) := by
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  exact h

/-! ### R19. `nlinarith` · closes a goal that follows from products of hypotheses
It multiplies pairs of hypotheses (and the negated goal) together, then argues like `linarith`.
Here it multiplies `hm` by the negated goal; `linarith` alone fails. -/
example (m a x : ℝ) (hm : 0 < m) (h : 0 ≤ m * (m * a - x ^ 2)) : x ^ 2 ≤ a * m := by
  nlinarith

/-! ## Square roots and division -/

/-! ### R20. `Real.sqrt_pos` · `0 < √x ↔ 0 < x` · `Real.sqrt_pos.2 ha : 0 < √a` -/
example (a : ℝ) (ha : 0 < a) : 0 < Real.sqrt a := by
  exact Real.sqrt_pos.2 ha

/-! ### R21. `div_le_iff₀` · `0 < c → (b / c ≤ a ↔ b ≤ a * c)` · goal: the denominator moves right -/
example (a b c : ℝ) (hc : 0 < c) (h : b ≤ a * c) : b / c ≤ a := by
  rw [div_le_iff₀ hc]
  exact h

/-! ### R22. `Real.sqrt_mul'` · `0 ≤ y → √(x * y) = √x * √y` · right to left: two roots → one -/
example (x y : ℝ) (hy : 0 ≤ y) (P : ℝ → Prop) (h : P (Real.sqrt (x * y))) :
    P (Real.sqrt x * Real.sqrt y) := by
  rw [← Real.sqrt_mul' x hy]
  exact h

/-! ### R23. `mul_comm` · `a * b = b * a` · name the factors to pick the product: `rw [mul_comm b a]` -/
example (a b : ℝ) (P : ℝ → Prop) (h : P (a * b)) : P (b * a) := by
  rw [mul_comm b a]
  exact h

/-! ### R24. `le_abs_self` · `a ≤ |a|` -/
example (a : ℝ) : a ≤ |a| := by
  exact le_abs_self a

/-! ### R25. `Real.abs_le_sqrt` · `x ^ 2 ≤ y → |x| ≤ √y` (no sign condition on `x`) -/
example (x y : ℝ) (h : x ^ 2 ≤ y) : |x| ≤ Real.sqrt y := by
  exact Real.abs_le_sqrt h

/-! ### R26. `le_trans` · `a ≤ b → b ≤ c → a ≤ c` · goal `a ≤ c` → `b ≤ c` once `a ≤ b` is given -/
example (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  refine le_trans hab ?_
  exact hbc

/-! ## Definitions and the last steps -/

/-! ### R27. `unfold f` · goal: the name `f` → the body of its definition -/
example (a b : ℝ) (P : ℝ → Prop) (h : P (Real.sqrt ((a ^ 2 + b ^ 2) / 2))) : P (rms a b) := by
  unfold rms
  exact h

/-! ### R28. `Real.div_sqrt` · `x / √x = √x` (for every real `x`) · closes the goal -/
example (x : ℝ) : x / Real.sqrt x = Real.sqrt x := by
  exact Real.div_sqrt

/-! ### R29. `mul_assoc` · `a * b * c = a * (b * c)` · right to left: `a * (b * c)` → `a * b * c` -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a * b * c)) : P (a * (b * c)) := by
  rw [← mul_assoc]
  exact h

/-! ### R30. `Real.sqrt_mul` · `0 ≤ x → √(x * y) = √x * √y` · the condition is on the FIRST factor -/
example (x y : ℝ) (hx : 0 ≤ x) (P : ℝ → Prop) (h : P (Real.sqrt x * Real.sqrt y)) :
    P (Real.sqrt (x * y)) := by
  rw [Real.sqrt_mul hx]
  exact h

/-! ### R31. `mul_self_nonneg` · `0 ≤ a * a` -/
example (a : ℝ) : 0 ≤ a * a := by
  exact mul_self_nonneg a

/-! ### R32. `Real.sqrt_mul_self` · `0 ≤ a → √(a * a) = a` · from `hc : 0 < c` pass `hc.le` -/
example (c : ℝ) (hc : 0 < c) (P : ℝ → Prop) (h : P c) : P (Real.sqrt (c * c)) := by
  rw [Real.sqrt_mul_self hc.le]
  exact h

/-! ### R33. `mul_div_mul_left` · `c ≠ 0 → c * a / (c * b) = a / b` · from `hc : 0 < c` pass `hc.ne'` -/
example (a b c : ℝ) (hc : 0 < c) (P : ℝ → Prop) (h : P (a / b)) : P (c * a / (c * b)) := by
  rw [mul_div_mul_left a b hc.ne']
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The inverse on the other side: R2, then `Matrix.nonsing_inv_mul` (R3's mirror), R4 -/
example {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hdet : IsUnit A.det)
    (v : n → ℝ) : A⁻¹ *ᵥ (A *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec]
  rw [Matrix.nonsing_inv_mul A hdet]
  rw [Matrix.one_mulVec]

/-! ### W2. A symmetric matrix moves across a dot product: R7, R8, R9 -/
example {n : Type} [Fintype n] (A : Matrix n n ℝ) (hA : Aᵀ = A) (x y : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  have h := Matrix.vecMul_transpose A x
  rw [hA] at h
  rw [Matrix.dotProduct_mulVec]
  rw [h]

/-! ### W3. Expanding a quadratic form when `A *ᵥ y = u` is known: R16, `rw [hy]`, R18 -/
example {n : Type} [Fintype n] (A : Matrix n n ℝ) (x y u : n → ℝ) (hy : A *ᵥ y = u) :
    (x - y) ⬝ᵥ (A *ᵥ (x - y)) = x ⬝ᵥ (A *ᵥ x) - y ⬝ᵥ (A *ᵥ x) - (x ⬝ᵥ u - y ⬝ᵥ u) := by
  rw [Matrix.mulVec_sub]
  rw [hy]
  simp only [dotProduct_sub, sub_dotProduct]

/-! ### W4. Below a product of roots, whatever the sign of `x`: R22, R26, R24, R25 -/
example (x b c : ℝ) (hc : 0 ≤ c) (h : x ^ 2 ≤ b * c) : x ≤ Real.sqrt b * Real.sqrt c := by
  rw [← Real.sqrt_mul' b hc]
  refine le_trans (le_abs_self x) ?_
  exact Real.abs_le_sqrt h

/-! ### W5. A positive factor squared leaves a root: R29, R30 with R31, R32 -/
example (b c : ℝ) (hc : 0 < c) : Real.sqrt (c * (c * b)) = c * Real.sqrt b := by
  rw [← mul_assoc]
  rw [Real.sqrt_mul (mul_self_nonneg c)]
  rw [Real.sqrt_mul_self hc.le]

end H168Guide
