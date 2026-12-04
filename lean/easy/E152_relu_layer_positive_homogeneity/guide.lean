/- Guide for E152 (A bias-free ReLU layer is positively homogeneous).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a doubling layer, `max t 1`).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

open Matrix

namespace E152Guide

/-! # Part R · Reference entries -/

/-! ## Vectors: one coordinate at a time -/

/-! ### R1. `funext i` · goal `f = g` between functions → context gains `i`, goal `f i = g i`
A vector `Fin m → ℝ` is a function, so two vectors are equal when every coordinate is. -/
example {m : ℕ} (f g : Fin m → ℝ) (h : ∀ i, f i = g i) : f = g := by
  funext i
  exact h i

/-! ### R2. `unfold D₁ D₂` · goal: each name → its body
A body `fun i => …` applied to `i` is computed (beta-reduced); where the name is not applied to a
coordinate, the `fun` stays. -/
def double (t : ℝ) : ℝ := 2 * t
def doubleAll {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i => double (x i)
example {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (c : ℝ) (P : ℝ → (Fin n → ℝ) → Prop)
    (h : P (2 * x i) (c • fun i => 2 * x i)) : P (doubleAll x i) (c • doubleAll x) := by
  unfold doubleAll double
  exact h

/-! ## Scalars and matrix-vector products -/

/-! ### R3. `Matrix.mulVec_smul` · `M *ᵥ (b • v) = b • (M *ᵥ v)` · goal: the scalar moves out
Lean prints `M *ᵥ (b • v)` as `M *ᵥ b • v` and `b • (M *ᵥ v)` as `b • M *ᵥ v`. -/
example {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (b : ℝ) (v : Fin n → ℝ)
    (P : (Fin m → ℝ) → Prop) (h : P (b • (M *ᵥ v))) : P (M *ᵥ (b • v)) := by
  rw [Matrix.mulVec_smul]
  exact h

/-! ### R4. `Pi.smul_apply` · `(a • f) i = a • f i` · goal: coordinate of a scaled vector -/
example {ι : Type} (a : ℝ) (f : ι → ℝ) (i : ι) (P : ℝ → Prop) (h : P (a • f i)) :
    P ((a • f) i) := by
  rw [Pi.smul_apply]
  exact h

/-! ### R5. `smul_eq_mul` · `a • b = a * b` · goal: a scalar times a number is a product -/
example (a b : ℝ) (P : ℝ → Prop) (h : P (a * b)) : P (a • b) := by
  rw [smul_eq_mul]
  exact h

/-! ## `max` and zero -/

/-! ### R6. `mul_max_of_nonneg` · `0 ≤ a → a * max b c = max (a * b) (a * c)` · goal
Its arguments are `b c ha`: write `rw [mul_max_of_nonneg _ _ ha]`. -/
example (a b c : ℝ) (ha : 0 ≤ a) (P : ℝ → Prop) (h : P (max (a * b) (a * c))) :
    P (a * max b c) := by
  rw [mul_max_of_nonneg _ _ ha]
  exact h

/-! ### R7. `mul_zero` · `a * 0 = 0` · goal -/
example (a : ℝ) (P : ℝ → Prop) (h : P 0) : P (a * 0) := by
  rw [mul_zero]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A doubling layer commutes with scaling: R1, R2, R4, R5, then `ring` -/
example {n : ℕ} (x : Fin n → ℝ) (c : ℝ) : doubleAll (c • x) = c • doubleAll x := by
  funext i
  unfold doubleAll double
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-! ### W2. A scaled input through a matrix, one coordinate: R3, R4, R5 -/
example {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (c : ℝ) (i : Fin m) :
    (M *ᵥ (c • v)) i = c * (M *ᵥ v) i := by
  rw [Matrix.mulVec_smul]
  rw [Pi.smul_apply]
  rw [smul_eq_mul]

/-! ### W3. `c` into a `max` whose second argument is `1`: R6, then `mul_one` -/
example (c t : ℝ) (hc : 0 ≤ c) : c * max t 1 = max (c * t) c := by
  rw [mul_max_of_nonneg _ _ hc]
  rw [mul_one]

end E152Guide
