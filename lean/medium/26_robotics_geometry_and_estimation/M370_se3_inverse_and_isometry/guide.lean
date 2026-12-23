/- Guide for M370 (SE(3) inverse, and rigid motions preserve geometry).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (2×2 matrices; in W3, two matrices
`N` and `K` with `Nᵀ * K = 1`).
Assumed: Lean basics.
-/
import Mathlib

open Matrix

namespace M370Guide

/-! # Part R · Reference entries -/

/-! ## Adding facts and unfolding -/

/-! ### R1. `have h : T := proof` · context gains `h : T`; goal unchanged -/
example (T G : Prop) (t : T) (g : T → G) : G := by
  have h : T := t
  exact g h

/-! ### R2. `simp only [S.f, S.g]` · goal: defined names → their bodies; fields of `⟨_, _⟩` are read off -/
structure Line where
  a : ℝ
  b : ℝ
def Line.eval (l : Line) (x : ℝ) : ℝ := l.a * x + l.b
def Line.swap (l : Line) : Line := ⟨l.b, l.a⟩
example (l : Line) (x : ℝ) (P : ℝ → Prop) (h : P (l.b * x + l.a)) : P (l.swap.eval x) := by
  simp only [Line.eval, Line.swap]
  exact h

/-! ## The group law seen through the cast `↑` -/

/-! ### R3. `Submonoid.coe_mul` · `↑(a * b) = ↑a * ↑b`; right to left moves `*` inside the cast -/
example {M : Type} [Monoid M] (S : Submonoid M) (a b : S) (P : M → Prop) (h : P ↑(a * b)) :
    P (↑a * ↑b) := by
  rw [← Submonoid.coe_mul]
  exact h

/-! ### R4. `inv_mul_cancel` · `a⁻¹ * a = 1` in a group -/
example {G : Type} [Group G] (a : G) (P : G → Prop) (h : P 1) : P (a⁻¹ * a) := by
  rw [inv_mul_cancel]
  exact h

/-! ### R5. `mul_inv_cancel` · `a * a⁻¹ = 1` in a group -/
example {G : Type} [Group G] (a : G) (P : G → Prop) (h : P 1) : P (a * a⁻¹) := by
  rw [mul_inv_cancel]
  exact h

/-! ### R6. `Submonoid.coe_one` · the cast of the group's `1` is the matrix `1` -/
example {M : Type} [Monoid M] (S : Submonoid M) (P : M → Prop) (h : P 1) : P ↑(1 : S) := by
  rw [Submonoid.coe_one]
  exact h

/-! ## Matrix times vector -/

/-! ### R7. `Matrix.mulVec_add` · goal: `M` distributes over `+` -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (v w : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop)
    (h : P (M *ᵥ v + M *ᵥ w)) : P (M *ᵥ (v + w)) := by
  rw [mulVec_add]
  exact h

/-! ### R8. `Matrix.mulVec_neg` · goal: `-` moves out of the product -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop)
    (h : P (-(M *ᵥ v))) : P (M *ᵥ -v) := by
  rw [mulVec_neg]
  exact h

/-! ### R9. `Matrix.mulVec_mulVec` · goal: two matrices applied in turn → one product matrix -/
example (M N : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop)
    (h : P ((M * N) *ᵥ v)) : P (M *ᵥ (N *ᵥ v)) := by
  rw [mulVec_mulVec]
  exact h

/-! ### R10. `Matrix.one_mulVec` · goal: the identity matrix disappears -/
example (v : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop) (h : P v) :
    P ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) := by
  rw [one_mulVec]
  exact h

/-! ## Cancelling a translation -/

/-! ### R11. `add_neg_cancel_right` · `a + b + -b = a` -/
example {V : Type} [AddGroup V] (a b : V) (P : V → Prop) (h : P a) : P (a + b + -b) := by
  rw [add_neg_cancel_right]
  exact h

/-! ### R12. `neg_add_cancel_right` · `a + -b + b = a` -/
example {V : Type} [AddGroup V] (a b : V) (P : V → Prop) (h : P a) : P (a + -b + b) := by
  rw [neg_add_cancel_right]
  exact h

/-! ## Orthogonality out of the subtype -/

/-! ### R13. `have hU := U.property` · context gains the membership proof that `U` carries -/
example {M : Type} [Monoid M] (S : Submonoid M) (U : S) (G : Prop) (g : (U : M) ∈ S → G) : G := by
  have hU := U.property
  exact g hU

/-! ### R14. `Matrix.mem_specialOrthogonalGroup_iff` at `h` · context: SO(n) → O(n) and `det = 1` -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (G : Prop)
    (g : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ M.det = 1 → G)
    (h : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : G := by
  rw [mem_specialOrthogonalGroup_iff] at h
  exact g h

/-! ### R15. `Matrix.mem_orthogonalGroup_iff'` at `h` · context: O(n) → `Mᵀ * M = 1`
Without the prime you get the other order, `M * Mᵀ = 1`. -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (Q G : Prop) (g : Mᵀ * M = 1 ∧ Q → G)
    (h : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ Q) : G := by
  rw [mem_orthogonalGroup_iff'] at h
  exact g h

/-! ## Displacements -/

/-! ### R16. `add_sub_add_right_eq_sub` · `a + c - (b + c) = a - b` -/
example {V : Type} [AddGroup V] (a b c : V) (P : V → Prop) (h : P (a - b)) :
    P (a + c - (b + c)) := by
  rw [add_sub_add_right_eq_sub]
  exact h

/-! ### R17. `Matrix.mulVec_sub` · `M *ᵥ (v - w) = M *ᵥ v - M *ᵥ w`; right to left factors `M` out -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (v w : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop)
    (h : P (M *ᵥ (v - w))) : P (M *ᵥ v - M *ᵥ w) := by
  rw [← mulVec_sub]
  exact h

/-! ## Dot products -/

/-! ### R18. `Matrix.dotProduct_mulVec` · goal: `M` moves from the right vector to the left one -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (v w : Fin 3 → ℝ) (P : ℝ → Prop)
    (h : P ((v ᵥ* M) ⬝ᵥ w)) : P (v ⬝ᵥ (M *ᵥ w)) := by
  rw [dotProduct_mulVec]
  exact h

/-! ### R19. `Matrix.vecMul_mulVec` · goal: `(M *ᵥ v) ᵥ* N` → `v ᵥ* (Mᵀ * N)` -/
example (M N : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop)
    (h : P (v ᵥ* (Mᵀ * N))) : P ((M *ᵥ v) ᵥ* N) := by
  rw [vecMul_mulVec]
  exact h

/-! ### R20. `Matrix.vecMul_one` · goal: the identity matrix disappears on the right -/
example (v : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop) (h : P v) :
    P (v ᵥ* (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  rw [vecMul_one]
  exact h

/-! ### R21. `rw [hd]` with `hd : ∀ x, f x = g x` · goal: Lean picks `x` from the first match only
A second `rw [hd]` picks the next one. -/
example (f g : ℝ → ℝ) (a b : ℝ) (P : ℝ → ℝ → Prop) (hd : ∀ x, f x = g x) (h : P (g a) (g b)) :
    P (f a) (f b) := by
  rw [hd]
  rw [hd]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The matrix fact for a cast inverse: R3, R4, R6 -/
example (U : Matrix.orthogonalGroup (Fin 2) ℝ) :
    ((U⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
      * (U : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  rw [← Submonoid.coe_mul]
  rw [inv_mul_cancel]
  rw [Submonoid.coe_one]

/-! ### W2. Using such a fact `h` on vectors: R7, R9, `rw [h]`, R10 -/
example (U : Matrix.orthogonalGroup (Fin 2) ℝ) (v w : Fin 2 → ℝ)
    (h : ((U⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
      * (U : Matrix (Fin 2) (Fin 2) ℝ) = 1) :
    ((U⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        ((U : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v + w)
      = v + ((U⁻¹ : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w := by
  rw [mulVec_add]
  rw [mulVec_mulVec]
  rw [h]
  rw [one_mulVec]

/-! ### W3. Two matrices in a dot product meet as `Nᵀ * K`: R18, R19, `rw [h]`, R20 -/
example (N K : Matrix (Fin 2) (Fin 2) ℝ) (v w : Fin 2 → ℝ) (h : Nᵀ * K = 1) :
    (N *ᵥ v) ⬝ᵥ (K *ᵥ w) = v ⬝ᵥ w := by
  rw [dotProduct_mulVec]
  rw [vecMul_mulVec]
  rw [h]
  rw [vecMul_one]

end M370Guide
