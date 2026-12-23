/- Guide for M381 (Orthogonal maps scale cross products by their determinant).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became. In a step
that changes a hypothesis, the goal is `G` and `g : … → G` finishes the example.
Part W: worked combinations on objects that are NOT the exercise's (other sizes, other equations).
Assumed: Lean basics.
-/
import Mathlib

open Matrix

namespace M381Guide

/-! # Part R · Reference entries -/

/-! ## Adding facts and splitting into coordinates -/

/-! ### R1. `have h : T := proof` · context gains `h : T`; goal unchanged -/
example (T G : Prop) (t : T) (g : T → G) : G := by
  have h : T := t
  exact g h

/-! ### R2. `ext i` · goal: vector equation → equation at a coordinate `i`; context gains `i`
For matrices use two names: `ext i j`. -/
example (v w : Fin 3 → ℝ) (h : ∀ i, v i = w i) : v = w := by
  ext i
  exact h i

example (M N : Matrix (Fin 3) (Fin 3) ℝ) (h : ∀ i j, M i j = N i j) : M = N := by
  ext i j
  exact h i j

/-! ### R3. `fin_cases i` · goal list: one goal for each value `0, 1, 2` of `i` -/
example (P : Fin 3 → Prop) (h : ∀ i, P i) (i : Fin 3) : P i := by
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2

/-! ## Writing out both sides -/

/-! ### R4. `cross_apply` · goal: a cross product → its three coordinates -/
example (v w : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop)
    (h : P ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]) :
    P (v ⨯₃ w) := by
  rw [cross_apply]
  exact h

/-! ### R5. `Matrix.adjugate_fin_three` · goal: the adjugate → the 3×3 matrix of signed 2×2 minors -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (P : ℝ → Prop) (h : P (M 1 1 * M 2 2 - M 1 2 * M 2 1)) :
    P (M.adjugate 0 0) := by
  simp only [adjugate_fin_three, of_apply, cons_val]
  exact h

/-! ### R6. `Matrix.mulVec`, `dotProduct`, `Fin.sum_univ_three` · goal: `M *ᵥ v` → an explicit sum -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (i : Fin 3) (P : ℝ → Prop)
    (h : P (M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2)) : P ((M *ᵥ v) i) := by
  simp only [mulVec]
  simp only [dotProduct]
  simp only [Fin.sum_univ_three]
  exact h

/-! ### R7. `ring` · closes an equation that holds in every commutative ring -/
example (a b c d : ℝ) : a * b * (c * d) - b * c * (d * a) + a * (b + c) = a * c + b * a := by
  ring

/-! ## Orthogonality as an equation, and the adjugate -/

/-! ### R8. `Matrix.mem_orthogonalGroup_iff` · membership in O(n) → `M * Mᵀ = 1`
At a hypothesis (context) or at the goal. The primed lemma gives the other order, `Mᵀ * M = 1`. -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (G : Prop) (g : M * Mᵀ = 1 → G)
    (h : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : G := by
  rw [mem_orthogonalGroup_iff] at h
  exact g h

example (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M * Mᵀ = 1) :
    M ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [mem_orthogonalGroup_iff]
  exact h

/-! ### R9. `← Matrix.mul_one M` · goal: `M` → `M * 1`, room to insert a product that equals `1` -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ → Prop) (h : P (M * 1)) :
    P M := by
  rw [← Matrix.mul_one M]
  exact h

/-! ### R10. `← Matrix.mul_assoc` · goal: `L * (M * N)` → `L * M * N`, i.e. `(L * M) * N` -/
example (L M N : Matrix (Fin 3) (Fin 3) ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ → Prop)
    (h : P (L * M * N)) : P (L * (M * N)) := by
  rw [← Matrix.mul_assoc]
  exact h

/-! ### R11. `Matrix.adjugate_mul` · goal: `M.adjugate * M` → `M.det • 1` -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ → Prop) (h : P (M.det • 1)) :
    P (M.adjugate * M) := by
  rw [adjugate_mul]
  exact h

/-! ### R12. `Matrix.smul_mul` · goal: a scalar moves out of the left factor -/
example (c : ℝ) (M N : Matrix (Fin 3) (Fin 3) ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ → Prop)
    (h : P (c • (M * N))) : P (c • M * N) := by
  rw [Matrix.smul_mul]
  exact h

/-! ### R13. `Matrix.one_mul` · goal: the identity matrix disappears -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ → Prop) (h : P M) :
    P (1 * M) := by
  rw [Matrix.one_mul]
  exact h

/-! ## Determinants -/

/-! ### R14. `have h' := congrArg f h` · context gains `f a = f b` from `h : a = b` -/
example {α β : Type} (f : α → β) (a b : α) (G : Prop) (g : f a = f b → G) (h : a = b) : G := by
  have h' := congrArg f h
  exact g h'

/-! ### R15. `Matrix.det_mul` · `(M * N).det = M.det * N.det` -/
example (M N : Matrix (Fin 3) (Fin 3) ℝ) (P : ℝ → Prop) (h : P (M.det * N.det)) :
    P (M * N).det := by
  rw [det_mul]
  exact h

/-! ### R16. `Matrix.det_transpose` · `Mᵀ.det = M.det` -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (P : ℝ → Prop) (h : P M.det) : P Mᵀ.det := by
  rw [det_transpose]
  exact h

/-! ### R17. `Matrix.det_one` · the identity matrix has determinant `1` -/
example (P : ℝ → Prop) (h : P 1) : P (1 : Matrix (Fin 3) (Fin 3) ℝ).det := by
  rw [det_one]
  exact h

/-! ## Transposes and scalars -/

/-! ### R18. `Matrix.transpose_smul` · goal: a scalar moves out of a transpose -/
example (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ → Prop)
    (h : P (c • Mᵀ)) : P (c • M)ᵀ := by
  rw [transpose_smul]
  exact h

/-! ### R19. `Matrix.transpose_transpose` · goal: two transposes cancel -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ → Prop) (h : P M) :
    P Mᵀᵀ := by
  rw [transpose_transpose]
  exact h

/-! ### R20. `Matrix.smul_mulVec` · goal: a scalar moves out of `*ᵥ` -/
example (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop)
    (h : P (c • M *ᵥ v)) : P ((c • M) *ᵥ v) := by
  rw [smul_mulVec]
  exact h

/-! ### R21. `smul_smul` · goal: two scalars become one product -/
example (c d : ℝ) (v : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop) (h : P ((c * d) • v)) :
    P (c • d • v) := by
  rw [smul_smul]
  exact h

/-! ### R22. `one_smul` · goal: the scalar `1` disappears -/
example (v : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop) (h : P v) : P ((1 : ℝ) • v) := by
  rw [one_smul]
  exact h

/-! ## Rotations: reuse the general theorem -/

/-! ### R23. `Matrix.mem_specialOrthogonalGroup_iff` at `h` · context: SO(n) → O(n) and `det = 1` -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (G : Prop)
    (g : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ M.det = 1 → G)
    (h : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : G := by
  rw [mem_specialOrthogonalGroup_iff] at h
  exact g h

/-! ### R24. `rw [thm x hx.1]` · goal: rewrite with a theorem that has a hypothesis
`thm` needs a proof of `A x`; `hx.1` is the first half of `hx : A x ∧ B x`. -/
example {α : Type} (f g : α → ℝ) (A B : α → Prop) (thm : ∀ x, A x → f x = g x) (x : α)
    (hx : A x ∧ B x) (P : ℝ → Prop) (h : P (g x)) : P (f x) := by
  rw [thm x hx.1]
  exact h

/-! ## Two vectors that differ -/

/-! ### R25. `have h' := congrFun h i` · context gains the equation at coordinate `i` -/
example (v w : Fin 3 → ℝ) (i : Fin 3) (G : Prop) (g : v i = w i → G) (h : v = w) : G := by
  have h' := congrFun h i
  exact g h'

/-! ### R26. `simp [names] at h` · context: unfolds the names in `h` and computes
Give it `Matrix.mulVec_diagonal`: coordinate `i` of `diagonal d *ᵥ v` is `d i * v i`. -/
example (d v : Fin 3 → ℝ) (i : Fin 3) (G : Prop) (g : d i * v i = 5 → G)
    (h : (diagonal d *ᵥ v) i = 5) : G := by
  simp only [mulVec_diagonal] at h
  exact g h

/-! ### R27. `norm_num at h` · closes the goal when `h` is a false equation between numbers -/
example (G : Prop) (h : (2 : ℝ) * 3 = 5) : G := by
  norm_num at h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A vector equation by coordinates: R2, R3, `simp` with R4, R7 -/
example (v w : Fin 3 → ℝ) (c : ℝ) : v ⨯₃ (w + c • v) = v ⨯₃ w := by
  ext i
  fin_cases i <;> simp [cross_apply]
  · ring
  · ring
  · ring

/-! ### W2. The adjugate from the other side: `K * N = 1` determines `N.adjugate`
The mirror image of R9–R13: the `1` goes on the left, and `mul_adjugate` is `N * N.adjugate = N.det • 1`. -/
example (N K : Matrix (Fin 2) (Fin 2) ℝ) (h : K * N = 1) : N.adjugate = N.det • K := by
  rw [← Matrix.one_mul N.adjugate]
  rw [← h]
  rw [Matrix.mul_assoc]
  rw [mul_adjugate]
  rw [Matrix.mul_smul]
  rw [Matrix.mul_one]

/-! ### W3. A matrix equation gives an equation of determinants: R14, R15, R17 -/
example (N K : Matrix (Fin 2) (Fin 2) ℝ) (h : N * K = 1) : N.det * K.det = 1 := by
  have h' := congrArg det h
  rw [det_mul] at h'
  rw [det_one] at h'
  exact h'

/-- The mirror of the plane that flips the first coordinate. W4 and W5 use it by name. -/
def F : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 1]

/-! ### W4. A matrix equation, entry by entry: `rw [F]` unfolds the name, then R2, R3, `simp` -/
example : F * F = 1 := by
  rw [F]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-! ### W5. Two vectors differ because one coordinate does: `intro h`, R25, R26 with `F`, R27 -/
example : F *ᵥ ![1, 0] ≠ ![1, 0] := by
  intro h
  have h0 := congrFun h 0
  simp [F, mulVec_diagonal] at h0
  norm_num at h0

end M381Guide
