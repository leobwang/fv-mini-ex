/- Guide for M372 (The epipolar constraint and the essential matrix).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became. Entries
that change a hypothesis `h` use an unrelated goal `G`, and `g` finishes the example.
Part W: worked combinations on objects that are NOT the exercise's (2×2 matrices, other vectors).
Assumed: Lean basics.
-/
import Mathlib

open Matrix

namespace M372Guide

/-! # Part R · Reference entries -/

/-! ## Adding facts -/

/-! ### R1. `have h : T := proof` · context gains `h : T`; goal unchanged -/
example (T G : Prop) (t : T) (g : T → G) : G := by
  have h : T := t
  exact g h

/-! ## A vector equation, coordinate by coordinate -/

/-! ### R2. `cross_apply` · goal: the cross product → its three coordinates -/
example (a b : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop)
    (h : P ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]) : P (a ⨯₃ b) := by
  rw [cross_apply]
  exact h

/-! ### R3. `ext i` · goal `v = w` (vectors) → context gains `i`, goal is one coordinate -/
example (v w : Fin 3 → ℝ) (h : ∀ i, v i = w i) : v = w := by
  ext i
  exact h i

/-! ### R4. `fin_cases i` · context loses `i : Fin 3`; goal → one goal per value of `i`
`(fun i => i) ⟨0, ⋯⟩` is how Lean prints the index `0`. -/
example (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i
  exacts [h0, h1, h2]

/-! ## Evaluating one coordinate (`simp` does R8 by itself; name R5–R7) -/

/-! ### R5. `Matrix.mulVec` · goal: coordinate `i` of `M *ᵥ v` → row `i` of `M` dotted with `v` -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (i : Fin 3) (P : ℝ → Prop)
    (h : P (M i ⬝ᵥ v)) : P ((M *ᵥ v) i) := by
  simp only [Matrix.mulVec]
  exact h

/-! ### R6. `dotProduct` · goal: a dot product → a sum over the index -/
example (v w : Fin 3 → ℝ) (P : ℝ → Prop) (h : P (∑ i, v i * w i)) : P (v ⬝ᵥ w) := by
  simp only [dotProduct]
  exact h

/-! ### R7. `Fin.sum_univ_three` · goal: a sum over `Fin 3` → three terms -/
example (f : Fin 3 → ℝ) (P : ℝ → Prop) (h : P (f 0 + f 1 + f 2)) : P (∑ i, f i) := by
  rw [Fin.sum_univ_three]
  exact h

/-! ### R8. `simp [D]` · goal: a named matrix → its literal → the entry -/
def D (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, a]
example (a b : ℝ) (P : ℝ → Prop) (h : P b) : P (D a b 0 1) := by
  simp [D]
  exact h

/-! ### R9. `ring` · closes an identity that holds in every commutative ring -/
example (a b c d : ℝ) : -(a * b) + c * d = d * c - b * a := by
  ring

/-! ## The motion and the essential matrix -/

/-! ### R10. `add_sub_cancel_right` · `a + b - b = a` -/
example {V : Type} [AddGroup V] (a b : V) (P : V → Prop) (h : P a) : P (a + b - b) := by
  rw [add_sub_cancel_right]
  exact h

/-! ### R11. `rw [F]` · goal: a defined name with its arguments → its body -/
def F (M N : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := M * N
example (M N : Matrix (Fin 2) (Fin 2) ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ → Prop) (h : P (M * N)) :
    P (F M N) := by
  rw [F]
  exact h

/-! ### R12. `Matrix.mulVec_mulVec` · `M *ᵥ (N *ᵥ v) = (M * N) *ᵥ v`; right to left splits a product -/
example (M N : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop)
    (h : P (M *ᵥ (N *ᵥ v))) : P ((M * N) *ᵥ v) := by
  rw [← mulVec_mulVec]
  exact h

/-! ## Cross-product algebra -/

/-! ### R13. `map_sub` · goal: `u ⨯₃ ·` distributes over `-` (it is a linear map) -/
example (u v w : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop) (h : P (u ⨯₃ v - u ⨯₃ w)) :
    P (u ⨯₃ (v - w)) := by
  rw [map_sub]
  exact h

/-! ### R14. `cross_self` · `u ⨯₃ u = 0` -/
example (u : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop) (h : P 0) : P (u ⨯₃ u) := by
  rw [cross_self]
  exact h

/-! ### R15. `sub_zero` · `a - 0 = a` -/
example {V : Type} [AddGroup V] (a : V) (P : V → Prop) (h : P a) : P (a - 0) := by
  rw [sub_zero]
  exact h

/-! ### R16. `dot_cross_self` · `v ⬝ᵥ (u ⨯₃ v) = 0`: a cross product is perpendicular to its factors -/
example (u v : Fin 3 → ℝ) (P : ℝ → Prop) (h : P 0) : P (v ⬝ᵥ (u ⨯₃ v)) := by
  rw [dot_cross_self]
  exact h

/-! ## Taking the scale factors out of a hypothesis -/

/-! ### R17. `rw [e] at h` · context: `h` is rewritten; goal unchanged -/
example {α : Type} (a b : α) (Q : α → Prop) (G : Prop) (g : Q b → G) (e : a = b) (h : Q a) : G := by
  rw [e] at h
  exact g h

/-! ### R18. `Matrix.mulVec_smul` · `M *ᵥ (c • v) = c • (M *ᵥ v)` -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (v : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop)
    (h : P (c • (M *ᵥ v))) : P (M *ᵥ (c • v)) := by
  rw [mulVec_smul]
  exact h

/-! ### R19. `smul_dotProduct` · `(c • v) ⬝ᵥ w = c • (v ⬝ᵥ w)` -/
example (c : ℝ) (v w : Fin 3 → ℝ) (P : ℝ → Prop) (h : P (c • (v ⬝ᵥ w))) : P ((c • v) ⬝ᵥ w) := by
  rw [smul_dotProduct]
  exact h

/-! ### R20. `dotProduct_smul` · `v ⬝ᵥ (c • w) = c • (v ⬝ᵥ w)` -/
example (c : ℝ) (v w : Fin 3 → ℝ) (P : ℝ → Prop) (h : P (c • (v ⬝ᵥ w))) : P (v ⬝ᵥ (c • w)) := by
  rw [dotProduct_smul]
  exact h

/-! ### R21. `smul_eq_zero` at `h` · context: `c • a = 0` → `c = 0 ∨ a = 0` -/
example (c a : ℝ) (G : Prop) (g : c = 0 ∨ a = 0 → G) (h : c • a = 0) : G := by
  rw [smul_eq_zero] at h
  exact g h

/-! ### R22. `h.resolve_left ha` · from `h : A ∨ B` and `ha : ¬A`, a proof of `B` -/
example (A B G : Prop) (g : B → G) (ha : ¬A) (h : A ∨ B) : G := by
  have hB := h.resolve_left ha
  exact g hB

/-! ## Determinants -/

/-! ### R23. `Matrix.det_fin_three` · goal: a 3×3 determinant → its six products -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (P : ℝ → Prop)
    (h : P (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2
      + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0)) : P M.det := by
  rw [det_fin_three]
  exact h

/-! ### R24. `Matrix.det_mul` · `(M * N).det = M.det * N.det` -/
example (M N : Matrix (Fin 3) (Fin 3) ℝ) (P : ℝ → Prop) (h : P (M.det * N.det)) :
    P (M * N).det := by
  rw [det_mul]
  exact h

/-! ### R25. `zero_mul` · `0 * a = 0` -/
example (a : ℝ) (P : ℝ → Prop) (h : P 0) : P (0 * a) := by
  rw [zero_mul]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A matrix-times-vector equation by coordinates: R3, R4, then `simp` (R5–R8), then R9 -/
example (a b : ℝ) (v : Fin 2 → ℝ) : D a b *ᵥ v = ![b * v 1 + a * v 0, a * v 1 + b * v 0] := by
  ext i
  fin_cases i
  all_goals simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  all_goals ring

/-! ### W2. Without `Matrix.mulVec, dotProduct`, `simp` stops at `vecHead`, `vecTail` -/
example (a b : ℝ) (v : Fin 2 → ℝ) : (D a b *ᵥ v) 0 = b * v 1 + a * v 0 := by
  simp [D]
  simp [Matrix.vecHead, Matrix.vecTail]
  ring

/-! ### W3. Dropping a multiple of `u` from `u ⨯₃ ·`: a sum instead of a difference, then R14 -/
example (u v : Fin 3 → ℝ) : u ⨯₃ (v + u) = u ⨯₃ v := by
  rw [map_add]
  rw [cross_self]
  rw [add_zero]

/-! ### W4. Cancelling nonzero scale factors: R19, R20, R21, R21, R22, R22 -/
example (a b : ℝ) (v w : Fin 2 → ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (h : (a • v) ⬝ᵥ (b • w) = 0) :
    v ⬝ᵥ w = 0 := by
  rw [smul_dotProduct] at h
  rw [dotProduct_smul] at h
  rw [smul_eq_zero] at h
  rw [smul_eq_zero] at h
  exact (h.resolve_left ha).resolve_left hb

/-! ### W5. A singular factor makes the product singular: R1, R24, `rw [h]`, R25 -/
def N (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b * a, b * b]
example (a b : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) : (N a b * M).det = 0 := by
  have h : (N a b).det = 0 := by
    simp [N, det_fin_two]
    ring
  rw [det_mul]
  rw [h]
  rw [zero_mul]

end M372Guide
