/- Guide for M371 (Unit quaternions: rotation matrix, composition, kernel {1, -1}).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became. In an entry
that changes the context, `G` is the goal and `g` shows what the context gained.
Part W: worked combinations on objects that are NOT the exercise's: `N a b`, a 2×2 matrix that rotates and
scales the plane, and `S a b`, its square.
Assumed: Lean basics.
-/
import Mathlib

open Matrix Quaternion

namespace M371Guide

/-! # Part R · Reference entries -/

/-! ## Facts and coordinates -/

/-! ### R1. `have h : T := proof` · context gains `h : T`; goal unchanged -/
example (T G : Prop) (t : T) (g : T → G) : G := by
  have h : T := t
  exact g h

/-! ### R2. `Quaternion.normSq_def'` · goal: `normSq x` → the sum of the four squared coordinates
With `at h` it rewrites the hypothesis `h` instead. -/
example (x : ℍ[ℝ]) (P : ℝ → Prop) (h : P (x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2)) :
    P (normSq x) := by
  rw [normSq_def']
  exact h

/-! ## Matrix equation → entries -/

/-! ### R3. `ext i j` (lemma `Matrix.ext`) · goal `M = N` → context gains `i j`, goal is one entry -/
example {α : Type} (M N : Matrix (Fin 3) (Fin 3) α) (h : ∀ i j, M i j = N i j) : M = N := by
  ext i j
  exact h i j

/-! ### R4. `fin_cases i` · context loses `i : Fin 3`; goal → one goal per value of `i`
`(fun i => i) ⟨0, ⋯⟩` is how Lean prints the index `0`. -/
example (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i
  exacts [h0, h1, h2]

/-! ## Evaluating one entry -/

/-! ### R5. Unfold a definition: `simp only [D]` · goal: `D x` → its body
`simp [D]` does this and then simplifies the result. -/
def D (x : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![x, 2, 3; 4, x, 6; 7, 8, x]
example (x : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ → Prop) (h : P !![x, 2, 3; 4, x, 6; 7, 8, x]) :
    P (D x) := by
  simp only [D]
  exact h

/-! ### R6. `Matrix.transpose_apply` · goal: entry `(i, j)` of `Mᵀ` → entry `(j, i)` of `M` -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) (P : ℝ → Prop) (h : P (M j i)) : P (Mᵀ i j) := by
  rw [Matrix.transpose_apply]
  exact h

/-! ### R7. `Matrix.mul_apply` · goal: entry of a product → a sum over the middle index -/
example (M N : Matrix (Fin 3) (Fin 3) ℝ) (i k : Fin 3) (P : ℝ → Prop)
    (h : P (∑ j, M i j * N j k)) : P ((M * N) i k) := by
  rw [Matrix.mul_apply]
  exact h

/-! ### R8. `Fin.sum_univ_three` · goal: a sum over `Fin 3` → three terms -/
example (f : Fin 3 → ℝ) (P : ℝ → Prop) (h : P (f 0 + f 1 + f 2)) : P (∑ i, f i) := by
  rw [Fin.sum_univ_three]
  exact h

/-! ### R9. `Matrix.smul_apply`, `smul_eq_mul` · goal: entry of `r • M` → `r * (entry of M)` -/
example (r : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) (P : ℝ → Prop) (h : P (r * M i j)) :
    P ((r • M) i j) := by
  rw [Matrix.smul_apply]
  rw [smul_eq_mul]
  exact h

/-! ### R10. `ring` · closes an identity of commutative rings; it does not use hypotheses -/
example (x y : ℝ) : (x + y) * (x - y) + y * y = x ^ 2 := by
  ring

/-! ### R11. `Matrix.det_fin_three` · goal: a 3×3 determinant → six products of entries -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (P : ℝ → Prop)
    (h : P (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2
      + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0)) : P M.det := by
  rw [Matrix.det_fin_three]
  exact h

/-! ## Membership in SO(3) -/

/-! ### R12. `Matrix.mem_specialOrthogonalGroup_iff` · goal: SO(3) → O(3) and `det = 1` -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (h : M ∈ orthogonalGroup (Fin 3) ℝ ∧ M.det = 1) :
    M ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff]
  exact h

/-! ### R13. `Matrix.mem_orthogonalGroup_iff'` · goal: O(3) → `Mᵀ * M = 1`
Without the prime you get the other order, `M * Mᵀ = 1`. -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (Q : Prop) (h : Mᵀ * M = 1 ∧ Q) :
    M ∈ orthogonalGroup (Fin 3) ℝ ∧ Q := by
  rw [mem_orthogonalGroup_iff']
  exact h

/-! ### R14. `one_pow` · goal: `1 ^ n` → `1` -/
example (n : ℕ) (P : ℝ → Prop) (h : P 1) : P (1 ^ n) := by
  rw [one_pow]
  exact h

/-! ### R15. `one_smul` · goal: `1 • M` → `M` -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ → Prop) (h : P M) :
    P ((1 : ℝ) • M) := by
  rw [one_smul]
  exact h

/-! ## Coordinates of quaternions -/

/-! ### R16. `Quaternion.re_mul` (also `imI_mul`, `imJ_mul`, `imK_mul`) · goal: a coordinate of `x * y` -/
example (x y : ℍ[ℝ]) (P : ℝ → Prop)
    (h : P (x.re * y.re - x.imI * y.imI - x.imJ * y.imJ - x.imK * y.imK)) : P (x * y).re := by
  rw [re_mul]
  exact h

/-! ### R17. `Quaternion.imI_neg` (also `re_neg`, …), then `neg_mul_neg` · goal: two signs cancel -/
example (x : ℍ[ℝ]) (P : ℝ → Prop) (h : P (x.imI * x.imJ)) : P ((-x).imI * (-x).imJ) := by
  rw [imI_neg, imJ_neg]
  rw [neg_mul_neg]
  exact h

/-! ## From a matrix equation back to numbers -/

/-! ### R18. `Matrix.one_apply_eq` · goal: a diagonal entry of the identity matrix → `1` -/
example (i : Fin 3) (P : ℝ → Prop) (h : P 1) : P ((1 : Matrix (Fin 3) (Fin 3) ℝ) i i) := by
  rw [one_apply_eq]
  exact h

/-! ### R19. `simp [D] at h` · context: an entry of a named matrix in `h` → its formula -/
example (x : ℝ) (G : Prop) (g : x = 5 → G) (h : D x 1 1 = 5) : G := by
  simp [D] at h
  exact g h

/-! ### R20. `nlinarith` · closes `y = 0` when the hypotheses force `y ^ 2 = 0` (up to other squares) -/
example (x y z : ℝ) (h1 : x ^ 2 + y ^ 2 + z ^ 2 = 1) (h2 : x ^ 2 - y ^ 2 - z ^ 2 = 1) : y = 0 := by
  nlinarith

/-! ### R21. `linarith` · closes a goal that is a linear combination of hypotheses
It evaluates `0 ^ 2` and treats `x ^ 2` as one unknown. -/
example (x : ℝ) (h : x ^ 2 + 0 ^ 2 = 4) : x ^ 2 = 4 := by
  linarith

/-! ### R22. `sq_eq_one_iff` at `h` · context: `x ^ 2 = 1` → `x = 1 ∨ x = -1` -/
example (x : ℝ) (G : Prop) (g : x = 1 ∨ x = -1 → G) (h : x ^ 2 = 1) : G := by
  rw [sq_eq_one_iff] at h
  exact g h

/-! ### R23. `rcases h with h | h` · one goal → two goals, one per side of the `∨` -/
example (A B G : Prop) (f : A → G) (g : B → G) (h : A ∨ B) : G := by
  rcases h with h | h
  · exact f h
  · exact g h

/-! ### R24. `ext` on quaternions (lemma `Quaternion.ext`) · goal `x = y` → four coordinate goals -/
example (x y : ℍ[ℝ]) (ha : x.re = y.re) (hb : x.imI = y.imI) (hc : x.imJ = y.imJ)
    (hd : x.imK = y.imK) : x = y := by
  ext
  exacts [ha, hb, hc, hd]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- Rotates the plane and scales it by `√(a² + b²)`. -/
def N (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, -b; b, a]

/-! ### W1. The identity, for any `a` and `b`: R3, R4, then `simp` with R5, R7 and a sum lemma, R10 -/
example (a b : ℝ) : (N a b)ᵀ * N a b = (a ^ 2 + b ^ 2) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

/-! ### W2. Substituting the hypothesis into such an identity `h`: R13, `rw [h]`, `rw [hab]`, R15 -/
example (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (h : (N a b)ᵀ * N a b = (a ^ 2 + b ^ 2) • 1) :
    N a b ∈ orthogonalGroup (Fin 2) ℝ := by
  rw [mem_orthogonalGroup_iff']
  rw [h]
  rw [hab]
  rw [one_smul]

/-! ### W3. A matrix equation read at one entry: R18, then R19 -/
example (a b : ℝ) (h : N a b = 1) : N a b 0 0 = 1 := by
  rw [h]
  rw [one_apply_eq]
example (a b : ℝ) (h0 : N a b 0 0 = 1) : a = 1 := by
  simp [N] at h0
  exact h0

/-! ### W4. Which angles give the identity? R19, then R20, `rw` at `hab`, R21, R22
`S a b` is the square of `N a b`: with `a = cos t`, `b = sin t` it is the rotation by `2t`. -/
def S (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a ^ 2 - b ^ 2, -(2 * a * b); 2 * a * b, a ^ 2 - b ^ 2]
example (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (h0 : S a b 0 0 = 1) : (a = 1 ∨ a = -1) ∧ b = 0 := by
  simp [S] at h0
  have hb : b = 0 := by nlinarith
  rw [hb] at hab
  have ha : a ^ 2 = 1 := by linarith
  rw [sq_eq_one_iff] at ha
  exact ⟨ha, hb⟩

/-! ### W5. Comparing coordinates after `ext`: R24, then `simp` with the coordinate facts -/
example (x : ℍ[ℝ]) (ha : x.re = 0) (hb : x.imI = 0) (hc : x.imJ = 0) (hd : x.imK = 0) : x = 0 := by
  ext <;> simp [ha, hb, hc, hd]

end M371Guide
