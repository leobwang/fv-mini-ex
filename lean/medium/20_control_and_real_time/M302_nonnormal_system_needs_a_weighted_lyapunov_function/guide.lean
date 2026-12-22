/- Guide for M302 (A non-normal system needs a weighted Lyapunov function).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`G` stands for "the rest of your goal": the step changes only the part shown inside `G (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (other matrices, other squares).
Assumed: Lean basics.
-/
import Mathlib

open Matrix

namespace M302Guide

/-! # Part R · Reference entries -/

/-! ## Choosing a vector -/

/-! ### R1. `refine ⟨![a, b], ?_⟩` · goal: `∃ x, …` → the same statement about the vector you chose -/
example (G : (Fin 2 → ℝ) → Prop) (a b : ℝ) (h : G ![a, b]) : ∃ x, G x := by
  refine ⟨![a, b], ?_⟩
  exact h

/-! ## From matrices and vectors to numbers (one `simp` call does R2–R6) -/

/-! ### R2. Unfold a definition: `simp only [D]` · goal: the name `D` → its body -/
def D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]
example (G : Matrix (Fin 2) (Fin 2) ℝ → Prop) (h : G !![1, 2; 3, 4]) : G D := by
  simp only [D]
  exact h

/-! ### R3. `dotProduct` · goal: `v ⬝ᵥ w` → a sum of products -/
example (v w : Fin 2 → ℝ) (G : ℝ → Prop) (h : G (∑ i, v i * w i)) : G (v ⬝ᵥ w) := by
  simp only [dotProduct]
  exact h

/-! ### R4. `Matrix.mulVec` · goal: entry `i` of `M *ᵥ v` → row `i` of `M`, dot `v` -/
example (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (i : Fin 2) (G : ℝ → Prop)
    (h : G ((fun j => M i j) ⬝ᵥ v)) : G ((M *ᵥ v) i) := by
  simp only [Matrix.mulVec]
  exact h

/-! ### R5. `Fin.sum_univ_two` · goal: a sum over `Fin 2` → two terms -/
example (f : Fin 2 → ℝ) (G : ℝ → Prop) (h : G (f 0 + f 1)) : G (∑ i, f i) := by
  simp only [Fin.sum_univ_two]
  exact h

/-! ### R6. Entries of literals `!![a, b; c, d] i j` and `![a, b] i` · goal: the entry itself -/
example (a b c d : ℝ) (G : ℝ → ℝ → Prop) (h : G c b) : G (!![a, b; c, d] 1 0) (![a, b] 1) := by
  simp
  exact h

/-! ## Inequalities between polynomials -/

/-! ### R7. `sq_nonneg a` · the fact `0 ≤ a ^ 2`, for any real `a` -/
example (a : ℝ) (T : Prop) (t : 0 ≤ a ^ 2 → T) : T := by
  have h := sq_nonneg a
  exact t h

/-! ### R8. `nlinarith [fact, …]` · closes a polynomial inequality that follows from the facts -/
example (a b : ℝ) : 6 * a * b ≤ a ^ 2 + 9 * b ^ 2 := by
  nlinarith [sq_nonneg (a - 3 * b)]

/-! ### R9. `ring` · closes an identity between polynomials -/
example (a b : ℝ) : a * a + b * (5 * b) = a ^ 2 + 5 * b ^ 2 := by
  ring

/-! ### R10. `positivity` · closes `0 < e`; it finds facts `a ≠ 0` in the context by itself -/
example (a b : ℝ) (ha : a ≠ 0) : 0 < 5 * a ^ 2 + b ^ 2 := by
  positivity

/-! ## Using `x ≠ 0` -/

/-! ### R11. `by_cases h : a = 0` · one goal → two; the context gains `a = 0`, then `¬a = 0` -/
example (a : ℝ) (T : Prop) (t : a = 0 → T) (f : ¬a = 0 → T) : T := by
  by_cases h : a = 0
  · exact t h
  · exact f h

/-! ### R12. `intro h` on `a ≠ 0` · context gains `h : a = 0`; goal → `False` -/
example (a : ℝ) (f : a = 0 → False) : a ≠ 0 := by
  intro h
  exact f h

/-! ### R13. `apply hv` with `hv : v ≠ 0` · goal: `False` → `v = 0` -/
example (v : Fin 2 → ℝ) (hv : v ≠ 0) (h : v = 0) : False := by
  apply hv
  exact h

/-! ### R14. `ext i` on vectors · context gains `i`; goal `v = w` → `v i = w i` -/
example (v w : Fin 2 → ℝ) (h : ∀ i, v i = w i) : v = w := by
  ext i
  exact h i

/-! ### R15. `fin_cases i` · context loses `i : Fin 2`; goal → one goal per value of `i`
`(fun i => i) ⟨0, ⋯⟩` is how Lean prints the index `0`; `exact` sees through it. -/
example (v w : Fin 2 → ℝ) (h0 : v 0 = w 0) (h1 : v 1 = w 1) (i : Fin 2) : v i = w i := by
  fin_cases i
  · exact h0
  · exact h1

/-! # Part W · Worked combinations (not the exercise's objects) -/

def N : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
def K : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 3]

/-! ### W1. A weighted energy as a polynomial: one `simp` with R2–R6, then `ring` -/
example (x : Fin 2 → ℝ) : x ⬝ᵥ (K *ᵥ x) = 2 * x 0 ^ 2 + 3 * x 1 ^ 2 := by
  simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-! ### W2. Without R3–R5 in the list, `simp` stops at `vecHead x`, which `ring` cannot read -/
example (x : Fin 2 → ℝ) : x ⬝ᵥ (K *ᵥ x) = 2 * x 0 ^ 2 + 3 * x 1 ^ 2 := by
  simp [K]
  simp [Matrix.vecHead, Matrix.vecTail]
  ring

/-! ### W3. An energy inequality along one step `x ↦ N *ᵥ x`: `simp`, then `nlinarith` with squares -/
example (x : Fin 2 → ℝ) : (N *ᵥ x) ⬝ᵥ (K *ᵥ (N *ᵥ x)) ≤ x ⬝ᵥ (K *ᵥ x) := by
  simp [N, K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-! ### W4. Finding the square: "right side minus left side" is `(a - 3 * b) ^ 2`, so R8 needs that one -/
example (a b : ℝ) : a ^ 2 + 9 * b ^ 2 - 6 * a * b = (a - 3 * b) ^ 2 := by
  ring

/-! ### W5. A named state: `simp` may leave a true inequality between numbers; `norm_num` closes it -/
example : ∃ x : Fin 2 → ℝ, x ⬝ᵥ x < x ⬝ᵥ (K *ᵥ x) := by
  refine ⟨![1, 2], ?_⟩
  simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

end M302Guide
