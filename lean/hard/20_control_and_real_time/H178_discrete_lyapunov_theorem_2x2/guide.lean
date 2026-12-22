/- Guide for H178 (Discrete Lyapunov theorem for 2x2 systems).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`G` stands for "the rest of your goal": the step changes only the part shown inside `G (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became. Entries
that change the context have an arbitrary goal `T` and a `t : … → T` that uses the new fact.
Part W: worked combinations on objects that are NOT the exercise's (other matrices `K`, `N`, a scalar
sequence, a tank that leaks).
Assumed: Lean basics.
-/
import Mathlib

open Matrix Filter Topology

namespace H178Guide

/-! # Part R · Reference entries -/

/-! ## Entries, determinants and quadratic forms -/

/-! ### R1. `congrFun (congrFun e i) j` · context gains one entry of a matrix equation `e`
`Kᵀ 0 1` is `K 1 0` by definition, so you may write the statement without `ᵀ`. -/
example (K : Matrix (Fin 2) (Fin 2) ℝ) (e : Kᵀ = K) (T : Prop) (t : K 1 0 = K 0 1 → T) : T := by
  have h : K 1 0 = K 0 1 := congrFun (congrFun e 0) 1
  exact t h

/-! ### R2. `rw [Matrix.det_fin_two] at h` · context: a 2x2 determinant → its entries -/
example (K : Matrix (Fin 2) (Fin 2) ℝ) (T : Prop) (t : 0 < K 0 0 * K 1 1 - K 0 1 * K 1 0 → T)
    (h : 0 < K.det) : T := by
  rw [Matrix.det_fin_two] at h
  exact t h

/-! ### R3. `by_contra h` · context gains the negated goal; goal → `False` -/
example (a : ℝ) (f : ¬0 < a → False) : 0 < a := by
  by_contra h
  exact f h

/-! ### R4. `nlinarith [fact, …]` · closes a polynomial inequality, or `False`, from the facts and hypotheses -/
example (a b : ℝ) : 6 * a * b ≤ a ^ 2 + 9 * b ^ 2 := by
  nlinarith [sq_nonneg (a - 3 * b)]

/-! ### R5. `simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]` · goal: vectors → coordinates -/
example (K : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) (G : ℝ → Prop)
    (h : G (u 0 * (K 0 0 * v 0 + K 0 1 * v 1) + u 1 * (K 1 0 * v 0 + K 1 1 * v 1))) :
    G (u ⬝ᵥ (K *ᵥ v)) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  exact h

/-! ### R6. `refine ⟨a, b, ha, hb, ?_⟩` · goal: `∃ x y, …` → the last part, for the numbers you chose -/
example (a b : ℝ) (G : ℝ → ℝ → Prop) (ha : 0 < a) (hb : 0 < b) (h : G a b) :
    ∃ x y, 0 < x ∧ 0 < y ∧ G x y := by
  refine ⟨a, b, ha, hb, ?_⟩
  exact h

/-! ### R7. `add_pos ha hb`, `div_pos ha hb` · the facts `0 < a + b` and `0 < a / b` -/
example (a b : ℝ) (T : Prop) (t : 0 < a + b → 0 < a / b → T) (ha : 0 < a) (hb : 0 < b) : T := by
  have h1 := add_pos ha hb
  have h2 := div_pos ha hb
  exact t h1 h2

/-! ### R8. `rw [div_mul_eq_mul_div]` · goal: `a / b * m` → `a * m / b` -/
example (a b m : ℝ) (G : ℝ → Prop) (h : G (a * m / b)) : G (a / b * m) := by
  rw [div_mul_eq_mul_div]
  exact h

/-! ### R9. `rw [div_le_iff₀ hb]` · goal: `a / b ≤ m` → `a ≤ m * b` -/
example (a b m : ℝ) (hb : 0 < b) (h : a ≤ m * b) : a / b ≤ m := by
  rw [div_le_iff₀ hb]
  exact h

/-! ### R10. `refine le_of_mul_le_mul_left ?_ ha` · goal: multiply both sides by `a > 0` -/
example (a m n : ℝ) (ha : 0 < a) (h : a * m ≤ a * n) : m ≤ n := by
  refine le_of_mul_le_mul_left ?_ ha
  exact h

/-! ## Matrix algebra without coordinates -/

/-! ### R11. `rw [Matrix.sub_mulVec]` · goal: `(K - N) *ᵥ v` → a difference of vectors -/
example (K N : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (G : (Fin 2 → ℝ) → Prop)
    (h : G (K *ᵥ v - N *ᵥ v)) : G ((K - N) *ᵥ v) := by
  rw [Matrix.sub_mulVec]
  exact h

/-! ### R12. `rw [dotProduct_sub]` · goal: a dot product with a difference → a difference of numbers -/
example (u v w : Fin 2 → ℝ) (G : ℝ → Prop) (h : G (u ⬝ᵥ v - u ⬝ᵥ w)) : G (u ⬝ᵥ (v - w)) := by
  rw [dotProduct_sub]
  exact h

/-! ### R13. `rw [sub_sub_cancel]` · goal: `a - (a - b)` → `b` -/
example (a b : ℝ) (G : ℝ → Prop) (h : G b) : G (a - (a - b)) := by
  rw [sub_sub_cancel]
  exact h

/-! ### R14. `rw [← Matrix.mulVec_mulVec]` · goal: a product applied to `v` → two matrices applied in turn -/
example (K N : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (G : (Fin 2 → ℝ) → Prop)
    (h : G (K *ᵥ (N *ᵥ v))) : G ((K * N) *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec]
  exact h

/-! ### R15. `rw [Matrix.dotProduct_mulVec u]` · goal: the matrix moves to the other side of the dot -/
example (K : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) (G : ℝ → Prop) (h : G ((u ᵥ* K) ⬝ᵥ v)) :
    G (u ⬝ᵥ (K *ᵥ v)) := by
  rw [Matrix.dotProduct_mulVec u]
  exact h

/-! ### R16. `rw [Matrix.vecMul_transpose]` · goal: `u ᵥ* Kᵀ` → `K *ᵥ u` -/
example (K : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ) (G : (Fin 2 → ℝ) → Prop) (h : G (K *ᵥ u)) :
    G (u ᵥ* Kᵀ) := by
  rw [Matrix.vecMul_transpose]
  exact h

/-! ### R17. `rw [Matrix.transpose_sub]` · goal: transpose of a difference → difference of transposes -/
example (K N : Matrix (Fin 2) (Fin 2) ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ → Prop) (h : G (Kᵀ - Nᵀ)) :
    G (K - N)ᵀ := by
  rw [Matrix.transpose_sub]
  exact h

/-! ### R18. `rw [Matrix.transpose_mul]` · goal: transpose of a product → product in the opposite order -/
example (K N : Matrix (Fin 2) (Fin 2) ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ → Prop) (h : G (Nᵀ * Kᵀ)) :
    G (K * N)ᵀ := by
  rw [Matrix.transpose_mul]
  exact h

/-! ### R19. `rw [Matrix.transpose_transpose]` · goal: `Kᵀᵀ` → `K` -/
example (K : Matrix (Fin 2) (Fin 2) ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ → Prop) (h : G K) : G Kᵀᵀ := by
  rw [Matrix.transpose_transpose]
  exact h

/-! ### R20. `rw [Matrix.mul_assoc]` · goal: `K * N * D` → `K * (N * D)`
`rw` closes the goal by itself when both sides become the same. -/
example (K N D : Matrix (Fin 2) (Fin 2) ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ → Prop)
    (h : G (K * (N * D))) : G (K * N * D) := by
  rw [Matrix.mul_assoc]
  exact h

/-! ## Constants and inequalities -/

/-! ### R21. `obtain ⟨m, _, hm, _⟩ := h` · context: `∃` and `∧` → names; `_` for a part you do not need -/
example (g : ℝ → ℝ → Prop) (T : Prop) (t : (m : ℝ) → 0 < m → T)
    (h : ∃ m r : ℝ, 0 < m ∧ g m r) : T := by
  obtain ⟨m, _, hm, _⟩ := h
  exact t m hm

/-! ### R22. `Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)` · the fact `0 ≤ v ⬝ᵥ v` -/
example (v : Fin 2 → ℝ) (T : Prop) (t : 0 ≤ v ⬝ᵥ v → T) : T := by
  have h : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  exact t h

/-! ### R23. `rw [div_lt_one hb]` · goal: `a / b < 1` → `a < b` -/
example (a b : ℝ) (hb : 0 < b) (h : a < b) : a / b < 1 := by
  rw [div_lt_one hb]
  exact h

/-! ### R24. `rw [le_div_iff₀ hb]` · goal: `a ≤ m / b` → `a * b ≤ m` -/
example (a b m : ℝ) (hb : 0 < b) (h : a * b ≤ m) : a ≤ m / b := by
  rw [le_div_iff₀ hb]
  exact h

/-! ### R25. `mul_le_mul_of_nonneg_left h ha` · from `h : m ≤ n` and `ha : 0 ≤ a`, the fact `a * m ≤ a * n` -/
example (a m n : ℝ) (T : Prop) (t : a * m ≤ a * n → T) (h : m ≤ n) (ha : 0 ≤ a) : T := by
  have h' := mul_le_mul_of_nonneg_left h ha
  exact t h'

/-! ### R26. `mul_nonneg ha hb` · the fact `0 ≤ a * b` -/
example (a b : ℝ) (T : Prop) (t : 0 ≤ a * b → T) (ha : 0 ≤ a) (hb : 0 ≤ b) : T := by
  have h := mul_nonneg ha hb
  exact t h

/-! ## Induction along a run -/

/-! ### R27. `induction k with …` · goal → the case `0`, and the case `k + 1` with `ih` in the context -/
example (G : ℕ → Prop) (h0 : G 0) (hs : ∀ k, G k → G (k + 1)) (k : ℕ) : G k := by
  induction k with
  | zero => exact h0
  | succ k ih => exact hs k ih

/-! ### R28. `rw [f]` for a recursive `f` · goal: `f (k + 1)` → the body of that case (once) -/
noncomputable def tank (u v : ℝ) : ℕ → ℝ
  | 0 => v
  | k + 1 => tank u v k / 2 + u
example (u v : ℝ) (k : ℕ) (G : ℝ → Prop) (h : G (tank u v k / 2 + u)) : G (tank u v (k + 1)) := by
  rw [tank]
  exact h

/-! ### R29. `rw [pow_succ', mul_assoc]` · goal: `r ^ (k + 1) * m` → `r * (r ^ k * m)` -/
example (r m : ℝ) (k : ℕ) (G : ℝ → Prop) (h : G (r * (r ^ k * m))) : G (r ^ (k + 1) * m) := by
  rw [pow_succ', mul_assoc]
  exact h

/-! ### R30. `refine le_trans h ?_` · goal: `a ≤ n` → `m ≤ n`, using `h : a ≤ m` -/
example (a m n : ℝ) (h : a ≤ m) (h' : m ≤ n) : a ≤ n := by
  refine le_trans h ?_
  exact h'

/-! ## Limits -/

/-! ### R31. `rw [tendsto_pi_nhds]` · goal: a sequence of vectors converges → every coordinate converges -/
example (z : ℕ → Fin 2 → ℝ) (w : Fin 2 → ℝ)
    (h : ∀ i, Tendsto (fun k => z k i) atTop (𝓝 (w i))) : Tendsto z atTop (𝓝 w) := by
  rw [tendsto_pi_nhds]
  exact h

/-! ### R32. `h.sqrt`, then `Real.sqrt_zero` · from `s → 0`, the fact `√s → 0` -/
example (s : ℕ → ℝ) (T : Prop) (t : Tendsto (fun k => √(s k)) atTop (𝓝 0) → T)
    (h : Tendsto s atTop (𝓝 0)) : T := by
  have h' := h.sqrt
  rw [Real.sqrt_zero] at h'
  exact t h'

/-! ### R33. `refine squeeze_zero_norm ?_ hs` · goal: `s → 0` → the bound `‖s k‖ ≤ b k`, where `hs : b → 0` -/
example (s b : ℕ → ℝ) (hs : Tendsto b atTop (𝓝 0)) (h : ∀ k, ‖s k‖ ≤ b k) :
    Tendsto s atTop (𝓝 0) := by
  refine squeeze_zero_norm ?_ hs
  exact h

/-! ### R34. `rw [Real.norm_eq_abs]` · goal: `‖a‖` → `|a|` for a real `a` -/
example (a : ℝ) (G : ℝ → Prop) (h : G |a|) : G ‖a‖ := by
  rw [Real.norm_eq_abs]
  exact h

/-! ### R35. `apply Real.abs_le_sqrt` · goal: `|a| ≤ √b` → `a ^ 2 ≤ b` -/
example (a b : ℝ) (h : a ^ 2 ≤ b) : |a| ≤ √b := by
  apply Real.abs_le_sqrt
  exact h

/-! ### R36. `revert i`, then `rw [Fin.forall_fin_two]` · goal about `i : Fin 2` → `0` and `1`, joined by `∧` -/
example (G : Fin 2 → Prop) (h : G 0 ∧ G 1) (i : Fin 2) : G i := by
  revert i
  rw [Fin.forall_fin_two]
  exact h

/-! ### R37. `tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1` · the fact `r ^ k → 0`, for `0 ≤ r < 1` -/
example (r : ℝ) (T : Prop) (t : Tendsto (fun k : ℕ => r ^ k) atTop (𝓝 0) → T) (h0 : 0 ≤ r)
    (h1 : r < 1) : T := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  exact t h

/-! ### R38. `h.mul_const m`, then `zero_mul` · from `s → 0`, the fact `s k * m → 0` -/
example (s : ℕ → ℝ) (m : ℝ) (T : Prop) (t : Tendsto (fun k => s k * m) atTop (𝓝 0) → T)
    (h : Tendsto s atTop (𝓝 0)) : T := by
  have h' := h.mul_const m
  rw [zero_mul] at h'
  exact t h'

/-! ### R39. `refine squeeze_zero ?_ ?_ hb` · goal: `s → 0` → `0 ≤ s k` and `s k ≤ b k`, where `hb : b → 0` -/
example (s b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (h0 : ∀ k, 0 ≤ s k) (h1 : ∀ k, s k ≤ b k) :
    Tendsto s atTop (𝓝 0) := by
  refine squeeze_zero ?_ ?_ hb
  · exact h0
  · exact h1

/-! ### R40. `rw [← mul_div_assoc]` · goal: `a * (m / b)` → `a * m / b` -/
example (a b m : ℝ) (G : ℝ → Prop) (h : G (a * m / b)) : G (a * (m / b)) := by
  rw [← mul_div_assoc]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A quadratic form as a polynomial: coordinates (R5), a named entry, then `ring` -/
example (N : Matrix (Fin 2) (Fin 2) ℝ) (h : N 1 0 = 5) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (N *ᵥ v) = N 0 0 * v 0 ^ 2 + (N 0 1 + 5) * v 0 * v 1 + N 1 1 * v 1 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h]
  ring

/-! ### W2. Finding the squares for a lower bound. `N = [[2, 1], [1, 2]]` has trace 4 and determinant 3, and
"trace times form, minus determinant times length" is the squared length of `N v = (2a + b, a + 2b)`. -/
example (a b : ℝ) : 3 / 4 * (a ^ 2 + b ^ 2) ≤ 2 * a ^ 2 + 2 * a * b + 2 * b ^ 2 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
  nlinarith [sq_nonneg (2 * a + b), sq_nonneg (a + 2 * b)]

/-! ### W3. Finding the square for an upper bound: multiply by the first coefficient, complete the square.
Here `3 * (3 * a ^ 2 - 2 * a * b + b ^ 2)` is `(3 * a - b) ^ 2` plus `2 * b ^ 2`, which is `≥ 0`. -/
example (a b : ℝ) : 2 * a * b ≤ 3 * a ^ 2 + b ^ 2 := by
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 3 by norm_num)
  nlinarith [sq_nonneg (3 * a - b), sq_nonneg b]

/-! ### W4. A sign from a product: two factors, one of them positive (R3, R4) -/
example (a b s : ℝ) (ha : 0 < a) (h : 0 < a * b - s ^ 4) : 0 < b := by
  by_contra hb
  nlinarith [sq_nonneg (s ^ 2)]

/-! ### W5. Choosing a factor below 1. The loss is measured in another quantity `n`, with `m ≤ 2 * n`. Turn it
into a loss measured in `m` (R25): one step loses at least half of `m`, so the factor `1 / 2` works. -/
example (m n m' : ℝ) (h1 : m ≤ 2 * n) (h2 : m' ≤ m - n) : m' ≤ 1 / 2 * m := by
  have e := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  linarith

/-! ### W6. Geometric decay along a run: induction, one step, then the hypothesis (R27–R30, R25) -/
example (s : ℕ → ℝ) (h : ∀ k, s (k + 1) ≤ 1 / 3 * s k) (k : ℕ) : s k ≤ (1 / 3) ^ k * s 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    refine le_trans (h k) ?_
    exact mul_le_mul_of_nonneg_left ih (by norm_num)

/-! ### W7. A limit by squeezing: a bound that goes to 0 (R37, R38), then two inequalities (R39) -/
example (s : ℕ → ℝ) (h0 : ∀ k, 0 ≤ s k) (h : ∀ k, s k ≤ (1 / 3) ^ k * 7) :
    Tendsto s atTop (𝓝 0) := by
  have hb := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    (by norm_num)).mul_const 7
  rw [zero_mul] at hb
  exact squeeze_zero h0 h hb

end H178Guide
