/- Guide for M380 (One translation-only ICP step does not increase the error).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (cubes, bare sequences).
Assumed: Lean basics.
-/
import Mathlib

namespace M380Guide

/-! # Part R · Reference entries -/

/-! ## Facts and definitions -/

/-! ### R1. `have h : T := proof` · context gains `h : T`; goal unchanged -/
example (T G : Prop) (t : T) (g : T → G) : G := by
  have h : T := t
  exact g h

/-! ### R2. Unfold a definition: `simp only [D]` · goal: the name `D` → its body -/
noncomputable def D (a b : ℂ) : ℝ := ‖a - 3 * b‖
example (a b : ℂ) (P : ℝ → Prop) (h : P ‖a - 3 * b‖) : P (D a b) := by
  simp only [D]
  exact h

/-! ## Comparing two sums -/

/-! ### R3. `apply Finset.sum_le_sum`, `intro i _` · goal: `∑ ≤ ∑` → one inequality per index
`intro i _` names the index and drops the useless fact `i ∈ Finset.univ`. -/
example {n : ℕ} (f g : Fin n → ℝ) (h : ∀ i, f i ≤ g i) : ∑ i, f i ≤ ∑ i, g i := by
  apply Finset.sum_le_sum
  intro i _
  exact h i

/-! ### R4. `pow_le_pow_left₀` · `0 ≤ a → a ≤ b → ∀ n, a ^ n ≤ b ^ n` · goal: the powers disappear
`norm_nonneg z : 0 ≤ ‖z‖` proves the first hypothesis. -/
example (z w : ℂ) (n : ℕ) (h : ‖z‖ ≤ ‖w‖) : ‖z‖ ^ n ≤ ‖w‖ ^ n := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact h

/-! ### R5. A definition that is a `∀` can be applied like a function · context -/
def Below {n : ℕ} (f : Fin n → ℝ) (b : ℝ) : Prop := ∀ i, f i ≤ b
example {n : ℕ} (f : Fin n → ℝ) (b : ℝ) (k : Fin n) (G : Prop) (h : Below f b) (g : f k ≤ b → G) :
    G := by
  have hk : f k ≤ b := h k
  exact g hk

/-! ## Sums with a constant part -/

/-! ### R6. `Nat.cast_ne_zero` · goal: `(n : ℂ) ≠ 0` → `n ≠ 0` in ℕ; `hn.ne'` proves that from `0 < n` -/
example (n : ℕ) (hn : 0 < n) : (n : ℂ) ≠ 0 := by
  rw [Nat.cast_ne_zero]
  exact hn.ne'

/-! ### R7. `simp only [h]` with `h : ∀ i, f i = g i` · goal: rewrites under `∑ i`, where `rw` cannot -/
example {n : ℕ} (f g : Fin n → ℂ) (hfg : ∀ i, f i = g i) (P : ℂ → Prop) (h : P (∑ i, g i)) :
    P (∑ i, f i) := by
  simp only [hfg]
  exact h

/-! ### R8. `Finset.sum_sub_distrib` · goal: the sum of a difference → the difference of two sums -/
example {n : ℕ} (f g : Fin n → ℂ) (P : ℂ → Prop) (h : P (∑ i, f i - ∑ i, g i)) :
    P (∑ i, (f i - g i)) := by
  rw [Finset.sum_sub_distrib]
  exact h

/-! ### R9. `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`, `nsmul_eq_mul`
goal: a sum of `n` equal terms → `n * a` -/
example {n : ℕ} (a : ℂ) (P : ℂ → Prop) (h : P (n * a)) : P (∑ _i : Fin n, a) := by
  rw [Finset.sum_const]
  rw [Finset.card_univ, Fintype.card_fin]
  rw [nsmul_eq_mul]
  exact h

/-! ### R10. `mul_div_cancel₀` · `b ≠ 0 → b * (a / b) = a` · goal -/
example (a b : ℂ) (hb : b ≠ 0) (P : ℂ → Prop) (h : P a) : P (b * (a / b)) := by
  rw [mul_div_cancel₀ _ hb]
  exact h

/-! ### R11. `sub_self` · `a - a = 0` · goal (`rw` then closes `0 = 0` by itself) -/
example (a : ℂ) (P : ℂ → Prop) (h : P 0) : P (a - a) := by
  rw [sub_self]
  exact h

/-! ## The square of a sum in ℂ -/

/-! ### R12. `Complex.sq_norm` · `‖z‖ ^ 2 = Complex.normSq z` · goal -/
example (z : ℂ) (P : ℝ → Prop) (h : P (Complex.normSq z)) : P (‖z‖ ^ 2) := by
  rw [Complex.sq_norm]
  exact h

/-! ### R13. `Complex.normSq_add` · goal: the square of a sum → two squares and a cross term -/
example (z w : ℂ) (P : ℝ → Prop)
    (h : P (Complex.normSq z + Complex.normSq w + 2 * (z * (starRingEnd ℂ) w).re)) :
    P (Complex.normSq (z + w)) := by
  rw [Complex.normSq_add]
  exact h

/-! ## Moving things out of a sum -/

/-! ### R14. `Finset.sum_add_distrib` · goal: the sum of `f i + g i` → two sums -/
example {n : ℕ} (f g : Fin n → ℝ) (P : ℝ → Prop) (h : P (∑ i, f i + ∑ i, g i)) :
    P (∑ i, (f i + g i)) := by
  rw [Finset.sum_add_distrib]
  exact h

/-! ### R15. `← Finset.mul_sum` · goal: a constant left factor leaves the sum -/
example {n : ℕ} (a : ℝ) (f : Fin n → ℝ) (P : ℝ → Prop) (h : P (a * ∑ i, f i)) :
    P (∑ i, a * f i) := by
  rw [← Finset.mul_sum]
  exact h

/-! ### R16. `← Complex.re_sum` · goal: a sum of real parts → the real part of a sum -/
example {n : ℕ} (f : Fin n → ℂ) (P : ℝ → Prop) (h : P (∑ i, f i).re) : P (∑ i, (f i).re) := by
  rw [← Complex.re_sum]
  exact h

/-! ### R17. `← Finset.sum_mul` · goal: a constant right factor leaves the sum -/
example {n : ℕ} (f : Fin n → ℂ) (w : ℂ) (P : ℂ → Prop) (h : P ((∑ i, f i) * w)) :
    P (∑ i, f i * w) := by
  rw [← Finset.sum_mul]
  exact h

/-! ### R18. `zero_mul`, `Complex.zero_re`, `mul_zero`, `add_zero` · goal: a zero cross term disappears
`simp only [zero_mul, …]` or plain `simp` does all four at once. -/
example (a : ℝ) (w : ℂ) (P : ℝ → Prop) (h : P a) : P (a + 2 * (0 * w).re) := by
  rw [zero_mul]
  rw [Complex.zero_re]
  rw [mul_zero, add_zero]
  exact h

/-! ## Inequalities between numbers -/

/-! ### R19. `positivity` · closes `0 ≤ e` when every part of `e` is visibly nonnegative -/
example (n : ℕ) (z : ℂ) : 0 ≤ (n : ℝ) * ‖z‖ ^ 4 := by
  positivity

/-! ### R20. `linarith` · closes a goal that follows from linear facts in the context -/
example (a b c s : ℝ) (h1 : b ≤ c) (h2 : b = a + s) (h3 : 0 ≤ s) : a ≤ c := by
  linarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Two sums of powers, compared term by term: R3, R4, R5 -/
def Shorter {n : ℕ} (x y : Fin n → ℂ) : Prop := ∀ i, ‖x i‖ ≤ ‖y i‖
example {n : ℕ} (x y : Fin n → ℂ) (h : Shorter x y) : ∑ i, ‖x i‖ ^ 3 ≤ ∑ i, ‖y i‖ ^ 3 := by
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact h i

/-! ### W2. Regroup under the sum, then split off the constant: R1, R7, R8, R9 -/
example {n : ℕ} (x : Fin n → ℂ) (a : ℂ) : ∑ i, (5 - x i + a) = n * (5 + a) - ∑ i, x i := by
  have hr : ∀ i, 5 - x i + a = (5 + a) - x i := by
    intro i
    ring
  simp only [hr]
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### W3. A cross term that sums to zero: R14, R15, R16, R17, `rw [hx]`, R18 -/
example {n : ℕ} (u : Fin n → ℝ) (x : Fin n → ℂ) (w : ℂ) (hx : ∑ i, x i = 0) :
    ∑ i, (u i + 7 * (x i * w).re) = ∑ i, u i := by
  rw [Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  rw [← Complex.re_sum]
  rw [← Finset.sum_mul]
  rw [hx]
  rw [zero_mul, Complex.zero_re, mul_zero, add_zero]

/-! ### W4. Expanding a square of a difference: rewrite it as a sum, then R12 (three times), R13 -/
example (z w : ℂ) : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖-w‖ ^ 2 + 2 * (z * (starRingEnd ℂ) (-w)).re := by
  have h1 : z - w = z + -w := by ring
  rw [h1]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  rw [Complex.normSq_add]

end M380Guide
