/- Guide for H179 (Jury test for second-order loops).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`G` stands for "the rest of your goal": the step changes only the part shown inside `G (…)`. A
hypothesis `h'` or `g` in an entry is only there to finish the example; it shows what the state became.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

open Matrix

namespace H179Guide

/-! # Part R · Reference entries -/

/-! ## One complex equation → two real ones -/

/-! ### R1. `congrArg Complex.re h` · context gains the equation of the real parts (`Complex.im` likewise) -/
example (z w : ℂ) (T : Prop) (h : z = w) (g : z.re = w.re → T) : T := by
  have hr := congrArg Complex.re h
  exact g hr

/-! ### R2. `simp [pow_two] at h` · context: real part of an expression → real arithmetic
`simp` uses `Complex.add_re`, `Complex.mul_re`, `Complex.ofReal_re`, … by itself. -/
example (r : ℝ) (z : ℂ) (T : Prop) (h : (z ^ 2 + r * z).re = (0 : ℂ).re)
    (g : z.re * z.re - z.im * z.im + r * z.re = 0 → T) : T := by
  simp [pow_two] at h
  exact g h

/-! ### R3. `linarith` · closes a goal that is a hypothesis written differently -/
example (a b c : ℝ) (h : a * b + b * a + c * b = 0) : b * (2 * a + c) = 0 := by
  linarith

/-! ### R4. `obtain ⟨ha, hb⟩ := h` · context: `h : A ∧ B` → its two parts -/
example (A B T : Prop) (h : A ∧ B) (g : A → B → T) : T := by
  obtain ⟨ha, hb⟩ := h
  exact g ha hb

/-! ### R5. `(mul_eq_zero.mp h).resolve_left ha` · context gains `b = 0` from `h : a * b = 0`, `ha : a ≠ 0` -/
example (a b : ℝ) (T : Prop) (h : a * b = 0) (ha : a ≠ 0) (g : b = 0 → T) : T := by
  have h' := mul_eq_zero.mp h
  have hb := h'.resolve_left ha
  exact g hb

/-! ### R6. `Complex.normSq_apply` · goal: `normSq z` → a sum of two squares -/
example (z : ℂ) (G : ℝ → Prop) (g : G (z.re * z.re + z.im * z.im)) : G (Complex.normSq z) := by
  rw [Complex.normSq_apply]
  exact g

/-! ### R7. `linear_combination c * h1 + d * h2` · closes an equation that is `c` times `h1` plus `d` times `h2` -/
example (a b x : ℝ) (h1 : x + a = 3) (h2 : a - b = 1) : x * b + a * b + a = 4 * b + 1 := by
  linear_combination b * h1 + h2

/-! ## The real case: inequalities -/

/-! ### R8. `abs_lt` · context: `|a| < b` → `-b < a ∧ a < b` -/
example (a b : ℝ) (T : Prop) (h : |a| < b) (g : -b < a ∧ a < b → T) : T := by
  rw [abs_lt] at h
  exact g h

/-! ### R9. `by_contra hc`, then `push Not at hc` · goal → `False`; context gains the opposite inequality -/
example (a b : ℝ) (g : b ≤ a → False) : a < b := by
  by_contra hc
  push Not at hc
  exact g hc

/-! ### R10. `nlinarith` · closes a goal that follows after multiplying two of the inequalities -/
example (a b : ℝ) (ha : 3 ≤ a) (hb : b < 2) (h : a ^ 2 - b * a = 1) : False := by
  nlinarith

/-! ## Norms -/

/-! ### R11. `← sq_lt_one_iff₀ hb` · goal: `b < 1` → `b ^ 2 < 1`, for `hb : 0 ≤ b` -/
example (w : ℂ) (g : ‖w‖ ^ 2 < 1) : ‖w‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg w)]
  exact g

/-! ### R12. `Complex.sq_norm` · goal: `‖w‖ ^ 2` → `normSq w` -/
example (w : ℂ) (G : ℝ → Prop) (g : G (Complex.normSq w)) : G (‖w‖ ^ 2) := by
  rw [Complex.sq_norm]
  exact g

/-! ### R13. `by_cases h : a = 0` · goal list: the same goal twice, with `h` and with its negation -/
example (a : ℝ) (T : Prop) (g : a = 0 → T) (g' : ¬a = 0 → T) : T := by
  by_cases h : a = 0
  · exact g h
  · exact g' h

/-! ### R14. `rw [h] at h'` · context: replaces `a` by `b` in `h'` -/
example (a b c : ℝ) (T : Prop) (h : a = b) (h' : c * a = 1) (g : c * b = 1 → T) : T := by
  rw [h] at h'
  exact g h'

/-! ### R15. `have hb := key r ha` · context gains the conclusion of a proved theorem `key` -/
example (A B : ℝ → Prop) (T : Prop) (key : ∀ a, A a → B a) (r : ℝ) (ha : A r) (g : B r → T) : T := by
  have hb := key r ha
  exact g hb

/-! ### R16. `← sq_lt_one_iff_abs_lt_one` · context: `|a| < 1` → `a ^ 2 < 1` -/
example (a : ℝ) (T : Prop) (h : |a| < 1) (g : a ^ 2 < 1 → T) : T := by
  rw [← sq_lt_one_iff_abs_lt_one] at h
  exact g h

/-! ## Matrix equation → number equations -/

/-! ### R17. `congrFun h i` · context gains entry `i` of a vector equation -/
example (v w : Fin 2 → ℂ) (T : Prop) (h : v = w) (g : v 0 = w 0 → T) : T := by
  have hr := congrFun h 0
  exact g hr

/-! ### R18. `simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h` · context: a row → numbers -/
def N : Matrix (Fin 2) (Fin 2) ℂ := !![5, 1; 3, 0]
example (v : Fin 2 → ℂ) (s : ℂ) (T : Prop) (h : (N *ᵥ v) 0 = (s • v) 0)
    (g : 5 * v 0 + v 1 = s * v 0 → T) : T := by
  simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
  exact g h

/-! ### R19. `apply hv`, `ext i`, `fin_cases i` · goal `False` → "every entry of `v` is 0", for `hv : v ≠ 0` -/
example (v : Fin 2 → ℂ) (hv : v ≠ 0) (g0 : v 0 = 0) (g1 : v 1 = 0) : False := by
  apply hv
  ext i
  fin_cases i
  · exact g0
  · exact g1

/-! ### R20. `simp [h1, h0]` · closes an entry goal by substituting two equations -/
example (v : Fin 2 → ℂ) (c : ℂ) (h1 : v 1 = c * v 0) (h0 : v 0 = 0) : v 1 = 0 := by
  simp [h1, h0]

/-! ### R21. `apply mul_right_cancel₀ hc` · goal: `a = b` → `a * c = b * c`, for `hc : c ≠ 0` -/
example (a b c : ℂ) (hc : c ≠ 0) (g : a * c = b * c) : a = b := by
  apply mul_right_cancel₀ hc
  exact g

/-! ## Applying your own theorem -/

/-! ### R22. `apply key r ha` · goal: the conclusion of `key` → the hypothesis you did not give -/
example (A B C : ℝ → Prop) (key : ∀ a, A a → B a → C a) (r : ℝ) (ha : A r) (g : B r) : C r := by
  apply key r ha
  exact g

/-! ### R23. `push_cast` · goal: moves the cast `↑` from an expression to its variables -/
example (r s : ℝ) (G : ℂ → Prop) (g : G ((r : ℂ) - 3 + s)) : G ((r - 3 + s : ℝ) : ℂ) := by
  push_cast
  exact g

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A non-real solution of `z ^ 2 = -4` has real part 0: R1, R2, R3, R5 -/
example (z : ℂ) (h : z ^ 2 = -4) (hy : z.im ≠ 0) : z.re = 0 := by
  have him := congrArg Complex.im h
  simp [pow_two] at him
  have h2 : z.im * (2 * z.re) = 0 := by linarith
  have h3 := (mul_eq_zero.mp h2).resolve_left hy
  linarith

/-! ### W2. `nlinarith` finds the product; `mul_nonneg` names it: R9, R10 -/
example (a b : ℝ) (hb : b < 2) (h : a ^ 2 - b * a = 1) : a < 3 := by
  by_contra hc
  push Not at hc
  have hp := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hb.le)
  nlinarith

/-! ### W3. From a norm to the two parts of a number: R11, R12, R6 -/
example (w : ℂ) (h : w.re * w.re + w.im * w.im < 1) : ‖w‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg w)]
  rw [Complex.sq_norm]
  rw [Complex.normSq_apply]
  exact h

/-! ### W4. From `N *ᵥ v = s • v` to an equation for `s`: R17, R18, R7, R14, R21 -/
example (v : Fin 2 → ℂ) (s : ℂ) (h0 : v 0 ≠ 0) (h : N *ᵥ v = s • v) : 3 = s * (s - 5) := by
  have ha := congrFun h 0
  have hb := congrFun h 1
  simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at ha hb
  have hs : v 1 = (s - 5) * v 0 := by linear_combination ha
  rw [hs] at hb
  apply mul_right_cancel₀ h0
  linear_combination hb

end H179Guide
