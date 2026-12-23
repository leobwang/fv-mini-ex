/- Guide for M386 (The simulation lemma and sim-to-real transfer).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became. When a
step changes the context, the goal is a plain `G`, and `k : … → G` finishes with the new fact.
Part W: worked combinations on objects that are NOT the exercise's (plain weights, numbers).
Assumed: Lean basics.
-/
import Mathlib

namespace M386Guide

/-! # Part R · Reference entries -/

/-! ## From functions to one coordinate -/

/-! ### R1. `pi_norm_le_iff_of_nonneg`, then `intro i` · goal: a bound on `‖f‖` → a bound per coordinate -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, ‖f i‖ ≤ c) : ‖f‖ ≤ c := by
  rw [pi_norm_le_iff_of_nonneg hc]
  intro i
  exact h i

/-! ### R2. `(congrFun hf i).symm` · context gains: an equation of functions, read at `i` and unfolded
`bump f` is by definition the function `i ↦ 2 * f i + 1`. Lean accepts the unfolded statement you write
after `have h :`, because it is equal by definition. -/
def bump {ι : Type} (f : ι → ℝ) (i : ι) : ℝ := 2 * f i + 1
example {ι : Type} (f : ι → ℝ) (hf : bump f = f) (i : ι) (G : Prop) (k : f i = 2 * f i + 1 → G) : G := by
  have h : f i = 2 * f i + 1 := (congrFun hf i).symm
  exact k h

/-! ### R3. `Pi.sub_apply` · goal: a coordinate of `f - g` → the difference of the coordinates -/
example {ι : Type} (f g : ι → ℝ) (i : ι) (P : ℝ → Prop) (h : P (f i - g i)) : P ((f - g) i) := by
  rw [Pi.sub_apply]
  exact h

/-! ## Rearranging sums -/

/-! ### R4. `sub_mul` / `mul_sub`, then `Finset.sum_sub_distrib` · goal: a sum of differences splits -/
example {ι : Type} [Fintype ι] (v w f : ι → ℝ) (P : ℝ → Prop)
    (h : P (∑ i, v i * f i - ∑ i, w i * f i)) : P (∑ i, (v i - w i) * f i) := by
  simp only [sub_mul]
  rw [Finset.sum_sub_distrib]
  exact h

example {ι : Type} [Fintype ι] (w f g : ι → ℝ) (P : ℝ → Prop)
    (h : P (∑ i, w i * f i - ∑ i, w i * g i)) : P (∑ i, w i * (f i - g i)) := by
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib]
  exact h

/-! ### R5. `ring` · closes an identity of commutative rings; each whole `∑` counts as one unknown -/
example {ι : Type} [Fintype ι] (r c : ℝ) (f g : ι → ℝ) :
    r + c * ∑ i, f i - (r + c * ∑ i, g i) = c * (∑ i, f i - ∑ i, g i) := by ring

/-! ## Bounding sums -/

/-! ### R6. `calc` with `?_` · goal: one inequality → one goal per link of the chain -/
example (a b c : ℝ) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  calc a ≤ b := ?_
    _ ≤ c := ?_
  exacts [h1, h2]

/-! ### R7. `Finset.abs_sum_le_sum_abs` · goal: `|∑ …|` is replaced by the larger `∑ |…|` -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (h : ∑ i, |f i| ≤ c) : |∑ i, f i| ≤ c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact h

/-! ### R8. `Finset.sum_le_sum` · goal: an inequality of sums → one inequality per term -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (h : ∀ i, f i ≤ g i) : ∑ i, f i ≤ ∑ i, g i := by
  refine Finset.sum_le_sum fun i _ => ?_
  exact h i

/-! ### R9. `abs_mul`, then `abs_of_nonneg` · goal: split `|c * x|`, then drop `|…|` around `c ≥ 0` -/
example (c x : ℝ) (hc : 0 ≤ c) (P : ℝ → Prop) (h : P (c * |x|)) : P |c * x| := by
  rw [abs_mul]
  rw [abs_of_nonneg hc]
  exact h

/-! ### R10. `mul_le_mul_of_nonneg_left` · goal: cancel a common nonnegative left factor -/
example (a b c : ℝ) (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact h

/-! ### R11. `mul_le_mul_of_nonneg_right` · goal: cancel a common nonnegative right factor -/
example (a b c : ℝ) (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c := by
  refine mul_le_mul_of_nonneg_right ?_ hc
  exact h

/-! ### R12. `norm_le_pi_norm` · context gains: one coordinate is at most the norm -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (i : ι) (G : Prop) (k : ‖f i‖ ≤ ‖f‖ → G) : G := by
  have h := norm_le_pi_norm f i
  exact k h

/-! `‖f i‖` is `|f i|` by definition, and `(f - g) i` is `f i - g i`, so you may state it that way. -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (i : ι) (G : Prop) (k : |f i - g i| ≤ ‖f - g‖ → G) : G := by
  have h : |f i - g i| ≤ ‖f - g‖ := norm_le_pi_norm (f - g) i
  exact k h

/-! ### R13. `Finset.sum_mul` · `(∑ i, w i) * c = ∑ i, w i * c`; right to left pulls `c` out -/
example {ι : Type} [Fintype ι] (w : ι → ℝ) (c : ℝ) (P : ℝ → Prop) (h : P ((∑ i, w i) * c)) :
    P (∑ i, w i * c) := by
  rw [← Finset.sum_mul]
  exact h

/-! ## Assembling the bound -/

/-! ### R14. `Real.norm_eq_abs` · goal: `‖x‖` → `|x|` for a real number `x` -/
example (x : ℝ) (P : ℝ → Prop) (h : P |x|) : P ‖x‖ := by
  rw [Real.norm_eq_abs]
  exact h

/-! ### R15. `abs_add_le` · goal: `|x + y|` is replaced by the larger `|x| + |y|` -/
example (x y c : ℝ) (h : |x| + |y| ≤ c) : |x + y| ≤ c := by
  refine (abs_add_le _ _).trans ?_
  exact h

/-! ### R16. `add_le_add` · goal: an inequality of sums → one goal per summand -/
example (a b c d : ℝ) (h1 : a ≤ c) (h2 : b ≤ d) : a + b ≤ c + d := by
  refine add_le_add ?_ ?_
  exacts [h1, h2]

/-! ### R17. `le_div_iff₀` · goal: `a ≤ b / c` → `a * c ≤ b`, given `0 < c` -/
example (a b c : ℝ) (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  rw [le_div_iff₀ hc]
  exact h

/-! ### R18. `sub_pos` · goal: `0 < a - b` → `b < a` -/
example (a b : ℝ) (h : b < a) : 0 < a - b := by
  rw [sub_pos]
  exact h

/-! ### R19. `linarith` · closes a linear inequality that follows from the context
Products such as `c * x` count as unknowns, after both sides are multiplied out. -/
example (c x b : ℝ) (h : x ≤ c * (b + x)) : x * (1 - c) ≤ c * b := by linarith

/-! ## From one policy to another -/

/-! ### R20. `h1.trans` · goal: `a ≤ c` → `b ≤ c`, given `h1 : a ≤ b` -/
example (a b c : ℝ) (h1 : a ≤ b) (h : b ≤ c) : a ≤ c := by
  refine h1.trans ?_
  exact h

/-! ### R21. `abs_le.mp` · context gains: a bound on `|x|` → a lower and an upper bound on `x` -/
example (x c : ℝ) (hx : |x| ≤ c) (G : Prop) (k : -c ≤ x ∧ x ≤ c → G) : G := by
  have h := abs_le.mp hx
  exact k h

/-! ### R22. `hfg i` · context gains: `f ≤ g` between functions, read at `i` -/
example {ι : Type} (f g : ι → ℝ) (hfg : f ≤ g) (i : ι) (G : Prop) (k : f i ≤ g i → G) : G := by
  have h : f i ≤ g i := hfg i
  exact k h

/-! ### R23. `mul_add`, then `add_div` · goal: a fraction with a sum on top → two fractions -/
example (a b c d : ℝ) (P : ℝ → Prop) (h : P (c * a / d + c * b / d)) : P (c * (a + b) / d) := by
  rw [mul_add]
  rw [add_div]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Two changes at once: go through the mixed product `b * x`: R5, R15, R9, R16, R11, R10 -/
example (a b x y d e : ℝ) (hb : 0 ≤ b) (hab : |a - b| ≤ d) (hxy : |x - y| ≤ e) :
    |a * x - b * y| ≤ d * |x| + b * e := by
  have hd : a * x - b * y = (a - b) * x + b * (x - y) := by ring
  rw [hd]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hb]
  refine add_le_add ?_ ?_
  · exact mul_le_mul_of_nonneg_right hab (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left hxy hb

/-! ### W2. A weighted sum when the weights may be negative: R7, R13, R8, R9, R10 -/
example {ι : Type} [Fintype ι] (w x : ι → ℝ) (b : ℝ) (hx : ∀ i, |x i| ≤ b) :
    |∑ i, w i * x i| ≤ (∑ i, |w i|) * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact hx i

/-! ### W3. Solving `x ≤ 1 / 3 * (b + x)` for `x`: R17, R19 -/
example (x b : ℝ) (h : x ≤ 1 / 3 * (b + x)) : x ≤ 1 / 3 * b / (1 - 1 / 3) := by
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-! ### W4. Comparing `x` and `y` through nearby numbers `x'` and `y'`: R21, R19 -/
example (x y x' y' c d : ℝ) (hx : |x - x'| ≤ c) (hy : |y - y'| ≤ d) (h' : x' ≤ y') : x - y ≤ c + d := by
  have h1 := abs_le.mp hx
  have h2 := abs_le.mp hy
  linarith

end M386Guide
