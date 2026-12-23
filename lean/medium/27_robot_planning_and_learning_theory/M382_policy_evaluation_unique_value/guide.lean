/- Guide for M382 (Policy evaluation is a γ-contraction with a unique value).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (plain weights, maps on `ℝ`).
Assumed: Lean basics.
-/
import Mathlib

namespace M382Guide

/-! # Part R · Reference entries -/

/-! ## Contractions and distances -/

/-! ### R1. `refine ⟨?_, ?_⟩` on `ContractingWith K f` · goal → two goals: `K < 1` and `LipschitzWith K f` -/
example {α : Type} [MetricSpace α] (K : NNReal) (f : α → α) (h1 : K < 1) (h2 : LipschitzWith K f) :
    ContractingWith K f := by
  refine ⟨?_, ?_⟩
  exacts [h1, h2]

/-! ### R2. `LipschitzWith.of_dist_le_mul` · goal: `LipschitzWith` → one distance inequality -/
example {α : Type} [MetricSpace α] (K : NNReal) (f : α → α)
    (h : ∀ x y, dist (f x) (f y) ≤ K * dist x y) : LipschitzWith K f := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  exact h x y

/-! ### R3. `dist_eq_norm` · goal: `dist f g` → `‖f - g‖` -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (P : ℝ → Prop) (h : P ‖f - g‖) : P (dist f g) := by
  rw [dist_eq_norm]
  exact h

/-! ### R4. `change _ ≤ c * _` · goal: the same statement, written with `c` instead of a packaged `c`
`pack c hc` is the number `c` together with the proof `0 ≤ c`. By definition its cast to `ℝ` is `c`. -/
def pack (c : ℝ) (hc : 0 ≤ c) : NNReal := ⟨c, hc⟩
example (c x y : ℝ) (hc : 0 ≤ c) (h : y ≤ c * x) : y ≤ pack c hc * x := by
  change _ ≤ c * _
  exact h

/-! ## The sup norm on `ι → ℝ` -/

/-! ### R5. `pi_norm_le_iff_of_nonneg`, then `intro i` · goal: a bound on `‖f‖` → a bound per coordinate -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, ‖f i‖ ≤ c) : ‖f‖ ≤ c := by
  rw [pi_norm_le_iff_of_nonneg hc]
  intro i
  exact h i

/-! ### R6. `norm_le_pi_norm` · context gains: one coordinate is at most the norm -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (i : ι) (G : Prop) (g : ‖f i‖ ≤ ‖f‖ → G) : G := by
  have h := norm_le_pi_norm f i
  exact g h

/-! ### R7. `Real.norm_eq_abs` · goal: `‖x‖` → `|x|` for a real number `x` -/
example (x : ℝ) (P : ℝ → Prop) (h : P |x|) : P ‖x‖ := by
  rw [Real.norm_eq_abs]
  exact h

/-! ### R8. `Pi.sub_apply` · goal: a coordinate of `f - g` → the difference of the coordinates -/
example {ι : Type} (f g : ι → ℝ) (i : ι) (P : ℝ → Prop) (h : P (f i - g i)) : P ((f - g) i) := by
  rw [Pi.sub_apply]
  exact h

/-! ## Weighted sums -/

/-! ### R9. `mul_sub`, `Finset.sum_sub_distrib` · goal: split a weighted sum of differences -/
example {ι : Type} [Fintype ι] (w f g : ι → ℝ) (P : ℝ → Prop)
    (h : P (∑ i, w i * f i - ∑ i, w i * g i)) : P (∑ i, w i * (f i - g i)) := by
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib]
  exact h

/-! ### R10. `abs_mul`, then `abs_of_nonneg` · goal: pull a nonnegative factor out of `|…|` -/
example (c x : ℝ) (hc : 0 ≤ c) (P : ℝ → Prop) (h : P (c * |x|)) : P |c * x| := by
  rw [abs_mul]
  rw [abs_of_nonneg hc]
  exact h

/-! ### R11. `mul_le_mul_of_nonneg_left` · goal: cancel a common nonnegative left factor -/
example (a b c : ℝ) (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact h

/-! ### R12. `calc` with `?_` · goal: one inequality → one goal per link of the chain -/
example (a b c : ℝ) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  calc a ≤ b := ?_
    _ ≤ c := ?_
  exacts [h1, h2]

/-! ### R13. `Finset.abs_sum_le_sum_abs` · goal: `|∑ …|` is replaced by the larger `∑ |…|` -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (h : ∑ i, |f i| ≤ c) : |∑ i, f i| ≤ c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact h

/-! ### R14. `Finset.sum_le_sum` · goal: an inequality of sums → one inequality per term -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (h : ∀ i, f i ≤ g i) : ∑ i, f i ≤ ∑ i, g i := by
  refine Finset.sum_le_sum fun i _ => ?_
  exact h i

/-! ### R15. `Finset.sum_mul` · `(∑ i, w i) * c = ∑ i, w i * c`; right to left pulls `c` out -/
example {ι : Type} [Fintype ι] (w : ι → ℝ) (c : ℝ) (P : ℝ → Prop) (h : P ((∑ i, w i) * c)) :
    P (∑ i, w i * c) := by
  rw [← Finset.sum_mul]
  exact h

/-! ## Banach's fixed point -/

/-! ### R16. `refine ⟨a, ?_, ?_⟩` on `∃! x, Q x` · goal → two goals: `a` works, and nothing else does
Lean prints `Q a` as `(fun x => Q x) a`; `exact` treats them as the same. -/
example {α : Type} (Q : α → Prop) (a : α) (h1 : Q a) (h2 : ∀ y, Q y → y = a) : ∃! x, Q x := by
  refine ⟨a, ?_, ?_⟩
  exacts [h1, h2]

/-! ### R17. `ContractingWith.fixedPoint_isFixedPt` · context gains: `hf.fixedPoint` is fixed by `f`
`Function.IsFixedPt f x` is by definition the equation `f x = x`. -/
example {α : Type} [MetricSpace α] [CompleteSpace α] [Nonempty α] (K : NNReal) (f : α → α)
    (hf : ContractingWith K f) (G : Prop) (g : Function.IsFixedPt f hf.fixedPoint → G) : G := by
  have h := hf.fixedPoint_isFixedPt
  exact g h

/-! ### R18. `ContractingWith.fixedPoint_unique` · context gains: a fixed `x` equals `hf.fixedPoint` -/
example {α : Type} [MetricSpace α] [CompleteSpace α] [Nonempty α] (K : NNReal) (f : α → α)
    (hf : ContractingWith K f) (x : α) (hx : f x = x) (G : Prop) (g : x = hf.fixedPoint → G) : G := by
  have h := hf.fixedPoint_unique hx
  exact g h

/-! ## Norm bounds from a contraction -/

/-! ### R19. `hf.toLipschitzWith.dist_le_mul` · context gains: the contraction inequality for `x`, `y` -/
example {α : Type} [MetricSpace α] (K : NNReal) (f : α → α) (hf : ContractingWith K f) (x y : α)
    (G : Prop) (g : dist (f x) (f y) ≤ K * dist x y → G) : G := by
  have h := hf.toLipschitzWith.dist_le_mul x y
  exact g h

/-! ### R20. `sub_zero` · goal: `f - 0` → `f` -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (P : ℝ → Prop) (h : P ‖f‖) : P ‖f - 0‖ := by
  rw [sub_zero]
  exact h

/-! ### R21. `norm_le_norm_sub_add` · context gains: the triangle inequality through `g` -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (G : Prop) (k : ‖f‖ ≤ ‖f - g‖ + ‖g‖ → G) : G := by
  have h := norm_le_norm_sub_add f g
  exact k h

/-! ### R22. `simp` on a sum against the zero function · goal: the sum disappears -/
example {ι : Type} [Fintype ι] (w : ι → ℝ) (r c : ℝ) (P : ℝ → Prop) (h : P r) :
    P (r + c * ∑ i, w i * (0 : ι → ℝ) i) := by
  simp
  exact h

/-! ### R23. `le_div_iff₀` · goal: `a ≤ b / c` → `a * c ≤ b`, given `0 < c` -/
example (a b c : ℝ) (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  rw [le_div_iff₀ hc]
  exact h

/-! ### R24. `sub_pos` · goal: `0 < a - b` → `b < a` -/
example (a b : ℝ) (h : b < a) : 0 < a - b := by
  rw [sub_pos]
  exact h

/-! ### R25. `linarith` · closes a linear inequality that follows from the context
Products such as `c * x` count as unknowns, after both sides are multiplied out. -/
example (c x b : ℝ) (h : x ≤ c * x + b) : x * (1 - c) ≤ b := by linarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Bounding a weighted sum: R13, R14, R10, R11, R15 (the weights here have no fixed total) -/
example {ι : Type} [Fintype ι] (w x : ι → ℝ) (b : ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, |x i| ≤ b) :
    |∑ i, w i * x i| ≤ (∑ i, w i) * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (hw i)]
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  exact hx i

/-! ### W2. A contraction on `ℝ`, from the definition: R1, R2, then R7, R10 -/
noncomputable def third (x : ℝ) : ℝ := 1 / 3 * x + 5
theorem third_contracting : ContractingWith (pack (1 / 3) (by norm_num)) third := by
  refine ⟨?_, ?_⟩
  · change (1 / 3 : ℝ) < 1
    norm_num
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs]
    change _ ≤ 1 / 3 * _
    have hd : third x - third y = 1 / 3 * (x - y) := by simp only [third]; ring
    rw [hd, abs_mul, abs_of_nonneg (by norm_num)]

/-! ### W3. The fixed point exists and is unique, here for the flipped equation: R16, R17, R18 -/
example : ∃! x, x = third x := by
  have hf := third_contracting
  refine ⟨hf.fixedPoint, ?_, ?_⟩
  · exact hf.fixedPoint_isFixedPt.symm
  · intro y hy
    exact hf.fixedPoint_unique hy.symm

/-! ### W4. Solving `x ≤ x / 3 + b` for `x`: R23, R25 -/
example (x b : ℝ) (h : x ≤ 1 / 3 * x + b) : x ≤ b / (1 - 1 / 3) := by
  rw [le_div_iff₀ (by norm_num)]
  linarith

end M382Guide
