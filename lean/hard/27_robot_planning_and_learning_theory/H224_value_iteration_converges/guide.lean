/- Guide for H224 (Value iteration converges, and its greedy policy is optimal).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became. A goal `G`
with `g : … → G` is used when a step changes the context: `g` then shows the new fact.
Part W: worked combinations on objects that are NOT the exercise's (plain weights, maps on `ℝ`).
Assumed: Lean basics.
-/
import Mathlib

namespace H224Guide

/-- `c` as a nonnegative real. -/
def pack (c : ℝ) (hc : 0 ≤ c) : NNReal := ⟨c, hc⟩

/-- A contraction of `ℝ` with constant `1/3` and fixed point `15/2`. -/
noncomputable def third (x : ℝ) : ℝ := 1 / 3 * x + 5

/-- The largest entry in row `i` of a table `t`. -/
noncomputable def rowMax {ι κ : Type} [Fintype κ] [Nonempty κ] (t : ι → κ → ℝ) (i : ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (t i)

/-! # Part R · Reference entries -/

/-! ## Weighted sums and absolute values -/

/-! ### R1. `mul_sub`, `Finset.sum_sub_distrib` · goal: a weighted sum of differences → a difference
of sums. `rw` cannot act under `∑`; `simp only` can. -/
example {ι : Type} [Fintype ι] (w f g : ι → ℝ) (P : ℝ → Prop)
    (h : P (∑ i, w i * f i - ∑ i, w i * g i)) : P (∑ i, w i * (f i - g i)) := by
  simp only [mul_sub]
  simp only [Finset.sum_sub_distrib]
  exact h

/-! ### R2. `abs_mul`, `abs_of_nonneg` · goal: a nonnegative factor leaves the absolute value -/
example (c x : ℝ) (hc : 0 ≤ c) (P : ℝ → Prop) (h : P (c * |x|)) : P |c * x| := by
  rw [abs_mul]
  rw [abs_of_nonneg hc]
  exact h

/-! ### R3. `refine mul_le_mul_of_nonneg_left ?_ hc` · goal: cancel the common left factor -/
example (a b c : ℝ) (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact h

/-! ### R4. `calc` · goal → one goal per link -/
example (a b c d : ℝ) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c = d) : a ≤ d := by
  calc a ≤ b := ?_
    _ ≤ c := ?_
    _ = d := ?_
  exacts [h1, h2, h3]

/-! ### R5. `Finset.abs_sum_le_sum_abs` · goal: the absolute value moves inside the sum
As a link of a `calc`, the proof is `Finset.abs_sum_le_sum_abs _ _`. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (h : ∑ i, |f i| ≤ c) : |∑ i, f i| ≤ c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact h

/-! ### R6. `refine Finset.sum_le_sum fun i _ => ?_` · goal: compare two sums term by term -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (h : ∀ i, f i ≤ g i) : ∑ i, f i ≤ ∑ i, g i := by
  refine Finset.sum_le_sum fun i _ => ?_
  exact h i

/-! ### R7. `norm_le_pi_norm` · closes: one coordinate is at most the sup norm
The lemma says `‖(f - g) i‖ ≤ ‖f - g‖`; its left side is `|f i - g i|` by definition. -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (i : ι) (G : Prop) (k : ‖(f - g) i‖ ≤ ‖f - g‖ → G) :
    G := by
  have h := norm_le_pi_norm (f - g) i
  exact k h

example {ι : Type} [Fintype ι] (f g : ι → ℝ) (i : ι) : |f i - g i| ≤ ‖f - g‖ := by
  exact norm_le_pi_norm (f - g) i

/-! ### R8. `← Finset.sum_mul` · goal: pull a constant out of a sum; weights with total 1 disappear -/
example {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∑ i, w i = 1) (c : ℝ) (P : ℝ → Prop) (h : P c) :
    P (∑ i, w i * c) := by
  rw [← Finset.sum_mul]
  rw [hw]
  rw [one_mul]
  exact h

/-! ## Maxima and the sup norm -/

/-! ### R9. `apply Finset.sup'_le`, then `intro i hi` · goal: a maximum is `≤ c` → each value is `≤ c`
`apply` sees through the name `rowMax`. -/
example {ι κ : Type} [Fintype κ] [Nonempty κ] (t : ι → κ → ℝ) (j : ι) (c : ℝ) (h : ∀ i, t j i ≤ c) :
    rowMax t j ≤ c := by
  apply Finset.sup'_le
  intro i hi
  exact h i

/-! ### R10. `abs_le` · `|x| ≤ c ↔ -c ≤ x ∧ x ≤ c`
In a goal: `rw`. From a hypothesis: `(abs_le.mp h).2` is the upper half. -/
example (x c : ℝ) (h : -c ≤ x ∧ x ≤ c) : |x| ≤ c := by
  rw [abs_le]
  exact h

example (x c : ℝ) (h : |x| ≤ c) (G : Prop) (k : x ≤ c → G) : G := by
  have h2 := (abs_le.mp h).2
  exact k h2

/-! ### R11. `Finset.le_sup'` with the type written out · context gains: one value is `≤` the maximum
`Finset.mem_univ i` proves `i ∈ Finset.univ`. -/
example {ι κ : Type} [Fintype κ] [Nonempty κ] (t : ι → κ → ℝ) (j : ι) (i : κ) (G : Prop)
    (g : t j i ≤ rowMax t j → G) : G := by
  have h : t j i ≤ rowMax t j := Finset.le_sup' (t j) (Finset.mem_univ i)
  exact g h

/-! ### R12. `pi_norm_le_iff_of_nonneg`, then `intro i` · goal: a bound on `‖f‖` → one per coordinate -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, ‖f i‖ ≤ c) : ‖f‖ ≤ c := by
  rw [pi_norm_le_iff_of_nonneg hc]
  intro i
  exact h i

/-! ### R13. `Real.norm_eq_abs`, `Pi.sub_apply` · goal: the norm of a coordinate → an absolute value -/
example {ι : Type} (f g : ι → ℝ) (i : ι) (P : ℝ → Prop) (h : P |f i - g i|) : P ‖(f - g) i‖ := by
  rw [Real.norm_eq_abs]
  rw [Pi.sub_apply]
  exact h

/-! ### R14. `rw [norm_sub_rev] at h` · context: `‖g - f‖` inside `h` → `‖f - g‖` -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (x : ℝ) (h : x ≤ ‖g - f‖) : x ≤ ‖f - g‖ := by
  rw [norm_sub_rev] at h
  exact h

/-! ### R15. `linarith` · closes a linear inequality that follows from the context
A product such as `c * p` counts as one unknown. -/
example (x y r c p q : ℝ) (h1 : r + c * p ≤ x) (h2 : y = r + c * q) : c * (p - q) ≤ x - y := by
  linarith

/-! ## Contractions and their fixed point -/

/-! ### R16. `refine ⟨?_, ?_⟩` · goal: `ContractingWith K f` → `K < 1` and a Lipschitz bound -/
example {α : Type} [MetricSpace α] (K : NNReal) (f : α → α) (h1 : K < 1) (h2 : LipschitzWith K f) :
    ContractingWith K f := by
  refine ⟨?_, ?_⟩
  exacts [h1, h2]

/-! ### R17. `LipschitzWith.of_dist_le_mul` · goal: a Lipschitz bound → one inequality on distances -/
example {α : Type} [MetricSpace α] (K : NNReal) (f : α → α)
    (h : ∀ x y, dist (f x) (f y) ≤ K * dist x y) : LipschitzWith K f := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  exact h x y

/-! ### R18. `dist_eq_norm` · goal, or a hypothesis with `at h`: a distance → the norm of a difference -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (P : ℝ → Prop) (h : P ‖f - g‖) : P (dist f g) := by
  rw [dist_eq_norm]
  exact h

/-! ### R19. `refine ⟨a, ?_, ?_⟩` on `∃!` · goal → `a` has the property, and nothing else has it -/
example {α : Type} (Q : α → Prop) (a : α) (h1 : Q a) (h2 : ∀ y, Q y → y = a) : ∃! x, Q x := by
  refine ⟨a, ?_, ?_⟩
  · exact h1
  · intro y hy
    exact h2 y hy

/-! ### R20. `hf.fixedPoint_isFixedPt` · context gains: Banach's point is fixed by `f`
`Function.IsFixedPt f x` is `f x = x` by definition. -/
example {α : Type} [MetricSpace α] [CompleteSpace α] [Nonempty α] {K : NNReal} {f : α → α}
    (hf : ContractingWith K f) (G : Prop) (g : f hf.fixedPoint = hf.fixedPoint → G) : G := by
  have h := hf.fixedPoint_isFixedPt
  exact g h

/-! ### R21. `hf.fixedPoint_unique hx` · context gains: any fixed point is Banach's point -/
example {α : Type} [MetricSpace α] [CompleteSpace α] [Nonempty α] {K : NNReal} {f : α → α}
    (hf : ContractingWith K f) (x : α) (hx : f x = x) (G : Prop) (g : x = hf.fixedPoint → G) :
    G := by
  have h := hf.fixedPoint_unique hx
  exact g h

/-! ### R22. `(hf.toLipschitzWith.iterate k).dist_le_mul x y` · context gains: `k` rounds contract
distances by the `k`-th power -/
example {α : Type} [MetricSpace α] {K : NNReal} {f : α → α} (hf : ContractingWith K f) (k : ℕ)
    (x y : α) (G : Prop) (g : dist (f^[k] x) (f^[k] y) ≤ (K ^ k : NNReal) * dist x y → G) : G := by
  have h := (hf.toLipschitzWith.iterate k).dist_le_mul x y
  exact g h

/-! ### R23. `Function.IsFixedPt.iterate hx k` · context gains: `k` rounds leave a fixed point alone -/
example {α : Type} (f : α → α) (x : α) (hx : f x = x) (k : ℕ) (G : Prop) (g : f^[k] x = x → G) :
    G := by
  have h : f^[k] x = x := Function.IsFixedPt.iterate hx k
  exact g h

/-! ## Functions, one state at a time -/

/-! ### R24. `intro i` on `f ≤ g` · context gains `i`; goal: functions → one coordinate -/
example {ι : Type} (f g : ι → ℝ) (h : ∀ i, f i ≤ g i) : f ≤ g := by
  intro i
  exact h i

/-! ### R25. `have : Nonempty ι := ⟨i⟩` · context gains the fact that `ι` has an element -/
example {ι : Type} (i : ι) (G : Prop) (g : Nonempty ι → G) : G := by
  have : Nonempty ι := ⟨i⟩
  exact g this

/-! ### R26. `Finite.exists_min` · context gains an index where `f` is smallest -/
example {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (G : Prop)
    (g : ∀ m, (∀ x, f m ≤ f x) → G) : G := by
  obtain ⟨m, hm⟩ := Finite.exists_min f
  exact g m hm

/-! ### R27. `congrFun e i` · context gains: equal functions have equal values at `i`
With the type written out, `have` also accepts a statement that agrees after unfolding definitions. -/
example {ι : Type} (f g : ι → ℝ) (e : f = g) (i : ι) (G : Prop) (k : f i = g i → G) : G := by
  have h := congrFun e i
  exact k h

/-- One round of a map on functions, with the arithmetic hidden behind a name. -/
def shrink (c : ℝ) (f : ℕ → ℝ) : ℕ → ℝ := fun i => 1 + c * f (i + 1)

example (c : ℝ) (f : ℕ → ℝ) (e : shrink c f = f) (i : ℕ) (G : Prop)
    (k : f i = 1 + c * f (i + 1) → G) : G := by
  have h : f i = 1 + c * f (i + 1) := (congrFun e i).symm
  exact k h

/-! ### R28. `h.trans_eq e` · context gains `a ≤ c` from `h : a ≤ b` and `e : b = c` -/
example (a b c : ℝ) (h : a ≤ b) (e : b = c) (G : Prop) (g : a ≤ c → G) : G := by
  have h' := h.trans_eq e
  exact g h'

/-! ### R29. `mul_le_mul_of_nonneg_left h hc` · context gains the inequality `h` multiplied by `c` -/
example (a b c : ℝ) (hc : 0 ≤ c) (h : a ≤ b) (G : Prop) (g : c * a ≤ c * b → G) : G := by
  have h' := mul_le_mul_of_nonneg_left h hc
  exact g h'

/-- A number below 1, with the proof stored next to it. -/
structure Leak where
  c : ℝ
  c_lt_one : c < 1

/-! ### R30. `nlinarith [e]` · closes an inequality that needs a product of two facts
The fact `r.c_lt_one` is stored in `r`, not in the context, so it must be in the list: plain `nlinarith`
fails here. In the second example `hc` is in the context, and no list is needed. -/
example (r : Leak) (x : ℝ) (h : r.c * x ≤ x) : 0 ≤ x := by
  nlinarith [r.c_lt_one]

example (c x : ℝ) (hc : c < 1) (h : c * x ≤ x) : 0 ≤ x := by
  nlinarith

/-! ## Choosing a maximizer -/

/-! ### R31. `Finset.exists_mem_eq_sup'` · context gains an index where the maximum is attained -/
example {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (G : Prop)
    (g : ∀ a, Finset.univ.sup' Finset.univ_nonempty f = f a → G) : G := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact g a ha

/-! ### R32. `choose u hu using h` · context: `∀ i, ∃ a, …` → a function `u` that picks the `a` -/
example {ι κ : Type} (Q : ι → κ → Prop) (h : ∀ i, ∃ a, Q i a) (G : Prop)
    (g : ∀ u : ι → κ, (∀ i, Q i (u i)) → G) : G := by
  choose u hu using h
  exact g u hu

/-! ### R33. `funext i` · context gains `i`; goal: an equation of functions → one coordinate
`e1.trans e2` proves `a = c` from `e1 : a = b` and `e2 : b = c`. -/
example {ι : Type} (f g k : ι → ℝ) (e1 : ∀ i, f i = g i) (e2 : g = k) : f = k := by
  funext i
  exact (e1 i).trans (congrFun e2 i)

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Bounding a weighted sum: R5, R6, R2, R3. The weights here have no fixed total. -/
example {ι : Type} [Fintype ι] (w x : ι → ℝ) (b : ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, |x i| ≤ b) :
    |∑ i, w i * x i| ≤ ∑ i, w i * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (hw i)]
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  exact hx i

/-! ### W2. Two maxima that differ by at most 1: R9, R11, R15 -/
example {ι κ : Type} [Fintype κ] [Nonempty κ] (t : ι → κ → ℝ) (i j : ι)
    (h : ∀ a, t i a ≤ t j a + 1) : rowMax t i ≤ rowMax t j + 1 := by
  apply Finset.sup'_le
  intro a ha
  have h1 := h a
  have h2 : t j a ≤ rowMax t j := Finset.le_sup' (t j) ha
  linarith

/-! ### W3. One inequality for arbitrary `x y`, used in both directions: R10, R14, R15 -/
example (q : ℝ → ℝ) (key : ∀ x y, q x ≤ q y + 3 * ‖x - y‖) (a b : ℝ) : |q a - q b| ≤ 3 * ‖a - b‖ := by
  rw [abs_le]
  have h1 := key a b
  have h2 := key b a
  rw [norm_sub_rev] at h2
  constructor
  · linarith
  · linarith

/-! ### W4. A contraction from the definition: R16, R17, R18. `exact` sees that `↑(pack c hc)` is `c`. -/
theorem third_contracting : ContractingWith (pack (1 / 3) (by norm_num)) third := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · exact (by norm_num : (1 / 3 : ℝ) < 1)
  · rw [dist_eq_norm, dist_eq_norm]
    have h : ‖third x - third y‖ = 1 / 3 * ‖x - y‖ := by
      have hd : third x - third y = 1 / 3 * (x - y) := by unfold third; ring
      rw [hd, norm_mul, Real.norm_of_nonneg (by norm_num)]
    exact h.le

/-! ### W5. The distance between two runs of `third` after `k` rounds: R22, R18.
The exercise needs one more fact, R23, because there one of the runs stands still. -/
example (x y : ℝ) (k : ℕ) : ‖third^[k] x - third^[k] y‖ ≤ (1 / 3) ^ k * ‖x - y‖ := by
  have h := (third_contracting.toLipschitzWith.iterate k).dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at h
  exact h

/-! ### W6. Looking at the smallest value: R25, R26, R29, R30.
Every value of `f` is at least `c` times some value of `f`. Then no value is negative.
Here `hc1` is in the context, so `nlinarith` needs no list. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hf : ∀ i, ∃ j, c * f j ≤ f i) (i : ι) : 0 ≤ f i := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_min f
  obtain ⟨j, hj⟩ := hf m
  have h := mul_le_mul_of_nonneg_left (hm j) hc0
  have h0 : 0 ≤ f m := by nlinarith
  linarith [hm i]

/-! ### W7. A function from a `∀ … ∃ …`: R32 -/
example (f : ℕ → ℕ) (h : ∀ n, ∃ m, f m = 2 * n) : ∃ u : ℕ → ℕ, ∀ n, f (u n) = 2 * n := by
  choose u hu using h
  exact ⟨u, hu⟩

end H224Guide
