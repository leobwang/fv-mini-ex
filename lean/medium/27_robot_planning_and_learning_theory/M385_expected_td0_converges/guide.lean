/- Guide for M385 (Expected TD(0) is a damped Bellman iteration that converges to V^π).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (plain functions, a map on `ℝ`).
Assumed: Lean basics.
-/
import Mathlib

open Filter Topology

namespace M385Guide

/-! # Part R · Reference entries -/

/-! ## Equations between functions -/

/-! ### R1. `funext_iff` · goal: an equation of functions → an equation at every point -/
example {ι : Type} (f g : ι → ℝ) (P : Prop → Prop) (h : P (∀ i, f i = g i)) : P (f = g) := by
  rw [funext_iff]
  exact h

/-! ### R2. `forall_congr'` · goal: `∀ … ↔ ∀ …` → one `↔` at an arbitrary point; context gains `i` -/
example {ι : Type} (p q : ι → Prop) (h : ∀ i, p i ↔ q i) : (∀ i, p i) ↔ ∀ i, q i := by
  refine forall_congr' fun i => ?_
  exact h i

/-! ### R3. `simp only [D]` · goal: a defined function applied to its arguments → its body -/
def shift {ι : Type} (c : ℝ) (f : ι → ℝ) (i : ι) : ℝ := f i + c
example {ι : Type} (c : ℝ) (f : ι → ℝ) (i : ι) (P : ℝ → Prop) (h : P (f i + c)) : P (shift c f i) := by
  simp only [shift]
  exact h

/-! ### R4. `add_eq_left` · goal: `a + b = a` → `b = 0` -/
example (a b : ℝ) (P : Prop → Prop) (h : P (b = 0)) : P (a + b = a) := by
  rw [add_eq_left]
  exact h

/-! ### R5. `mul_eq_zero` · goal: a product is zero → one of the factors is -/
example (a b : ℝ) (P : Prop → Prop) (h : P (a = 0 ∨ b = 0)) : P (a * b = 0) := by
  rw [mul_eq_zero]
  exact h

/-! ### R6. `or_iff_right` · goal: `A ∨ B` → `B`, given that `A` is false -/
example (A B : Prop) (hA : ¬A) (P : Prop → Prop) (h : P B) : P (A ∨ B) := by
  rw [or_iff_right hA]
  exact h

/-! ### R7. `sub_eq_zero` · goal: `a - b = 0` → `a = b` -/
example (a b : ℝ) (P : Prop → Prop) (h : P (a = b)) : P (a - b = 0) := by
  rw [sub_eq_zero]
  exact h

/-! ## Splitting a function and bounding its norm -/

/-! ### R8. `ext i` · goal: `f = g` → one coordinate; context gains `i` -/
example {ι : Type} (f g : ι → ℝ) (h : ∀ i, f i = g i) : f = g := by
  ext i
  exact h i

/-! ### R9. `Pi.sub_apply` · goal: a coordinate of `f - g` → the difference of the coordinates -/
example {ι : Type} (f g : ι → ℝ) (i : ι) (P : ℝ → Prop) (h : P (f i - g i)) : P ((f - g) i) := by
  simp only [Pi.sub_apply]
  exact h

/-! ### R10. `Pi.add_apply`, `Pi.smul_apply`, `smul_eq_mul` · goal: a coordinate of `a • f + b • g` -/
example {ι : Type} (a b : ℝ) (f g : ι → ℝ) (i : ι) (P : ℝ → Prop) (h : P (a * f i + b * g i)) :
    P ((a • f + b • g) i) := by
  simp only [Pi.add_apply]
  simp only [Pi.smul_apply]
  simp only [smul_eq_mul]
  exact h

/-! ### R11. `ring` · closes an identity of `+`, `-`, `*`; everything else counts as an unknown -/
example (a b x : ℝ) : (1 - a) * x + a * (b * x) = x - a * x + a * b * x := by ring

/-! ### R12. `calc` with `?_` · goal: one inequality → one goal per link of the chain -/
example (a b c : ℝ) (h1 : a ≤ b) (h2 : b = c) : a ≤ c := by
  calc a ≤ b := ?_
    _ = c := ?_
  exacts [h1, h2]

/-! ### R13. `norm_add_le` · context gains: the triangle inequality for a sum -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (G : Prop) (k : ‖f + g‖ ≤ ‖f‖ + ‖g‖ → G) : G := by
  have h := norm_add_le f g
  exact k h

/-! ### R14. `norm_smul` · goal: the norm of `c • f` → a product of norms -/
example {ι : Type} [Fintype ι] (c : ℝ) (f : ι → ℝ) (P : ℝ → Prop) (h : P (‖c‖ * ‖f‖)) :
    P ‖c • f‖ := by
  rw [norm_smul]
  exact h

/-! ### R15. `Real.norm_of_nonneg` · goal: `‖c‖` → `c` for a real `c ≥ 0` -/
example (c : ℝ) (hc : 0 ≤ c) (P : ℝ → Prop) (h : P c) : P ‖c‖ := by
  rw [Real.norm_of_nonneg hc]
  exact h

/-! ### R16. `sub_nonneg` · goal: `0 ≤ a - b` → `b ≤ a` -/
example (a b : ℝ) (h : b ≤ a) : 0 ≤ a - b := by
  rw [sub_nonneg]
  exact h

/-! ### R17. `gcongr` · goal: two sides of the same shape → only the part that differs
It proves `0 ≤ c` by itself, here from `hc`. If the remaining goal is in the context, it closes it too. -/
example (a c x y : ℝ) (hc : 0 < c) (h : ¬y < x) : a + c * x ≤ a + c * y := by
  gcongr
  exact not_lt.mp h

/-! ## The contraction factor -/

/-! ### R18. `mul_pos`, `sub_pos` · goal: a product is positive → each factor is -/
example (a b c : ℝ) (ha : 0 < a) (h : b < c) : 0 < a * (c - b) := by
  refine mul_pos ha ?_
  rw [sub_pos]
  exact h

/-! ### R19. `linarith [e]` · closes a linear inequality, using the extra fact `e`
It multiplies out first, then treats the product `a * b` as one unknown. -/
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ 3) : 0 ≤ 3 - a * (1 - b) := by
  linarith [mul_nonneg ha hb]

/-! ### R20. `refine ⟨?_, ?_⟩` on `ContractingWith` · goal → two goals: the factor is `< 1`; Lipschitz
`⟨c, hc⟩ : NNReal` is the number `c` packaged with the proof `hc : 0 ≤ c`. -/
example {α : Type} [MetricSpace α] (c : ℝ) (hc : 0 ≤ c) (f : α → α) (h1 : (⟨c, hc⟩ : NNReal) < 1)
    (h2 : LipschitzWith ⟨c, hc⟩ f) : ContractingWith (⟨c, hc⟩ : NNReal) f := by
  refine ⟨?_, ?_⟩
  exacts [h1, h2]

/-! ### R21. `change c < 1` · goal: the same statement about the plain number `c` -/
example (c : ℝ) (hc : 0 ≤ c) (h : c < 1) : (⟨c, hc⟩ : NNReal) < 1 := by
  change c < 1
  exact h

/-! ### R22. `LipschitzWith.of_dist_le_mul` · goal: `LipschitzWith` → one distance inequality -/
example {α : Type} [MetricSpace α] (K : NNReal) (f : α → α)
    (h : ∀ x y, dist (f x) (f y) ≤ K * dist x y) : LipschitzWith K f := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  exact h x y

/-! ### R23. `dist_eq_norm` · goal: `dist f g` → `‖f - g‖` -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (P : ℝ → Prop) (h : P ‖f - g‖) : P (dist f g) := by
  rw [dist_eq_norm]
  exact h

/-! ### R24. `exact h` through a package · closes a goal with `↑⟨c, hc⟩` by a fact about `c` -/
example (c x y : ℝ) (hc : 0 ≤ c) (h : y ≤ c * x) : y ≤ (⟨c, hc⟩ : NNReal) * x := by
  exact h

/-! ## The limit -/

/-! ### R25. `h.mpr` · context gains the left side of `A ↔ B`, from a proof of the right side -/
example (A B G : Prop) (h : A ↔ B) (hB : B) (g : A → G) : G := by
  have hA := h.mpr hB
  exact g hA

/-! ### R26. `h.ne'` · context gains `a ≠ 0` from `h : 0 < a` -/
example (a : ℝ) (ha : 0 < a) (G : Prop) (g : a ≠ 0 → G) : G := by
  have h := ha.ne'
  exact g h

/-! ### R27. `rw [hf.fixedPoint_unique hx]` · goal: a fixed point `x` → `hf.fixedPoint` -/
example {α : Type} [MetricSpace α] [CompleteSpace α] [Nonempty α] (K : NNReal) (f : α → α)
    (hf : ContractingWith K f) (x : α) (hx : f x = x) (P : α → Prop) (h : P hf.fixedPoint) : P x := by
  rw [hf.fixedPoint_unique hx]
  exact h

/-! ### R28. `tendsto_iterate_fixedPoint` · context gains: the iterates of `f` converge to `hf.fixedPoint` -/
example {α : Type} [MetricSpace α] [CompleteSpace α] [Nonempty α] (K : NNReal) (f : α → α)
    (hf : ContractingWith K f) (x : α) (G : Prop)
    (g : Tendsto (fun n => f^[n] x) atTop (𝓝 hf.fixedPoint) → G) : G := by
  have h := hf.tendsto_iterate_fixedPoint x
  exact g h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. An equation of functions, solved at each point: R1, R2, R4, R5, R6 -/
example {ι : Type} (f g : ι → ℝ) : (fun i => f i + 2 * g i) = f ↔ g = 0 := by
  rw [funext_iff, funext_iff]
  refine forall_congr' fun i => ?_
  rw [add_eq_left]
  rw [mul_eq_zero]
  rw [or_iff_right (by norm_num)]
  rfl

/-! ### W2. The norm of a combination: R12, R13, R14, R15, R17 -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (b : ℝ) (hg : ‖g‖ ≤ b) :
    ‖(3 : ℝ) • f + (2 : ℝ) • g‖ ≤ 3 * ‖f‖ + 2 * b := by
  calc ‖(3 : ℝ) • f + (2 : ℝ) • g‖
      ≤ ‖(3 : ℝ) • f‖ + ‖(2 : ℝ) • g‖ := norm_add_le _ _
    _ = 3 * ‖f‖ + 2 * ‖g‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
    _ ≤ 3 * ‖f‖ + 2 * b := by gcongr

/-! ### W3. Iterating `third` from any start converges to 15/2, its fixed point: R20–R24, R27, R28 -/
noncomputable def third (x : ℝ) : ℝ := 1 / 3 * x + 5
example (x0 : ℝ) : Tendsto (fun n => third^[n] x0) atTop (𝓝 (15 / 2)) := by
  have hf : ContractingWith (⟨1 / 3, by norm_num⟩ : NNReal) third := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · change (1 / 3 : ℝ) < 1
      norm_num
    · rw [dist_eq_norm, dist_eq_norm]
      have hd : third x - third y = (1 / 3 : ℝ) • (x - y) := by
        simp only [third, smul_eq_mul]
        ring
      rw [hd, norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact le_refl (1 / 3 * ‖x - y‖)
  have hx : third (15 / 2) = 15 / 2 := by
    norm_num [third]
  rw [hf.fixedPoint_unique hx]
  exact hf.tendsto_iterate_fixedPoint x0

end M385Guide
