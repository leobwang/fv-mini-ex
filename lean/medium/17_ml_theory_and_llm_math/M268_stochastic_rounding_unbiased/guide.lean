/- Guide for M268 (Stochastic rounding is unbiased).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a coin between two arbitrary
points `a`, `b` instead of two neighbouring integers, a grid of step 3 instead of `s`).
Assumed: Lean basics (E001–E033); `ring` and `constructor` (TACTIC_STATES); `∫ z, f z ∂μ` (E096);
`nlinarith` with a hint (E068, here R6); `fun_prop` (E075, here R8); `unfold` (E151, here R1).
-/
import Mathlib

open MeasureTheory ProbabilityTheory

namespace M268Guide

/-! # Part R · Reference entries -/

/-! ## A two-point law and its integrals -/

/-- `lerpCoin a b t ht` gives `b` with probability `t` and `a` otherwise: a random interpolation
between `a` and `b`. `ht : t ∈ unitInterval` says `0 ≤ t ≤ 1`. -/
noncomputable def lerpCoin (a b t : ℝ) (ht : t ∈ unitInterval) : Measure ℝ :=
  bernoulliMeasure b a ⟨t, ht⟩

/-! ### R1. `unfold lerpCoin` · goal: the name → its body, a `bernoulliMeasure`
Lean prints `bernoulliMeasure x y p` as `Ber(x, y, p)`. -/
example (a b t : ℝ) (ht : t ∈ unitInterval) (P : Measure ℝ → Prop)
    (h : P (bernoulliMeasure b a ⟨t, ht⟩)) : P (lerpCoin a b t ht) := by
  unfold lerpCoin
  exact h

/-! ### R2. `infer_instance` · closes `IsProbabilityMeasure Ber(x, y, p)`
Mathlib registers "every `bernoulliMeasure` is a probability measure" as an instance, and
`infer_instance` searches the instances. It does not unfold definitions: unfold first (R1). -/
example (x y : ℝ) (p : unitInterval) : IsProbabilityMeasure (bernoulliMeasure x y p) := by
  infer_instance

/-! ### R3. `rw [integral_bernoulliMeasure]` · goal: `∫ z, f z ∂Ber(x, y, p)` → `↑p • f x + (1 - ↑p) • f y`
`integral_bernoulliMeasure x y p f : ∫ z, f z ∂Ber(x, y, p) = ↑p • f x + (1 - ↑p) • f y`. -/
example (x y : ℝ) (p : unitInterval) (f : ℝ → ℝ) (P : ℝ → Prop)
    (h : P ((p : ℝ) • f x + (1 - (p : ℝ)) • f y)) : P (∫ z, f z ∂(bernoulliMeasure x y p)) := by
  rw [integral_bernoulliMeasure]
  exact h

/-! ### R4. `simp only [smul_eq_mul]` · goal: `•` → `*`, and `↑⟨t, ht⟩` → `t`
`smul_eq_mul : a • b = a * b`. While rewriting, `simp only` also reduces the coercion of a pair
`↑⟨t, ht⟩` (a number packed with a proof that it lies in `[0, 1]`) to the number `t`. -/
example (t c d : ℝ) (ht : t ∈ unitInterval) (P : ℝ → Prop) (h : P (t * c + (1 - t) * d)) :
    P (((⟨t, ht⟩ : unitInterval) : ℝ) • c + (1 - ((⟨t, ht⟩ : unitInterval) : ℝ)) • d) := by
  simp only [smul_eq_mul]
  exact h

/-! ## Floor and fractional part -/

/-! ### R5. `rw [Int.fract]` · goal: every `Int.fract y` → `y - ↑⌊y⌋`
`Int.fract y` is defined as `y - ⌊y⌋`; `↑⌊y⌋` is the integer `⌊y⌋` cast back to ℝ. -/
example (y : ℝ) (P : ℝ → Prop) (h : P (y - ⌊y⌋)) : P (Int.fract y) := by
  rw [Int.fract]
  exact h

/-! ### R6. `nlinarith [sq_nonneg e]` · closes a polynomial inequality, given the square `0 ≤ e ^ 2`
`sq_nonneg e : 0 ≤ e ^ 2`. `nlinarith` multiplies and adds hypotheses; the hint hands it the one
square it needs. Below, `t * (2 - t) ≤ 1` is `0 ≤ (t - 1) ^ 2` expanded. -/
example (t : ℝ) : t * (2 - t) ≤ 1 := by
  nlinarith [sq_nonneg (t - 1)]

/-! ## Pushforward laws `Measure.map φ μ` -/

/-! ### R7. `rw [integral_map hφ hf]` · goal: `∫ y, f y ∂(Measure.map φ μ)` → `∫ z, f (φ z) ∂μ`
`integral_map : AEMeasurable φ μ → AEStronglyMeasurable f (Measure.map φ μ) →
  ∫ y, f y ∂(Measure.map φ μ) = ∫ z, f (φ z) ∂μ`: averaging `f` over the law of `φ z` is
averaging `f ∘ φ` over the law of `z`. Write the two measurability proofs as `(by fun_prop)` (R8). -/
example (μ : Measure ℝ) (c : ℝ) (f : ℝ → ℝ) (hf : Measurable f) (P : ℝ → Prop)
    (h : P (∫ z, f (c * z) ∂μ)) : P (∫ y, f y ∂(μ.map (fun z => c * z))) := by
  rw [integral_map (by fun_prop) hf.aestronglyMeasurable]
  exact h

/-! ### R8. `fun_prop` · closes measurability goals for functions built from `+`, `*`, constants
Below: `fun z => c * z` is (almost-everywhere) measurable, and so is the identity. -/
example (μ : Measure ℝ) (c : ℝ) : AEMeasurable (fun z => c * z) μ := by
  fun_prop

example (ν : Measure ℝ) : AEStronglyMeasurable (fun y : ℝ => y) ν := by
  fun_prop

/-! ### R9. `rw [integral_const_mul]` · goal: `∫ z, r * f z ∂μ` → `r * ∫ z, f z ∂μ`
`integral_const_mul r f : ∫ a, r * f a ∂μ = r * ∫ a, f a ∂μ`. -/
example (μ : Measure ℝ) (r : ℝ) (f : ℝ → ℝ) (P : ℝ → Prop) (h : P (r * ∫ z, f z ∂μ)) :
    P (∫ z, r * f z ∂μ) := by
  rw [integral_const_mul]
  exact h

/-! ## Using an earlier theorem, and cancelling -/

/-! ### R10. `rw [hF a]` · goal: `F a` → `a`, for `hF : ∀ y, F y = y`
A theorem `∀ y, …` rewrites like a hypothesis; `rw [hF a]` picks the instance `y := a`
(`rw [hF]` finds it by itself when only one instance appears). -/
example (F : ℝ → ℝ) (hF : ∀ y, F y = y) (a c : ℝ) (P : ℝ → Prop) (h : P (c * a)) :
    P (c * F a) := by
  rw [hF a]
  exact h

/-! ### R11. `exact mul_div_cancel₀ a hb.ne'` · closes `b * (a / b) = a`, given `hb : 0 < b`
`mul_div_cancel₀ a : b ≠ 0 → b * (a / b) = a`. `.ne'` turns `0 < b` into `b ≠ 0`. Lean's
`a / 0 = 0` makes the equation false for `b = 0`, so the hypothesis is needed. -/
example (a b : ℝ) (hb : 0 < b) : b * (a / b) = a := by
  exact mul_div_cancel₀ a hb.ne'

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The random interpolation has mean `a + t * (b - a)`: R1, R3, R4, then `ring` -/
theorem lerpCoin_mean (a b t : ℝ) (ht : t ∈ unitInterval) :
    ∫ z, z ∂(lerpCoin a b t ht) = a + t * (b - a) := by
  unfold lerpCoin
  rw [integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  ring

/-! ### W2. Its mean squared distance from `a`: the same chain with another integrand -/
example (a b t : ℝ) (ht : t ∈ unitInterval) :
    ∫ z, (z - a) ^ 2 ∂(lerpCoin a b t ht) = t * (b - a) ^ 2 := by
  unfold lerpCoin
  rw [integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  ring

/-! ### W3. Floor plus fractional part: R5, then `ring` -/
example (y : ℝ) : (⌊y⌋ : ℝ) + Int.fract y = y := by
  rw [Int.fract]
  ring

/-! ### W4. Scaling the coin by 3 scales its mean by 3: R7 with R8, R9, then R10 with W1 -/
example (a b t : ℝ) (ht : t ∈ unitInterval) :
    ∫ z, z ∂((lerpCoin a b t ht).map (fun z => 3 * z)) = 3 * (a + t * (b - a)) := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  rw [integral_const_mul]
  rw [lerpCoin_mean]

end M268Guide
