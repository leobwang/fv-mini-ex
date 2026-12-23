/- Guide for H218 (Workspace and closed-form inverse kinematics of a 2-link planar arm).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. An entry that
adds a hypothesis leaves the goal alone, so its goal is an arbitrary `G`. A hypothesis `h` or `g` in an entry
is only there to finish the example.
Part W: worked combinations on objects that are NOT the exercise's (chords, polar coordinates, one angle).
When a step leaves several goals, the next lines work on the first one until it is closed.
Assumed: Lean basics.
-/
import Mathlib

namespace H218Guide

/-! # Part R · Reference entries -/

/-! ## Angles and algebra (milestone 1) -/

/-! ### R1. `rw [← Real.cos_sub]` · goal: a sum of two products → the cosine of a difference
The lemma is `cos (x - y) = cos x * cos y + sin x * sin y`, used right to left. -/
example (x y : ℝ) (P : ℝ → Prop) (h : P (Real.cos (x - y))) :
    P (Real.cos x * Real.cos y + Real.sin x * Real.sin y) := by
  rw [← Real.cos_sub]
  exact h

/-! ### R2. `rw [add_sub_cancel_left]` · goal: `a + b - a` → `b` -/
example (a b : ℝ) (P : ℝ → Prop) (h : P b) : P (a + b - a) := by
  rw [add_sub_cancel_left]
  exact h

/-! ### R3. `simp only [D]` · goal: unfold a definition that returns a pair, and read off a component -/
def D (a b : ℝ) : ℝ × ℝ := (a + b, a * b)
example (a b : ℝ) (P : ℝ → Prop) (h : P (a * b)) : P (D a b).2 := by
  simp only [D]
  exact h

/-! ### R4. `Real.sin_sq_add_cos_sq x` · a proof of `sin x ^ 2 + cos x ^ 2 = 1`; here added to the context -/
example (x : ℝ) (G : Prop) (g : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 → G) : G := by
  have h := Real.sin_sq_add_cos_sq x
  exact g h

/-! ### R5. `linear_combination c * h₁ + d * h₂` · closes an equation that is a combination of facts -/
example (u p q r s c d : ℝ) (h₁ : p = q) (h₂ : r = s) : u + c * p + d * r = u + c * q + d * s := by
  linear_combination c * h₁ + d * h₂

/-! ## Inequalities (`workspace`) -/

/-! ### R6. `mul_pos ha hb` · context gains `0 < a * b` -/
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (G : Prop) (g : 0 < a * b → G) : G := by
  have h := mul_pos ha hb
  exact g h

/-! ### R7. `Real.neg_one_le_cos x`, `Real.cos_le_one x` · the two bounds on a cosine, added to the context -/
example (x : ℝ) (G : Prop) (g : -1 ≤ Real.cos x → Real.cos x ≤ 1 → G) : G := by
  have h₁ := Real.neg_one_le_cos x
  have h₂ := Real.cos_le_one x
  exact g h₁ h₂

/-! ### R8. `linarith` · closes a goal that is a sum of hypotheses, each times a number -/
example (a b c d : ℝ) (h₁ : a ≤ b) (h₂ : b + c ≤ d) : a + c ≤ d := by
  linarith

/-! ### R9. `nlinarith [e]` · closes an inequality; also multiplies the facts it knows in pairs -/
example (k c : ℝ) (hk : 0 < k) (hc : c ≤ 1) : k * c ≤ k := by
  nlinarith [hc]

/-! ## Complex numbers in coordinates (milestone 2) -/

/-! ### R10. `refine Complex.ext ?_ ?_` · goal `z = w` → real parts, then imaginary parts -/
example (z w : ℂ) (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  refine Complex.ext ?_ ?_
  exacts [hr, hi]

/-! ### R11. `simp` on `.re` / `.im` · goal: parts of sums, products, real casts and `e^(ia)` → real numbers -/
example (a b : ℝ) (z : ℂ) (P : ℝ → ℝ → Prop) (h : P (a + b * z.re) (b * z.im)) :
    P (a + b * z : ℂ).re (a + b * z : ℂ).im := by
  simp
  exact h
example (a : ℝ) (P : ℝ → ℝ → Prop) (h : P (Real.cos a) (Real.sin a)) :
    P (Complex.exp (a * Complex.I)).re (Complex.exp (a * Complex.I)).im := by
  simp
  exact h

/-! ### R12. `rw [Real.cos_add]`, `rw [Real.sin_add]` · goal: expand the cosine or sine of a sum -/
example (x y : ℝ) (P : ℝ → ℝ → Prop)
    (h : P (Real.cos x * Real.cos y - Real.sin x * Real.sin y)
      (Real.sin x * Real.cos y + Real.cos x * Real.sin y)) :
    P (Real.cos (x + y)) (Real.sin (x + y)) := by
  rw [Real.cos_add]
  rw [Real.sin_add]
  exact h

/-! ### R13. `ring` · closes an identity of commutative rings; sines and cosines are unknowns to it -/
example (r a b : ℝ) : r * (Real.cos a + b) = b * r + Real.cos a * r := by
  ring

/-! ## Polar form (milestone 3) -/

/-! ### R14. `rw [Complex.ofReal_sub]` · goal: the cast of a difference → the difference of the casts -/
example (a b : ℝ) (P : ℂ → Prop) (h : P (↑a - ↑b)) : P ↑(a - b) := by
  rw [Complex.ofReal_sub]
  exact h

/-! ### R15. `rw [sub_mul]` · goal: `(a - b) * c` → `a * c - b * c` -/
example (a b c : ℂ) (P : ℂ → Prop) (h : P (a * c - b * c)) : P ((a - b) * c) := by
  rw [sub_mul]
  exact h

/-! ### R16. `Complex.norm_mul_exp_arg_mul_I z` · goal: the polar form `‖z‖ * e^(i arg z)` → `z` -/
example (z : ℂ) (P : ℂ → Prop) (h : P z) : P (‖z‖ * Complex.exp (z.arg * Complex.I)) := by
  rw [Complex.norm_mul_exp_arg_mul_I]
  exact h

/-! ### R17. `nth_rewrite n [e]` · goal: rewrite only the `n`-th copy, counted from the left -/
example (a b : ℂ) (h : a = b) (P : ℂ → ℂ → Prop) (hP : P a b) : P a a := by
  nth_rewrite 2 [h]
  exact hP

/-! ### R18. `rw [mul_left_comm]` · goal: `a * (b * c)` → `b * (a * c)` -/
example (a b c : ℂ) (P : ℂ → Prop) (h : P (b * (a * c))) : P (a * (b * c)) := by
  rw [mul_left_comm]
  exact h

/-! ### R19. `rw [← Complex.exp_add]` · goal: a product of exponentials → one exponential of a sum -/
example (u v : ℂ) (P : ℂ → Prop) (h : P (Complex.exp (u + v))) :
    P (Complex.exp u * Complex.exp v) := by
  rw [← Complex.exp_add]
  exact h

/-! ### R20. `rw [sub_add_cancel]` · goal: `a - b + b` → `a` -/
example (a b : ℂ) (P : ℂ → Prop) (h : P a) : P (a - b + b) := by
  rw [sub_add_cancel]
  exact h

/-! ## Arccos and fractions (milestone 4) -/

/-! ### R21. `rw [Real.cos_arccos]` · goal: `cos (arccos t)` → `t`, plus two side goals `-1 ≤ t`, `t ≤ 1` -/
example (t : ℝ) (P : ℝ → Prop) (h : P t) (h₁ : -1 ≤ t) (h₂ : t ≤ 1) :
    P (Real.cos (Real.arccos t)) := by
  rw [Real.cos_arccos]
  exacts [h, h₁, h₂]

/-! ### R22. `field_simp` · clears denominators; it finds `k ≠ 0` from `hk : 0 < k` by itself -/
example (k m a : ℝ) (hk : 0 < k) (hm : 0 < m) : k * m * (a / (k * m)) = a := by
  field_simp

/-! ### R23. `rw [le_div_iff₀ hk]`, `rw [div_le_iff₀ hk]` · goal: a positive denominator moves across `≤` -/
example (a b k : ℝ) (hk : 0 < k) (h : a * k ≤ b) : a ≤ b / k := by
  rw [le_div_iff₀ hk]
  exact h
example (a b k : ℝ) (hk : 0 < k) (h : b ≤ a * k) : b / k ≤ a := by
  rw [div_le_iff₀ hk]
  exact h

/-! ## Lengths (milestone 5) -/

/-! ### R24. `rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]` · goal: equal norms → equal squares -/
example (z w : ℂ) (h : ‖z‖ ^ 2 = ‖w‖ ^ 2) : ‖z‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact h

/-! ### R25. `rw [Complex.sq_norm]`, then `rw [Complex.normSq_apply]` · goal: `‖z‖ ^ 2` → real coordinates -/
example (z : ℂ) (P : ℝ → Prop) (h : P (z.re * z.re + z.im * z.im)) : P (‖z‖ ^ 2) := by
  rw [Complex.sq_norm]
  rw [Complex.normSq_apply]
  exact h

/-! ## Chaining, and back to pairs (`fk_ik`) -/

/-! ### R26. `h₁.trans h₂` · context gains `a = c`, from `a = b` and `b = c` -/
example (a b c : ℂ) (h₁ : a = b) (h₂ : b = c) (G : Prop) (g : a = c → G) : G := by
  have h := h₁.trans h₂
  exact g h

/-! ### R27. `refine Prod.ext ?_ ?_` · goal: `p = q` for pairs → first, then second components
`simpa using congrArg Complex.re h` takes the real part of both sides of `h`, simplifies, and closes. -/
example (p q : ℝ × ℝ) (h₁ : p.1 = q.1) (h₂ : p.2 = q.2) : p = q := by
  refine Prod.ext ?_ ?_
  exacts [h₁, h₂]
example (a b c d : ℝ) (h : (a + b * Complex.I : ℂ) = c + d * Complex.I) (G : Prop)
    (g : a = c → G) : G := by
  have hr := congrArg Complex.re h
  simp at hr
  exact g hr

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A chord: squared distance of two points on circles of radius `r` and 1 (R1, R4, R5) -/
example (r a b : ℝ) :
    (r * Real.cos a - Real.cos b) ^ 2 + (r * Real.sin a - Real.sin b) ^ 2 =
      r ^ 2 + 1 - 2 * r * Real.cos (a - b) := by
  rw [Real.cos_sub]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b

/-! ### W2. A square and a product with a bounded factor (R6, R7, R9) -/
example (m k a : ℝ) (hm : 0 < m) (hk : 0 < k) :
    m ^ 2 - m * k ≤ m ^ 2 + m * k * Real.cos a := by
  have h := mul_pos hm hk
  nlinarith [Real.neg_one_le_cos a]

/-! ### W3. Polar coordinates as a pair, and as a complex number (R10, R11, R3, R12, R13) -/
noncomputable def polar (r a b : ℝ) : ℝ × ℝ := (r * Real.cos (a + b), r * Real.sin (a + b))
theorem polar_complex (r a b : ℝ) :
    ((polar r a b).1 : ℂ) + (polar r a b).2 * Complex.I =
      Complex.exp (a * Complex.I) * (r * Complex.exp (b * Complex.I)) := by
  refine Complex.ext ?_ ?_
  simp
  simp only [polar]
  rw [Real.cos_add]
  ring
  simp
  simp only [polar]
  rw [Real.sin_add]
  ring

/-! ### W4. Turning a number back onto the positive real axis (R14–R20 in the same order) -/
example (z : ℂ) : Complex.exp (((0 - z.arg : ℝ) : ℂ) * Complex.I) * z = ‖z‖ := by
  rw [Complex.ofReal_sub, sub_mul]
  nth_rewrite 2 [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_left_comm]
  rw [← Complex.exp_add]
  rw [sub_add_cancel]
  simp

/-! ### W5. The cosine of an arccos of a fraction (R21, R22, R23, R8) -/
example (a k : ℝ) (hk : 0 < k) (h₁ : 0 ≤ a + k) (h₂ : a ≤ k) :
    k * Real.cos (Real.arccos (a / k)) = a := by
  rw [Real.cos_arccos]
  field_simp
  rw [le_div_iff₀ hk]
  linarith
  rw [div_le_iff₀ hk]
  linarith

/-! ### W6. Two complex numbers of the same length (R24, R25, R11, R5) -/
example (c s r a : ℝ) (h : c ^ 2 + s ^ 2 = r ^ 2) :
    ‖(c + s * Complex.I : ℂ)‖ = ‖(r * Complex.exp (a * Complex.I) : ℂ)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  linear_combination h - r ^ 2 * Real.sin_sq_add_cos_sq a

/-! ### W7. From a complex equation back to a pair; `heading` is unfolded by `.trans` itself (R26, R27) -/
noncomputable def heading (x y : ℝ) : ℝ := Complex.arg (x + y * Complex.I)
example (x y : ℝ) : polar ‖(x + y * Complex.I : ℂ)‖ 0 (heading x y) = (x, y) := by
  have hz : Complex.exp ((0 : ℝ) * Complex.I) *
      (‖(x + y * Complex.I : ℂ)‖ * Complex.exp (Complex.arg (x + y * Complex.I) * Complex.I)) =
      x + y * Complex.I := by
    rw [Complex.norm_mul_exp_arg_mul_I]
    simp
  have h := (polar_complex ‖(x + y * Complex.I : ℂ)‖ 0 (heading x y)).trans hz
  refine Prod.ext ?_ ?_
  · simpa using congrArg Complex.re h
  · simpa using congrArg Complex.im h

end H218Guide
