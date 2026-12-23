/- Guide for M375 (A simulated LiDAR beam returns the first hit).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (two perpendicular directions, a small
function `lift`, quadratics with numbers in them).
Assumed: Lean basics.
-/
import Mathlib

open ComplexConjugate

namespace M375Guide

/-! # Part R · Reference entries -/

/-! ## Norms and coordinates of complex numbers -/

/-! ### R1. `have h : T := proof` · context gains `h : T`; goal unchanged -/
example (T G : Prop) (t : T) (g : T → G) : G := by
  have h : T := t
  exact g h

/-! ### R2. `Complex.normSq_apply` · `normSq z = z.re * z.re + z.im * z.im`; right to left: goal -/
example (z : ℂ) (P : ℝ → Prop) (h : P (Complex.normSq z)) : P (z.re * z.re + z.im * z.im) := by
  rw [← Complex.normSq_apply]
  exact h

/-! ### R3. `Complex.sq_norm` · `‖z‖ ^ 2 = normSq z`; right to left: goal -/
example (z : ℂ) (P : ℝ → Prop) (h : P (‖z‖ ^ 2)) : P (Complex.normSq z) := by
  rw [← Complex.sq_norm]
  exact h

/-! ### R4. `one_pow` · `1 ^ n = 1` · goal -/
example (n : ℕ) (P : ℝ → Prop) (h : P 1) : P (1 ^ n) := by
  rw [one_pow]
  exact h

/-! ### R5. `simp only [f, Complex.sq_norm, Complex.normSq_apply]` · goal: definitions unfolded,
squared norms → coordinates. `f` stands for a definition of the exercise. -/
noncomputable def f (z : ℂ) : ℝ := (conj z).re
example (z : ℂ) (P : ℝ → ℝ → Prop) (h : P (conj z).re (z.re * z.re + z.im * z.im)) :
    P (f z) (‖z‖ ^ 2) := by
  simp only [f, Complex.sq_norm, Complex.normSq_apply]
  exact h

/-! ### R6. `simp` · goal: `.re` and `.im` of sums, products, conjugates and real casts → arithmetic -/
example (z w : ℂ) (s : ℝ) (P : ℝ → ℝ → Prop)
    (h : P (z.re + s * w.re) (z.re * w.re + z.im * w.im)) :
    P (z + s * w).re (conj z * w).re := by
  simp
  exact h

/-! ### R7. `linear_combination e * h` · closes an equation that is `e` times the equation `h`, up to `ring` -/
example (x y a : ℝ) (h : x * x + y * y = 1) : (a * x) * (a * x) + (a * y) * (a * y) = a ^ 2 := by
  linear_combination a ^ 2 * h

/-! ## Two facts to prepare -/

/-! ### R8. `(sq_lt_sq₀ ha hb).2 h` · context gains `a ^ 2 < b ^ 2` from `h : a < b`
The lemma is `0 ≤ a → 0 ≤ b → (a ^ 2 < b ^ 2 ↔ a < b)`. -/
example (a : ℝ) (z : ℂ) (G : Prop) (ha : 0 < a) (h : a < ‖z‖) (g : a ^ 2 < ‖z‖ ^ 2 → G) : G := by
  have h2 := (sq_lt_sq₀ ha.le (norm_nonneg z)).2 h
  exact g h2

/-! ### R9. `have h : k x = body := rfl` · context gains a definition as an equation -/
noncomputable def k (x : ℝ) : ℝ := x ^ 2 - 3
example (x : ℝ) (G : Prop) (g : k x = x ^ 2 - 3 → G) : G := by
  have h : k x = x ^ 2 - 3 := rfl
  exact g h

/-! ## An `Option` computed by `if` -/

/-- `2 - √x`, defined only for `0 ≤ x` and `x < 4`. -/
noncomputable def lift (x : ℝ) : Option ℝ := if 0 ≤ x ∧ x < 4 then some (2 - √x) else none

/-! ### R10. `simp only [lift] at h` · context: the name in `h` → its body -/
example (x d : ℝ) (G : Prop) (h : lift x = some d)
    (g : (if 0 ≤ x ∧ x < 4 then some (2 - √x) else none) = some d → G) : G := by
  simp only [lift] at h
  exact g h

/-! ### R11. `split_ifs at h with hc` · goal list: one goal per branch, `hc` is the condition
A branch where `h` is impossible (`none = some d`, `some a = none`) is closed for you. -/
example (A G : Prop) [Decidable A] (a d : ℝ) (h : (if A then some a else none) = some d)
    (g : A → some a = some d → G) : G := by
  split_ifs at h with hc
  exact g hc h

example (A G : Prop) [Decidable A] (a : ℝ) (h : (if A then some a else none) = none)
    (g : ¬A → G) : G := by
  split_ifs at h with hc
  exact g hc

/-! ### R12. `obtain ⟨ha, hb⟩ := hc` · context: `hc : A ∧ B` → `ha : A` and `hb : B` -/
example (A B G : Prop) (hc : A ∧ B) (g : A → B → G) : G := by
  obtain ⟨ha, hb⟩ := hc
  exact g ha hb

/-! ### R13. `rw [Option.some.injEq] at h` · context: `some a = some d` → `a = d` -/
example (a d : ℝ) (G : Prop) (h : some a = some d) (g : a = d → G) : G := by
  rw [Option.some.injEq] at h
  exact g h

/-! ### R14. `subst h` · context and goal: `h : a - b = d` disappears, every `d` becomes `a - b` -/
example (a b d : ℝ) (P : ℝ → Prop) (h : a - b = d) (hP : P (a - b)) : P d := by
  subst h
  exact hP

/-! ## The square root -/

/-! ### R15. `Real.sqrt_nonneg x` · context gains `0 ≤ √x` -/
example (x : ℝ) (G : Prop) (g : 0 ≤ √x → G) : G := by
  have h0 := Real.sqrt_nonneg x
  exact g h0

/-! ### R16. `Real.sq_sqrt hx` · context gains `√x ^ 2 = x` from `hx : 0 ≤ x` -/
example (x : ℝ) (G : Prop) (hx : 0 ≤ x) (g : √x ^ 2 = x → G) : G := by
  have h2 := Real.sq_sqrt hx
  exact g h2

/-! ### R17. `refine ⟨?_, ?_, ?_⟩` · goal → three goals -/
example (A B C : Prop) (ha : A) (hb : B) (hc : C) : A ∧ B ∧ C := by
  refine ⟨?_, ?_, ?_⟩
  exacts [ha, hb, hc]

/-! ### R18. `rw [sub_pos]` · goal: `0 < a - b` → `b < a` -/
example (a b : ℝ) (h : b < a) : 0 < a - b := by
  rw [sub_pos]
  exact h

/-! ### R19. `rw [Real.sqrt_lt' hy]` · goal: `√x < y` → `x < y ^ 2`, given `hy : 0 < y` -/
example (x y : ℝ) (hy : 0 < y) (h : x < y ^ 2) : √x < y := by
  rw [Real.sqrt_lt' hy]
  exact h

/-! ## From norms to squares, and closing with `linarith` -/

/-! ### R20. `linarith` · closes a goal that is a sum of multiples of hypotheses
It treats `w ^ 2`, `a * w` and `√x` as unknowns, after multiplying out. -/
example (a w x : ℝ) (h : w ^ 2 = x) : (a - w) ^ 2 + 2 * a * w = a ^ 2 + x := by
  linarith

/-! ### R21. `rw [← sq_eq_sq₀ ha hb]` · goal: `a = b` → `a ^ 2 = b ^ 2`, for `0 ≤ a` and `0 ≤ b` -/
example (z : ℂ) (b : ℝ) (hb : 0 < b) (h : ‖z‖ ^ 2 = b ^ 2) : ‖z‖ = b := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hb.le]
  exact h

/-! ### R22. `rw [H _ _ hx]` · goal: rewrite with a theorem that has a hypothesis
Each `_` is found from the goal; `hx` proves the hypothesis. -/
example (F K : ℝ → ℝ → ℝ) (H : ∀ s x : ℝ, 0 < x → F s x = K s x) (a x : ℝ) (hx : 0 < x)
    (P : ℝ → Prop) (h : P (K a x)) : P (F a x) := by
  rw [H _ _ hx]
  exact h

/-! ### R23. `intro s hs` · context gains `s` and `hs`; goal loses `∀ s, 0 ≤ s →` -/
example (Q : ℝ → Prop) (h : ∀ s : ℝ, 0 ≤ s → Q s) : ∀ s : ℝ, 0 ≤ s → Q s := by
  intro s hs
  exact h s hs

/-! ### R24. `rw [← sq_lt_sq₀ ha hb]` · goal: `a < b` → `a ^ 2 < b ^ 2`, for `0 ≤ a` and `0 ≤ b` -/
example (z : ℂ) (a : ℝ) (ha : 0 < a) (h : a ^ 2 < ‖z‖ ^ 2) : a < ‖z‖ := by
  rw [← sq_lt_sq₀ ha.le (norm_nonneg _)]
  exact h

/-! ### R25. `linarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]` · closes a goal that needs one product
`sub_pos.2 h1 : 0 < a - s` comes from `h1 : s < a`, and `mul_pos` multiplies two positive facts. -/
example (a b s : ℝ) (h1 : s < a) (h2 : s < b) : s * (a + b) < s ^ 2 + a * b := by
  have h := mul_pos (sub_pos.2 h1) (sub_pos.2 h2)
  linarith

/-! ## When the condition of the `if` failed -/

/-! ### R26. `rw [not_and_or, not_le, not_lt] at hc` · context: a negated `∧` → an `∨` of inequalities -/
example (a b : ℝ) (G : Prop) (hc : ¬(0 ≤ a ∧ 0 < b)) (g : a < 0 ∨ b ≤ 0 → G) : G := by
  rw [not_and_or] at hc
  rw [not_le, not_lt] at hc
  exact g hc

/-! ### R27. `rcases hc with ha | hb` · goal → one goal per case -/
example (A B G : Prop) (hc : A ∨ B) (ga : A → G) (gb : B → G) : G := by
  rcases hc with ha | hb
  · exact ga ha
  · exact gb hb

/-! ### R28. `linarith [sq_nonneg e]`, `linarith [mul_nonneg hx (neg_nonneg.2 hy)]` · close a goal that
needs a square, or a product of a nonnegative and a nonpositive number -/
example (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  have h := sq_nonneg (x - y)
  linarith

example (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 0) : x * y ≤ 0 := by
  have h := mul_nonneg hx (neg_nonneg.2 hy)
  linarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A squared norm in coordinates: `v` and `I * v` are perpendicular (R1–R7) -/
example (v : ℂ) (a b : ℝ) (hv : ‖v‖ = 1) : ‖a * v + b * (Complex.I * v)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hv2 : v.re * v.re + v.im * v.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hv, one_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp
  linear_combination (a ^ 2 + b ^ 2) * hv2

/-! ### W2. What a `some` answer tells you (R10–R14, R16–R20) -/
example (x d : ℝ) (h : lift x = some d) : 0 < d ∧ (2 - d) ^ 2 = x := by
  simp only [lift] at h
  split_ifs at h with hc
  obtain ⟨h0, h4⟩ := hc
  rw [Option.some.injEq] at h
  subst h
  have h2 := Real.sq_sqrt h0
  refine ⟨?_, ?_⟩
  · rw [sub_pos, Real.sqrt_lt' (by norm_num)]
    linarith
  · linarith

/-! ### W3. What a `none` answer tells you (R10, R11, R26–R28) -/
example (x : ℝ) (h : lift x = none) : 0 < x ^ 2 - 2 * x + 1 := by
  simp only [lift] at h
  split_ifs at h with hc
  rw [not_and_or, not_le, not_lt] at hc
  rcases hc with hx | hx
  · linarith [sq_nonneg x]
  · linarith [sq_nonneg (x - 4)]

/-! ### W4. The sign of a quadratic: before its first root, and with no root at all (R25, R28) -/
example (x : ℝ) (h1 : x < 1) : 0 < x ^ 2 - 4 * x + 3 := by
  have h3 : x < 3 := by linarith
  linarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h3)]

example (x : ℝ) : 0 < x ^ 2 - 4 * x + 5 := by
  linarith [sq_nonneg (x - 2)]

end M375Guide
