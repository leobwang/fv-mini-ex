/- Guide for M400 (Coulomb friction as projection onto the friction disk).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a vector that is stretched or
flipped, an equation between two vectors, a bird in the wind).
`E` is any real vector space with a length `‖a‖`; the exercise's `V2` is one.
Assumed: Lean basics.
-/
import Mathlib

namespace M400Guide

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! # Part R · Reference entries -/

/-! ## Definitions with an `if` -/

/-! ### R1. `unfold f` · goal: the name `f` → its body -/
noncomputable def f (x y : ℝ) : ℝ := if x ≤ y then x else y / 2
example (x y : ℝ) (P : ℝ → Prop) (h : P (if x ≤ y then x else y / 2)) : P (f x y) := by
  unfold f
  exact h

/-! ### R2. `split_ifs with h` · goal list: one goal per branch, each with its own `h` in the context -/
example (A : Prop) [Decidable A] (a b : E) (P : E → Prop) (ha : A → P a) (hb : ¬A → P b) :
    P (if A then a else b) := by
  split_ifs with h
  · exact ha h
  · exact hb h

/-! ## Lengths of scaled vectors -/

/-! ### R3. `norm_neg` · `‖-a‖ = ‖a‖` · goal -/
example (a : E) (P : ℝ → Prop) (h : P ‖a‖) : P ‖-a‖ := by
  rw [norm_neg]
  exact h

/-! ### R4. `norm_smul` · `‖r • a‖ = ‖r‖ * ‖a‖` · goal; `‖r‖` is the norm of a number, i.e. `|r|` -/
example (r : ℝ) (a : E) (P : ℝ → Prop) (h : P (‖r‖ * ‖a‖)) : P ‖r • a‖ := by
  rw [norm_smul]
  exact h

/-! ### R5. `Real.norm_of_nonneg` · `0 ≤ r → ‖r‖ = r` · goal -/
example (r : ℝ) (hr : 0 ≤ r) (P : ℝ → Prop) (h : P r) : P ‖r‖ := by
  rw [Real.norm_of_nonneg hr]
  exact h

/-! ## Signs and division -/

/-! ### R6. `positivity` · closes `0 ≤ X`, `0 < X`, `X ≠ 0`, reading the signs of the factors -/
example (r : ℝ) (a : E) (hr : 0 ≤ r) : 0 ≤ r / ‖a‖ := by
  positivity

example (r : ℝ) (a : E) (hr : 0 < r) (ha : 0 < ‖a‖) : 0 < r * ‖a‖ := by
  positivity

/-! ### R7. `not_le.mp h` · context: `¬x ≤ y` → `y < x` -/
example (x y : ℝ) (G : Prop) (h : ¬x ≤ y) (g : y < x → G) : G := by
  have h' := not_le.mp h
  exact g h'

/-! ### R8. `pos_of_mul_pos_right` · `0 < x * y → 0 ≤ x → 0 < y` · context -/
example (x y : ℝ) (G : Prop) (h : 0 < x * y) (hx : 0 ≤ x) (g : 0 < y → G) : G := by
  have hy := pos_of_mul_pos_right h hx
  exact g hy

/-! ### R9. `div_mul_cancel₀` · `y ≠ 0 → x / y * y = x` · goal -/
example (x y : ℝ) (hy : y ≠ 0) (P : ℝ → Prop) (h : P x) : P (x / y * y) := by
  rw [div_mul_cancel₀ x hy]
  exact h

/-! ### R10. `hx.le`, `hx.ne'` · context: from `hx : 0 < x` get `0 ≤ x` and `x ≠ 0` -/
example (x : ℝ) (G : Prop) (hx : 0 < x) (g : 0 ≤ x → x ≠ 0 → G) : G := by
  have h1 := hx.le
  have h2 := hx.ne'
  exact g h1 h2

/-! ## Vector equations -/

/-! ### R11. `constructor` · goal list: `↔` → its two directions -/
example (A B : Prop) (h1 : A → B) (h2 : B → A) : A ↔ B := by
  constructor
  · exact h1
  · exact h2

/-! ### R12. `if_pos`, `if_neg` · goal: an `if` whose condition is decided → that branch -/
example (A : Prop) [Decidable A] (a b : E) (P : E → Prop) (hA : A) (h : P a) :
    P (if A then a else b) := by
  rw [if_pos hA]
  exact h

example (A : Prop) [Decidable A] (a b : E) (P : E → Prop) (hA : ¬A) (h : P b) :
    P (if A then a else b) := by
  rw [if_neg hA]
  exact h

/-! ### R13. `match_scalars` · goal: an equation of vectors → one equation of numbers per vector -/
example (r s t : ℝ) (a : E) (h : r + s = t) : r • a + s • a = t • a := by
  match_scalars
  linarith

/-! ### R14. `field_simp` · goal: an equation with `/` → an equation without `/`
To cancel a factor it must know that it is not 0. `hx : 0 < x` in the context is enough. -/
example (x y z : ℝ) (hx : 0 < x) (h : y = x * z) : y / x = z := by
  field_simp
  exact h

/-! Without such a fact the quotient stays: `field_simp` only merges the `/` signs. -/
example (x y z w : ℝ) (h : y / (x * z) = w) : y / x / z = w := by
  field_simp
  exact h

/-! ### R15. `by_contra h` · goal → `False`; context gains `h`, the negated goal -/
example (x y : ℝ) (g : ¬x ≤ y → False) : x ≤ y := by
  by_contra h
  exact g h

/-! ### R16. `smul_eq_zero` · `r • a = 0 ↔ r = 0 ∨ a = 0` · context -/
example (r : ℝ) (a : E) (G : Prop) (h : r • a = 0) (g : r = 0 ∨ a = 0 → G) : G := by
  rw [smul_eq_zero] at h
  exact g h

/-! ### R17. `rcases h with ha | hb` · goal list: one goal per case -/
example (A B G : Prop) (h : A ∨ B) (g1 : A → G) (g2 : B → G) : G := by
  rcases h with ha | hb
  · exact g1 ha
  · exact g2 hb

/-! ### R18. `norm_pos_iff.mp h` · context: `0 < ‖a‖` → `a ≠ 0` -/
example (a : E) (G : Prop) (h : 0 < ‖a‖) (g : a ≠ 0 → G) : G := by
  have h' := norm_pos_iff.mp h
  exact g h'

/-! `a ≠ 0` is the function `a = 0 → False`, so applying it to `a = 0` closes the goal `False`. -/
example (a : E) (h : a ≠ 0) (h0 : a = 0) : False := by
  exact h h0

/-! ### R19. `div_lt_one` · `0 < y → (x / y < 1 ↔ x < y)` · goal -/
example (x y : ℝ) (hy : 0 < y) (h : x < y) : x / y < 1 := by
  rw [div_lt_one hy]
  exact h

/-! ### R20. `linarith` · closes a goal that is a linear combination of hypotheses -/
example (A B C L : ℝ) (h1 : A = B - L) (h2 : B - L ≤ C) : A ≤ C := by
  linarith

example (x : ℝ) (h : x < 1) (h0 : 1 - x = 0) : False := by
  linarith

/-! ## Comparing lengths -/

/-! ### R21. `by_cases h : A` · goal list: the same goal twice, with `h : A` and with `h : ¬A` -/
example (A G : Prop) (g1 : A → G) (g2 : ¬A → G) : G := by
  by_cases h : A
  · exact g1 h
  · exact g2 h

/-! ### R22. `norm_zero`, then `norm_nonneg` · `‖0‖ = 0`, and `0 ≤ ‖a‖` · goal -/
example (a : E) : ‖(0 : E)‖ ≤ ‖a‖ := by
  rw [norm_zero]
  exact norm_nonneg a

/-! ### R23. `gcongr` · goal: `r * x ≤ r * y` → `x ≤ y`; it proves `0 ≤ r` itself
If `x ≤ y` is a hypothesis, `gcongr` uses it and closes the goal. -/
example (r x y : ℝ) (hr : 0 < r) (h : 0 ≤ y - x) : r * x ≤ r * y := by
  gcongr
  linarith

/-! ### R24. `norm_sub_le_norm_add` · `‖a‖ - ‖b‖ ≤ ‖a + b‖` (reverse triangle inequality) · context -/
example (a b : E) (G : Prop) (g : ‖a‖ - ‖b‖ ≤ ‖a + b‖ → G) : G := by
  have h := norm_sub_le_norm_add a b
  exact g h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. An `if` between two vectors: R1, R2, then R4, R5, R20 or R3 in each branch
First the branch `1 ≤ r` on its own, then the whole statement. -/
example (r : ℝ) (a : E) (ha : ‖a‖ = 2) (h : 1 ≤ r) : 2 ≤ ‖r • a‖ := by
  rw [norm_smul]
  rw [Real.norm_of_nonneg (by linarith)]
  rw [ha]
  linarith

noncomputable def stretch (r : ℝ) (a : E) : E := if 1 ≤ r then r • a else -a
example (r : ℝ) (a : E) (ha : ‖a‖ = 2) : 2 ≤ ‖stretch r a‖ := by
  unfold stretch
  split_ifs with h
  · rw [norm_smul, Real.norm_of_nonneg (by linarith), ha]
    linarith
  · rw [norm_neg, ha]

/-! ### W2. An equation with two vectors: R13 gives one goal for `a` and one for `b`, then R14, `ring` -/
example (r : ℝ) (a b : E) (hr : 0 < r) : a + (1 / r) • (b - r • a) = (3 / r) • b - (2 / r) • b := by
  match_scalars
  · field_simp
    ring
  · field_simp
    ring

/-! ### W3. A bird flies with velocity `a` at speed 5; the wind `b` has speed at most 2: R24, R20 -/
example (a b : E) (ha : ‖a‖ = 5) (hb : ‖b‖ ≤ 2) : 3 ≤ ‖a + b‖ := by
  have h := norm_sub_le_norm_add a b
  linarith

end M400Guide
