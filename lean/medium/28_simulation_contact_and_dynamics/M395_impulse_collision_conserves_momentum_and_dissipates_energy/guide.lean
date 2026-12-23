/- Guide for M395 (Impulse collisions conserve momentum and never create energy).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a load shared by two springs, and
an inequality between two means).
Assumed: Lean basics.
-/
import Mathlib

namespace M395Guide

/-! # Part R · Reference entries -/

/-! ## Formulas with denominators -/

/-! ### R1. `simp only [f]` · goal: the name `f` → its body; `let` and `.1`/`.2` are computed too -/
noncomputable def f (a x : ℝ) : ℝ × ℝ :=
  let s := x / a
  (x - s, x + s)
example (a x : ℝ) (P : ℝ → Prop) (h : P (x - x / a)) : P (f a x).1 := by
  simp only [f]
  exact h

/-! ### R2. `field_simp` · goal: an equation with `/` → an equation without `/`
It must know that each denominator is not 0. `ha : 0 < a` in the context is enough. -/
example (a x y : ℝ) (ha : 0 < a) (h : x = a * y) : x / a = y := by
  field_simp
  exact h

/-! ## Signs and inequalities -/

/-! ### R3. `nlinarith` · closes a goal that follows by multiplying hypotheses together -/
example (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ 1 - t ^ 2 := by
  nlinarith

/-! The same tactic proves an equation (it proves `≤` and `≥`). Without `h0`, `t = -1` is possible. -/
example (t : ℝ) (h0 : 0 ≤ t) (h : (1 - t ^ 2) / 2 = 0) : t = 1 := by
  nlinarith

/-! ### R4. `positivity` · closes `0 ≤ X` and `0 < X`, reading `X` factor by factor
Squares are ≥ 0 by themselves. A factor such as `c` needs its sign in the context. -/
example (a b c x : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) : 0 ≤ c / 2 * (a / b) * x ^ 2 := by
  positivity

/-! A subtraction has no visible sign, so state it as a hypothesis first. -/
example (c x : ℝ) (hc : 0 ≤ 1 - c) : 0 ≤ (1 - c) * x ^ 2 := by
  positivity

/-! ### R5. `linarith` · closes a goal that is a linear combination of hypotheses -/
example (A B L : ℝ) (hl : A - B = L) (hn : 0 ≤ L) : B ≤ A := by
  linarith

/-! It proves equations too. -/
example (A B L : ℝ) (hl : A - B = L) (h : B = A) : L = 0 := by
  linarith

/-! ## Equality cases -/

/-! ### R6. `constructor` on `↔` · goal list: one goal per direction -/
example (A B : Prop) (h1 : A → B) (h2 : B → A) : A ↔ B := by
  constructor
  exact h1
  exact h2

/-! ### R7. `rw [mul_eq_zero] at h` · context: `h : a * b = 0` → `h : a = 0 ∨ b = 0` -/
example (a b : ℝ) (G : Prop) (g : a = 0 ∨ b = 0 → G) (h : a * b = 0) : G := by
  rw [mul_eq_zero] at h
  exact g h

/-! For three factors, `a * b * c` is `(a * b) * c`: rewrite twice, and the `∨` nests to the left. -/
example (a b c : ℝ) (G : Prop) (g : (a = 0 ∨ b = 0) ∨ c = 0 → G) (h : a * b * c = 0) : G := by
  rw [mul_eq_zero] at h
  rw [mul_eq_zero] at h
  exact g h

/-! ### R8. `rcases h with (ha | hb) | hc` · goal list: one goal per case of `h` -/
example (A B C G : Prop) (ga : A → G) (gb : B → G) (gc : C → G) (h : (A ∨ B) ∨ C) : G := by
  rcases h with (ha | hb) | hc
  exact ga ha
  exact gb hb
  exact gc hc

/-! ### R9. `exact absurd h h'` · closes any goal from `h : A` and `h' : ¬A`
`x ≠ 0` means `¬(x = 0)`, and `positivity` (R4) also proves `x ≠ 0`. -/
example (a b : ℝ) (G : Prop) (ha : 0 < a) (hb : 0 < b) (h : a / b = 0) : G := by
  have h' : a / b ≠ 0 := by positivity
  exact absurd h h'

/-! ### R10. `rw [sq_eq_zero_iff] at h` · context: `h : a ^ 2 = 0` → `h : a = 0` -/
example (a : ℝ) (G : Prop) (g : a = 0 → G) (h : a ^ 2 = 0) : G := by
  rw [sq_eq_zero_iff] at h
  exact g h

/-! ### R11. `rw [sub_eq_zero] at h` · context: `h : a - b = 0` → `h : a = b` -/
example (a b : ℝ) (G : Prop) (g : a = b → G) (h : a - b = 0) : G := by
  rw [sub_eq_zero] at h
  exact g h

/-! ### R12. `left`, `right` · goal: `A ∨ B` → the side you will prove
`linarith` and `nlinarith` do not choose a side: do it first. -/
example (A B : Prop) (h : A) : A ∨ B := by
  left
  exact h
example (A B : Prop) (h : B) : A ∨ B := by
  right
  exact h

/-! ### R13. `rintro (rfl | rfl)` · goal list: one goal per case, with the equation substituted -/
example (P : ℝ → ℝ → Prop) (x y : ℝ) (h1 : ∀ y, P 1 y) (h2 : ∀ x, P x x) :
    x = 1 ∨ x = y → P x y := by
  rintro (rfl | rfl)
  exact h1 y
  exact h2 x

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. An identity about a pair: R1, R2
Two springs of stiffness `a` and `b` share a load `x`; the two shares add up to `x`. Here `field_simp`
finishes by itself. When it leaves a polynomial identity, `ring` closes it (W2). -/
noncomputable def share (a b x : ℝ) : ℝ × ℝ :=
  let s := x / (a + b)
  (a * s, b * s)
example (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) : (share a b x).1 + (share a b x).2 = x := by
  simp only [share]
  field_simp

/-! ### W2. An inequality from an identity: compute the gap, then read its sign (R2, R4, R5) -/
theorem gap (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a + b) / 4 - a * b / (a + b) = 1 / (4 * (a + b)) * (a - b) ^ 2 := by
  field_simp
  ring
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a + b) ≤ (a + b) / 4 := by
  have hg := gap a b ha hb
  have hn : 0 ≤ 1 / (4 * (a + b)) * (a - b) ^ 2 := by positivity
  linarith

/-! ### W3. The equality case from the same identity (R5–R11, R13) -/
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a * b / (a + b) = (a + b) / 4 ↔ a = b := by
  have hg := gap a b ha hb
  constructor
  · intro h
    have h0 : 1 / (4 * (a + b)) * (a - b) ^ 2 = 0 := by linarith
    rw [mul_eq_zero] at h0
    rcases h0 with hc | hs
    · have hc' : 1 / (4 * (a + b)) ≠ 0 := by positivity
      exact absurd hc hc'
    · rw [sq_eq_zero_iff, sub_eq_zero] at hs
      exact hs
  · rintro rfl
    linarith

end M395Guide
