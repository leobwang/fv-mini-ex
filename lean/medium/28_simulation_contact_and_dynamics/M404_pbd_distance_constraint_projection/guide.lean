/- Guide for M404 (Position-based dynamics: projecting a distance constraint).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`E` is any real vector space with a norm; the exercise's `V3` is one. `P` stands for "the rest of your
goal": the step changes only the part shown inside `P (…)`. A hypothesis `h` in an entry is only there to
finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a weighted mean, a unit vector).
Assumed: Lean basics.
-/
import Mathlib

namespace M404Guide

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! # Part R · Reference entries -/

/-! ## A distance that is not 0 -/

/-! ### R1. `norm_pos_iff` · goal: `0 < ‖a‖` → `a ≠ 0` -/
example (a : E) (h : a ≠ 0) : 0 < ‖a‖ := by
  rw [norm_pos_iff]
  exact h

/-! ### R2. `sub_ne_zero` · goal: `a - b ≠ 0` → `a ≠ b` -/
example (a b : E) (h : a ≠ b) : a - b ≠ 0 := by
  rw [sub_ne_zero]
  exact h

/-! ## Equations between vectors -/

/-! ### R3. `simp only [f]` · goal: the name `f` → its body; `let` and `.1`/`.2` are computed too -/
noncomputable def f (t : ℝ) (a b : E) : E × E :=
  let s := t • a
  (b - s, b + s)
example (t : ℝ) (a b : E) (P : E → Prop) (h : P (b - t • a)) : P (f t a b).1 := by
  simp only [f]
  exact h

/-! ### R4. `match_scalars` · goal: a vector equation → one number equation per vector
The first goal compares the coefficients of `a`, the second those of `b`. -/
example (r s t : ℝ) (a b : E) (h1 : r = t) (h2 : s = t) : r • a + s • b = t • (a + b) := by
  match_scalars
  · linarith
  · linarith

/-! ### R5. `field_simp` · goal: an equation with `/` → an equation without `/`
It must know that each denominator is not 0. `hs : 0 < s` in the context is enough. -/
example (s x y : ℝ) (hs : 0 < s) (h : x = s * y) : x / s = y := by
  field_simp
  exact h

/-! It cancels a factor too. -/
example (s x : ℝ) (hs : 0 < s) : x / s * s = x := by
  field_simp

/-! ## The norm of a multiple -/

/-! ### R6. `norm_smul` · goal: `‖c • a‖` → `‖c‖ * ‖a‖` -/
example (c : ℝ) (a : E) (P : ℝ → Prop) (h : P (‖c‖ * ‖a‖)) : P ‖c • a‖ := by
  rw [norm_smul]
  exact h

/-! ### R7. `Real.norm_eq_abs` · goal: the norm of a number → its absolute value -/
example (c : ℝ) (P : ℝ → Prop) (h : P |c|) : P ‖c‖ := by
  rw [Real.norm_eq_abs]
  exact h

/-! ### R8. `abs_of_nonneg` · goal: `|c|` → `c`, given a proof of `0 ≤ c`
Write `abs_of_nonneg (by positivity)` to prove `0 ≤ c` on the spot (R9). -/
example (c : ℝ) (hc : 0 ≤ c) (P : ℝ → Prop) (h : P c) : P |c| := by
  rw [abs_of_nonneg hc]
  exact h

/-! ### R9. `positivity` · closes `0 ≤ X`, `0 < X` and `X ≠ 0`, reading `X` factor by factor -/
example (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) : 0 ≤ t / s := by
  positivity

example (s : ℝ) (hs : 0 < s) : 1 / s ≠ 0 := by
  positivity

/-! ### R10. `module` · closes a vector equation when the coefficients agree by `ring` -/
example (s t : ℝ) (a b : E) : s • (a - t • b) + (s * t) • b = s • a := by
  module

/-! ## When is a vector expression 0? -/

/-! ### R11. `sub_eq_self` · goal: `a - b = a` → `b = 0` -/
example (a b : E) (Q : Prop) (h : b = 0 ↔ Q) : a - b = a ↔ Q := by
  rw [sub_eq_self]
  exact h

/-! ### R12. `smul_eq_zero` · goal: `c • a = 0` → `c = 0 ∨ a = 0` -/
example (c : ℝ) (a : E) (Q : Prop) (h : c = 0 ∨ a = 0 ↔ Q) : c • a = 0 ↔ Q := by
  rw [smul_eq_zero]
  exact h

/-! ### R13. `sub_eq_zero` · goal: `a - b = 0` → `a = b` -/
example (a b : E) (Q : Prop) (h : a = b ↔ Q) : a - b = 0 ↔ Q := by
  rw [sub_eq_zero]
  exact h

/-! ## Cases -/

/-! ### R14. `rintro (h | h | h)` · goal `A ∨ B ∨ C → G` → three goals, each with its own `h` -/
example (A B C G : Prop) (ha : A → G) (hb : B → G) (hc : C → G) : A ∨ B ∨ C → G := by
  rintro (h | h | h)
  · exact ha h
  · exact hb h
  · exact hc h

/-! ### R15. `mul_eq_zero`, `div_eq_zero_iff` · context: a product or quotient is 0 → which part is 0
Lean defines `x / 0 = 0`, so the denominator is one of the cases. -/
example (x y : ℝ) (G : Prop) (g : x = 0 ∨ y = 0 → G) (h : x * y = 0) : G := by
  rw [mul_eq_zero] at h
  exact g h

example (x y : ℝ) (G : Prop) (g : x = 0 ∨ y = 0 → G) (h : x / y = 0) : G := by
  rw [div_eq_zero_iff] at h
  exact g h

/-! ### R16. `rcases h with (h | h) | h` · context: an `∨` → one goal per case -/
example (A B C G : Prop) (ha : A → G) (hb : B → G) (hc : C → G) (h : (A ∨ B) ∨ C) : G := by
  rcases h with (h | h) | h
  · exact ha h
  · exact hb h
  · exact hc h

/-! ### R17. `left`, `right` · goal: `A ∨ B` → the side you will prove -/
example (A B : Prop) (h : A) : A ∨ B := by
  left
  exact h

example (A B : Prop) (h : B) : A ∨ B := by
  right
  exact h

/-! ### R18. `linarith` · closes a goal that is a linear combination of hypotheses -/
example (x y : ℝ) (h : x - y = 0) : x = y := by
  linarith

/-! It closes any goal when the numeric hypotheses contradict each other. -/
example (x : ℝ) (G : Prop) (hx : 0 < x) (h : x = 0) : G := by
  linarith

/-! ### R19. `exact absurd h h'` · closes any goal from `h : A` and `h' : ¬A`; `a ≠ b` is `¬(a = b)` -/
example (a b : E) (G : Prop) (h : a = b) (h' : a ≠ b) : G := by
  exact absurd h h'

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A vector equation with denominators: R4, then R5 in each goal
Two ways to write a weighted mean of `a` and `b`. `module` fails here: it cannot use `0 < s + t`. -/
example (s t : ℝ) (a b : E) (hst : 0 < s + t) :
    a + (s / (s + t)) • (b - a) = (1 / (s + t)) • (t • a + s • b) := by
  match_scalars
  all_goals field_simp
  ring

/-! ### W2. The norm of a multiple: R6, R7, R8, then R5
A nonzero vector divided by its length has length 1. -/
example (a : E) (ha : 0 < ‖a‖) : ‖(1 / ‖a‖) • a‖ = 1 := by
  rw [norm_smul]
  rw [Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  field_simp

/-! ### W3. Which factor is 0? The lemmas R11, R12 and R15 in a hypothesis -/
example (s t : ℝ) (a b : E) (ht : t ≠ 0) (hb : b ≠ 0) (h : a - (s / t) • b = a) : s = 0 := by
  rw [sub_eq_self, smul_eq_zero, div_eq_zero_iff] at h
  rcases h with (h | h) | h
  · exact h
  · exact absurd h ht
  · exact absurd h hb

/-! ### W4. The short route: `simp` splits the products, and the facts you list delete the impossible cases
`ht.ne'` is `t ≠ 0`, made from `ht : 0 < t`. -/
example (s t : ℝ) (a b : E) (ht : 0 < t) (hab : a ≠ b) : (s / t) • (a - b) = 0 ↔ s = 0 := by
  simp [sub_eq_zero]
  simp [hab, ht.ne']

end M404Guide
