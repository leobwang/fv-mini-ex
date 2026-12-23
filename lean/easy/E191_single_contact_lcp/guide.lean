/- Guide for E191 (A single contact is a complementarity problem solved by a projection).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A hypothesis
`h` in an entry is often only there to finish the example; it shows what the goal became.
Part W: worked combinations on statements that are not the exercise's.
Assumed: Lean basics.
-/
import Mathlib

namespace E191Guide

/-! # Part R · Reference entries -/

/-! ## Opening the statement -/

/-! ### R1. `unfold D` · goal: the defined name `D` → its body -/
def Between (x y : ℝ) : Prop := 0 ≤ x ∧ x ≤ y
example (x y : ℝ) (h : 0 ≤ x ∧ x ≤ y) : Between x y := by
  unfold Between
  exact h

/-! ### R2. `constructor` on `↔` · goal list: one goal per direction -/
example (A B : Prop) (hab : A → B) (hba : B → A) : A ↔ B := by
  constructor
  · exact hab
  · exact hba

/-! ### R3. `rintro ⟨ha, hb, hc⟩` · goal loses `A ∧ B ∧ C →`; context gains the three parts
`intro h` moves the hypothesis into the context in one piece. -/
example (A B C G : Prop) (g : A → B → C → G) : A ∧ B ∧ C → G := by
  rintro ⟨ha, hb, hc⟩
  exact g ha hb hc

example (A G : Prop) (g : A → G) : A → G := by
  intro h
  exact g h

/-! ## Case splits -/

/-! ### R4. `rcases mul_eq_zero.mp h with h0 | h0` · goal list: one goal per factor that can be 0 -/
example (x y : ℝ) (Q : Prop) (h : x * y = 0) (hx : x = 0 → Q) (hy : y = 0 → Q) : Q := by
  rcases mul_eq_zero.mp h with h0 | h0
  · exact hx h0
  · exact hy h0

/-! ### R7. `rcases le_total x y with hxy | hxy` · goal list: one goal for `x ≤ y`, one for `y ≤ x` -/
example (x y : ℝ) (Q : Prop) (h1 : x ≤ y → Q) (h2 : y ≤ x → Q) : Q := by
  rcases le_total x y with hxy | hxy
  · exact h1 hxy
  · exact h2 hxy

/-! ## Evaluating a `max` -/

/-! ### R5. `max_eq_left hyx` · `max x y = x`, given `hyx : y ≤ x` · goal -/
example (x y : ℝ) (P : ℝ → Prop) (hyx : y ≤ x) (h : P x) : P (max x y) := by
  rw [max_eq_left hyx]
  exact h

/-! ### R6. `max_eq_right hxy` · `max x y = y`, given `hxy : x ≤ y` · goal; with `at h`, context -/
example (x y : ℝ) (P : ℝ → Prop) (hxy : x ≤ y) (h : P y) : P (max x y) := by
  rw [max_eq_right hxy]
  exact h

example (x y : ℝ) (P : ℝ → Prop) (Q : Prop) (hxy : x ≤ y) (g : P y → Q) (h : P (max x y)) : Q := by
  rw [max_eq_right hxy] at h
  exact g h

/-! ## Closing -/

/-! ### R8. `linarith` · closes a linear `≤`, `<` or `=` that follows from the context -/
example (x y : ℝ) (h1 : x + y = 0) (h2 : 0 ≤ y) : x ≤ 0 := by
  linarith

/-! # Part W · Worked combinations -/

/-! ### W1. Evaluate two `max` in the case `x ≤ 0` (R5, R6)
`(by linarith)` proves the lemma's hypothesis `0 ≤ -x` on the spot, from `hx`. In the case `0 ≤ x`, swap
R5 and R6. R7 gives the two cases. -/
example (x : ℝ) (hx : x ≤ 0) : max 0 x - max 0 (-x) = x := by
  rw [max_eq_left hx]
  rw [max_eq_right (by linarith)]
  ring

/-! ### W2. A product that is 0, with a sign for each factor (R3, R4, R8) -/
example (x : ℝ) : 1 ≤ x ∧ x * (x - 3) = 0 → x = 3 := by
  rintro ⟨hx, h⟩
  rcases mul_eq_zero.mp h with h0 | h0
  · linarith
  · linarith

end E191Guide
