/- Guide for E159 (Second-price auction with two bidders).
Part R: one reference entry per tactic the exercise needs, stated with typed placeholders. Put the
cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: a worked combination on an object that is NOT the exercise's (a shipping fee).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E159Guide

/-- Shipping costs 5, and is free for an order `x` of at least `c`. -/
noncomputable def shipping (c x : ℝ) : ℝ := if c ≤ x then 0 else 5

/-! # Part R · Reference entries -/

/-! ### R1. `intro x y` · goal `∀ x y, …` → context gains `x y`; the goal loses the `∀` -/
example (Q : ℝ → ℝ → Prop) (h : ∀ x y, Q x y) : ∀ x y : ℝ, Q x y := by
  intro x y
  exact h x y

/-! ### R2. `unfold D` · goal: the defined name `D` → its body, at every place it occurs -/
example (c x : ℝ) (P : ℝ → Prop) (h : P (if c ≤ x then 0 else 5)) : P (shipping c x) := by
  unfold shipping
  exact h

/-! ### R3. `split_ifs with h` · goal list: one goal → two; context gains the condition or its negation
First goal (case `pos`): `h : a ≤ b`, and the `if` becomes its `then` value. Second goal (case `neg`):
`h : ¬a ≤ b`, and the `if` becomes its `else` value. Several `if`s are all split in one call. Without
`with h` the new hypotheses get names like `h✝` that you cannot type; `linarith` still uses them. -/
example (a b s t : ℝ) (P : ℝ → Prop) (hs : a ≤ b → P s) (ht : ¬a ≤ b → P t) :
    P (if a ≤ b then s else t) := by
  split_ifs with h
  · exact hs h
  · exact ht h

/-! ### R4. `linarith` · closes a linear inequality that follows from the hypotheses
It reads `¬a ≤ b` as `b < a`. It also closes the goal when the hypotheses contradict each other. -/
example (a b : ℝ) (h : a ≤ b) : 0 ≤ b - a := by
  linarith

example (a b : ℝ) (h : ¬a ≤ b) : b - a ≤ 0 := by
  linarith

/-! # Part W · Worked combination (not the exercise's object) -/

/-! ### W1. A larger order never pays more for shipping: R2, R3 on two `if`s, then R4 on every goal
In the third goal the hypotheses contradict each other (`c ≤ x` and `x ≤ y`, but `¬c ≤ y`). -/
example (c x y : ℝ) (hxy : x ≤ y) : shipping c y ≤ shipping c x := by
  unfold shipping
  split_ifs with hy hx hx
  all_goals linarith

end E159Guide
