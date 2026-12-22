/- Guide for M299 (Cut-and-choose: the median cut is the cutter's guarantee).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. When a
step changes the context, the goal is a placeholder `G` and `g : … → G` finishes the example.
Part W: worked combinations on objects that are NOT the exercise's (a temperature, a shipping fee).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace M299Guide

/-- Shipping costs 5, and is free for an order `x` of at least `c`. -/
noncomputable def shipping (c x : ℝ) : ℝ := if c ≤ x then 0 else 5

/-- A tank whose level at time 0 is 7. The field `start` is a proof stored in the structure. -/
structure Tank where
  level : ℝ → ℝ
  start : level 0 = 7

/-! # Part R · Reference entries -/

/-! ### R1. `have h := intermediate_value_Icc hab hf` · context gains an inclusion of sets
`f '' S` is the image of `S`: the set of all values `f x` with `x ∈ S`. -/
example (a b : ℝ) (f : ℝ → ℝ) (G : Prop) (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (g : Set.Icc (f a) (f b) ⊆ f '' Set.Icc a b → G) : G := by
  have h := intermediate_value_Icc hab hf
  exact g h

/-! ### R2. `rw [T.start] at h` · context: a field that is an equation rewrites `h` left to right -/
example (T : Tank) (P : ℝ → Prop) (G : Prop) (h : P (T.level 0)) (g : P 7 → G) : G := by
  rw [T.start] at h
  exact g h

/-! ### R3. `constructor` on `y ∈ Set.Icc a b` · goal list: one goal → the two bounds -/
example (a b y : ℝ) (h₁ : a ≤ y) (h₂ : y ≤ b) : y ∈ Set.Icc a b := by
  constructor
  · exact h₁
  · exact h₂

/-! ### R4. `have h1 := h hy` · context: an inclusion `h : S ⊆ T` turns `y ∈ S` into `y ∈ T` -/
example (S T : Set ℝ) (y : ℝ) (G : Prop) (h : S ⊆ T) (hy : y ∈ S) (g : y ∈ T → G) : G := by
  have h1 := h hy
  exact g h1

/-! ### R5. `rw [Set.mem_image] at h` · context: membership in an image → an `∃` -/
example (S : Set ℝ) (f : ℝ → ℝ) (y : ℝ) (G : Prop) (h : y ∈ f '' S)
    (g : (∃ x ∈ S, f x = y) → G) : G := by
  rw [Set.mem_image] at h
  exact g h

/-! ### R6. `unfold D` · goal: the defined name `D` → its body. `unfold D at h` does it in `h` -/
example (c x : ℝ) (P : ℝ → Prop) (h : P (if c ≤ x then 0 else 5)) : P (shipping c x) := by
  unfold shipping
  exact h

example (c x : ℝ) (P : ℝ → Prop) (G : Prop) (h : P (shipping c x))
    (g : P (if c ≤ x then 0 else 5) → G) : G := by
  unfold shipping at h
  exact g h

/-! ### R7. `split_ifs with h` · goal list: one goal → two; context gains the condition or its negation -/
example (a b s t : ℝ) (P : ℝ → Prop) (hs : a ≤ b → P s) (ht : ¬a ≤ b → P t) :
    P (if a ≤ b then s else t) := by
  split_ifs with h
  · exact hs h
  · exact ht h

/-! ### R8. `linarith` · closes a linear `≤`, `<` or `=` that follows from the hypotheses
It reads `¬a ≤ b` as `b < a`, reads `(s, t).1` as `s` and `(s, t).2` as `t`, and proves an equation
by proving `≤` both ways. -/
example (a b s : ℝ) (h : ¬a ≤ b) : 0 ≤ (a - b, s).1 := by
  linarith

example (a b s : ℝ) (h₁ : a ≤ b) (h₂ : 0 ≤ (s, a - b).2) : a = b := by
  linarith

/-! ### R9. `constructor` on `A ↔ B` · goal list: one goal → the two directions -/
example (A B : Prop) (h₁ : A → B) (h₂ : B → A) : A ↔ B := by
  constructor
  · exact h₁
  · exact h₂

/-! ### R10. `have h1 := h a` · context: a `∀` fact is used for one chosen value `a`
`α` can be any type, a structure included. `h` stays, so it can be used again for another value. -/
example {α : Type} (Q : α → Prop) (a : α) (G : Prop) (h : ∀ y, Q y) (g : Q a → G) : G := by
  have h1 := h a
  exact g h1

/-! ### R11. `split_ifs at h with hc` · goal list: one goal → two; the `if` inside `h` is resolved
The goal `G` itself does not change, so it must be proved twice. -/
example (a b s t : ℝ) (P : ℝ → Prop) (G : Prop) (h : P (if a ≤ b then s else t))
    (gs : a ≤ b → P s → G) (gt : ¬a ≤ b → P t → G) : G := by
  split_ifs at h with hc
  · exact gs hc h
  · exact gt hc h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A temperature that goes from -1 at 2 o'clock to 3 at 5 o'clock is 0 in between: R1 → R5 -/
example (temp : ℝ → ℝ) (hc : ContinuousOn temp (Set.Icc 2 5)) (h2 : temp 2 = -1)
    (h5 : temp 5 = 3) : ∃ t ∈ Set.Icc (2 : ℝ) 5, temp t = 0 := by
  have h := intermediate_value_Icc (by norm_num) hc
  rw [h2, h5] at h
  have hy : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 3 := by constructor <;> norm_num
  have h1 := h hy
  rw [Set.mem_image] at h1
  exact h1

/-! ### W2. If a budget `m` covers shipping under every threshold `c`, then `5 ≤ m`: R10, R6, R11, R8
The threshold must be chosen so that shipping is not free: `x + 1` works. The case `x + 1 ≤ x` is
impossible, and `linarith` closes it from that contradiction. -/
example (x m : ℝ) (h : ∀ c, shipping c x ≤ m) : 5 ≤ m := by
  have h1 := h (x + 1)
  unfold shipping at h1
  split_ifs at h1 with hc
  · linarith
  · linarith

/-! ### W3. The converse: a budget of at least 5 covers shipping under every threshold: R6, R7, R8 -/
example (x m : ℝ) (h : 5 ≤ m) : ∀ c, shipping c x ≤ m := by
  intro c
  unfold shipping
  split_ifs with hc
  · linarith
  · linarith

end M299Guide
