/- Guide for M297 (Truthful payments are threshold prices).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` or `g` in an entry is often only there to finish the example.
R5–R8 act on a hypothesis, so `at h1` is part of the step and the goal `G` stays the same.
Part W: worked combinations on objects that are NOT the exercise's (delivery fees, a lower bound).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace M297Guide

/-- Delivery cost of an order of size `x`: nothing if `free x` holds, otherwise `fee x`.
`[DecidablePred free]` lets `if` test `free x`. -/
def cost (free : ℝ → Prop) [DecidablePred free] (fee : ℝ → ℝ) (x : ℝ) : ℝ :=
  if free x then 0 else fee x

/-- No order costs more to deliver than another. -/
def Flat (free : ℝ → Prop) [DecidablePred free] (fee : ℝ → ℝ) : Prop :=
  ∀ x y, cost free fee x ≤ cost free fee y

/-! # Part R · Reference entries -/

/-! ## Working on the goal -/

/-! ### R1. `intro x y` · context gains `x y`; the goal loses its `∀`
It also looks inside a defined Prop such as `Flat`, so no `unfold` is needed first. -/
example (free : ℝ → Prop) [DecidablePred free] (fee : ℝ → ℝ)
    (h : ∀ x y, cost free fee x ≤ cost free fee y) : Flat free fee := by
  intro x y
  exact h x y

/-! ### R2. `simp only [D]` · goal: the defined name `D` → its body, with the arguments put in
The rule `free` is `fun z => c ≤ z` here, and `free x` becomes `c ≤ x`. -/
example (c x : ℝ) (fee : ℝ → ℝ) (P : ℝ → Prop) (h : P (if c ≤ x then 0 else fee x)) :
    P (cost (fun z => c ≤ z) fee x) := by
  simp only [cost]
  exact h

/-! ### R3. `split_ifs with hc` · goal list: one goal → two; context gains the condition or its negation -/
example (a b s t : ℝ) (P : ℝ → Prop) (hs : a ≤ b → P s) (ht : ¬a ≤ b → P t) :
    P (if a ≤ b then s else t) := by
  split_ifs with hc
  · exact hs hc
  · exact ht hc

/-! ### R4. `linarith` · closes a linear `≤`, `<`, `=` or `False` that follows from the context
It reads `¬a ≤ b` as `b < a`, proves `=` from two `≤`, and closes any such goal when the hypotheses
contradict each other. -/
example (a s t : ℝ) (h1 : a - t ≤ a - s) : s ≤ t := by
  linarith

example (s t : ℝ) (h1 : s ≤ t) (h2 : t ≤ s) : s = t := by
  linarith

example (a b : ℝ) (h1 : a ≤ b) (h2 : ¬a ≤ b) : False := by
  linarith

/-! ## Using a `∀` hypothesis -/

/-! ### R5. `have h1 := h a b` · context gains `h` at the instance you choose; goal unchanged
It works although `h` is stated with the defined name `Flat`. -/
example (free : ℝ → Prop) [DecidablePred free] (fee : ℝ → ℝ) (a b : ℝ) (G : Prop)
    (h : Flat free fee) (g : cost free fee a ≤ cost free fee b → G) : G := by
  have h1 := h a b
  exact g h1

/-! ### R6. `simp only [D] at h1` · context: `D` → its body inside `h1`; goal unchanged -/
example (c x m : ℝ) (fee : ℝ → ℝ) (G : Prop) (h1 : cost (fun z => c ≤ z) fee x ≤ m)
    (g : (if c ≤ x then 0 else fee x) ≤ m → G) : G := by
  simp only [cost] at h1
  exact g h1

/-! ### R7. `split_ifs at h1 with hc` · goal list: one goal → two; `h1` loses its `if`
Both goals have the same `G`; they differ in `h1` and in the new hypothesis `hc`. -/
example (a b s t m : ℝ) (G : Prop) (h1 : (if a ≤ b then s else t) ≤ m)
    (gs : a ≤ b → s ≤ m → G) (gt : ¬a ≤ b → t ≤ m → G) : G := by
  split_ifs at h1 with hc
  · exact gs hc h1
  · exact gt hc h1

/-! ### R8. `rw [if_pos hc] at h1`, `rw [if_neg hc] at h1` · context: the `if` in `h1` → one branch
For a condition whose truth you already know. No extra goal appears. -/
example (a b s t m : ℝ) (G : Prop) (hc : a ≤ b) (h1 : (if a ≤ b then s else t) ≤ m)
    (g : s ≤ m → G) : G := by
  rw [if_pos hc] at h1
  exact g h1

example (a b s t m : ℝ) (G : Prop) (hc : ¬a ≤ b) (h1 : (if a ≤ b then s else t) ≤ m)
    (g : t ≤ m → G) : G := by
  rw [if_neg hc] at h1
  exact g h1

/-! ## Contradiction, reflexivity -/

/-! ### R9. `by_contra hc` · context gains the negated goal; the goal becomes `False`
Before a plain `linarith` it is optional: for a goal `≤` or `<`, `linarith` does this by itself. It
helps you see the negated goal, and it is needed when an earlier step uses `hc`, as in W2. -/
example (a b : ℝ) (g : ¬a ≤ b → False) : a ≤ b := by
  by_contra hc
  exact g hc

/-! ### R10. `le_rfl` · a proof of `a ≤ a`, to pass as an argument -/
example (a : ℝ) (T G : Prop) (h : a ≤ a → T) (g : T → G) : G := by
  have h1 := h le_rfl
  exact g h1

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. One well-chosen instance: R5 → R6 → R7 → R4
Orders of size at least `c` are delivered free, and no order costs more than another. So a small order
`x` has a fee of at most 0: compare it with an order that is free. In the cases that cannot happen,
such as `c ≤ x`, `linarith` finds the contradiction. -/
example (c x : ℝ) (fee : ℝ → ℝ) (h : Flat (fun z => c ≤ z) fee) (hx : x < c) : fee x ≤ 0 := by
  have h1 := h x c
  simp only [cost] at h1
  split_ifs at h1 with hxc hcc hcc
  all_goals linarith

/-! ### W2. Contradiction with a number you choose: R9 → R5 → R4
If `m` is at most every number above `c`, then `m ≤ c`. Otherwise `c < m`, and a number strictly
between them breaks `h`. Here `h` also asks for a proof of `c < …`, given by `(by linarith)`. -/
example (c m : ℝ) (h : ∀ y, c < y → m ≤ y) : m ≤ c := by
  by_contra hc
  have h1 := h ((c + m) / 2) (by linarith)
  linarith

end M297Guide
