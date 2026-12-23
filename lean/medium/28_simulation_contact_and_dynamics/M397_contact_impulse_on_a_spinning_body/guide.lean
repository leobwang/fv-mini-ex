/- Guide for M397 (Contact impulse on a spinning planar body: effective mass).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a rotated vector, a load split
along two directions, a spring).
Assumed: Lean basics.
-/
import Mathlib

namespace M397Guide

/-! # Part R · Reference entries -/

/-! ## Formulas -/

/-! ### R1. `simp only [f]` · goal: the name `f` → its body; a `let` and the field `.a` are computed too -/
structure Pair where
  a : ℝ
  b : ℝ
noncomputable def f (x y : ℝ) : Pair :=
  let s := x / y
  ⟨x - s, x + s⟩
example (x y : ℝ) (P : ℝ → Prop) (h : P (x - x / y)) : P (f x y).a := by
  simp only [f]
  exact h

/-! A name that is not in the list stays folded, and later tactics treat it as an unknown. -/
def g (x : ℝ) : ℝ := x ^ 2 + 1
noncomputable def q (x y : ℝ) : ℝ := y / g x
example (x y : ℝ) (P : ℝ → Prop) (h : P (y / g x)) : P (q x y) := by
  simp only [q]
  exact h

/-! ### R2. `field_simp` · goal: an equation with `/` → an equation without `/`
It must know that each denominator is not 0. `hb : 0 < b` in the context is enough. -/
example (b x y : ℝ) (hb : 0 < b) (h : x = b * y) : x / b = y := by
  field_simp
  exact h

/-! The denominator may be a folded name, if its sign is in the context. Here nothing is left to do. -/
example (x y : ℝ) (hg : 0 < g x) : y / g x * g x = y := by
  field_simp

/-! ### R3. `linear_combination c * h` · closes an equation that follows from the equation `h`
It checks with `ring` that (left - right of the goal) = `c` * (left - right of `h`).
You supply the multiplier `c`; it may be any expression. -/
example (x y z c : ℝ) (h : x + y = 1) : c * x + z + c * y = z + c := by
  linear_combination c * h

/-! ## Signs and inequalities -/

/-! ### R4. `positivity` · closes `0 ≤ X` and `0 < X`, reading `X` piece by piece
Squares are ≥ 0 by themselves. Any other variable needs its sign in the context. -/
example (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < 1 / a + x ^ 2 / b := by
  positivity

/-! A folded name or a subtraction has no visible sign: put its sign in the context first. -/
example (c x y : ℝ) (hg : 0 < g x) (hc : 0 ≤ 1 - c) : 0 ≤ (1 - c) * y ^ 2 / g x := by
  positivity

/-! ### R5. `apply div_nonneg` · goal list: `0 ≤ a / b` → `0 ≤ a` and `0 ≤ b` -/
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  apply div_nonneg
  exact ha
  exact hb

/-! ### R6. `nlinarith` · closes a goal that follows by multiplying hypotheses together -/
example (a x : ℝ) (ha : 0 ≤ a) (hx : x ≤ 0) : 0 ≤ -(2 + a) * x := by
  nlinarith
example (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : 0 ≤ 1 - a ^ 2 := by
  nlinarith

/-! ### R7. `linarith` · closes a goal that is a linear combination of hypotheses -/
example (A B C L : ℝ) (h1 : A - B = C) (h2 : C = -L) (h3 : 0 ≤ L) : A ≤ B := by
  linarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Finding the multiplier (R3): a rotated vector keeps its length
`linear_combination 0 * h` fails and prints what is missing. Factor that leftover as
(multiplier) * (u ^ 2 + w ^ 2 - 1). -/
example (x y u w : ℝ) (h : u ^ 2 + w ^ 2 = 1) :
    (u * x - w * y) ^ 2 + (w * x + u * y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination (x ^ 2 + y ^ 2) * h

/-! ### W2. The multiplier depends on whether you cleared denominators first (R2, R3) -/
example (b x u w : ℝ) (hb : 0 < b) (h : u ^ 2 + w ^ 2 = 1) :
    b * (x / b * u) ^ 2 + b * (x / b * w) ^ 2 = x ^ 2 / b := by
  field_simp
  linear_combination x ^ 2 * h

/-! ### W3. An identity about a named quotient (R1, R2): a spring of stiffness `c` under a load `x` -/
noncomputable def stretch (c x : ℝ) : ℝ := x / c
example (c x : ℝ) (hc : 0 < c) :
    c * stretch c x ^ 2 / 2 - x * stretch c x = -(x ^ 2 / (2 * c)) := by
  simp only [stretch]
  field_simp
  ring

end M397Guide
