/- Guide for E186 (Pinhole camera: back-projection at known depth).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`C` stands for "the rest of your goal": the step changes only the part shown inside `C (…)`. (Other guides
call it `P`; here `P` is the exercise's point.) A hypothesis `h` in an entry is only there to finish the
example; it shows what the goal became.
Part W: worked combinations on a sensor that is NOT the exercise's camera.
Assumed: Lean basics.
-/
import Mathlib

namespace E186Guide

/-! # Part R · Reference entries -/

/-! ## Equation between vectors → coordinates -/

/-! ### R1. `ext i` (lemma `funext`) · goal `v = w` → context gains `i`, goal is one coordinate -/
example {α : Type} (v w : Fin 3 → α) (h : ∀ i, v i = w i) : v = w := by
  ext i
  exact h i

/-! ### R2. `fin_cases i` · context loses `i : Fin 3`; goal → one goal per value of `i`
`(fun i => i) ⟨0, ⋯⟩` is how Lean prints the index `0`. -/
example (C : Fin 3 → Prop) (h0 : C 0) (h1 : C 1) (h2 : C 2) (i : Fin 3) : C i := by
  fin_cases i
  exacts [h0, h1, h2]

/-! ## Evaluating one coordinate -/

/-! ### R3. Unfold a definition: `simp only [g]` · goal: `g a b` → the body of `g` at `a`, `b` -/
def g (a b : ℝ) : ℝ × ℝ := (a + b, a * b)
example (a b : ℝ) (C : ℝ × ℝ → Prop) (h : C (a + b, a * b)) : C (g a b) := by
  simp only [g]
  exact h

/-! ### R4. Component of a pair: `simp only []` · goal: `(a, b).1` → `a`, `(a, b).2` → `b`
Plain `simp` does this too. -/
example {α β : Type} (a : α) (b : β) (C : α → β → Prop) (h : C a b) : C (a, b).1 (a, b).2 := by
  simp only []
  exact h

/-! ### R5. Entry of a vector literal `![a, b, c] i`: `simp` (`Matrix.cons_val_…`) · goal -/
example {α : Type} (a b c : α) (C : α → Prop) (h : C b) : C (![a, b, c] 1) := by
  simp
  exact h

/-! ### R6. `add_sub_cancel_right` · `a + b - b = a` · goal; `simp` applies it by itself -/
example {α : Type} [AddGroup α] (a b : α) (C : α → Prop) (h : C a) : C (a + b - b) := by
  rw [add_sub_cancel_right]
  exact h

/-! ## Fractions -/

/-! ### R7. `field_simp` · goal: denominators cleared, using `hb : b ≠ 0` from the context
It closes the goal when both sides become the same. -/
example (a b c : ℝ) (hb : b ≠ 0) (h : a = b * c) : a / b = c := by
  field_simp
  exact h

example (a b : ℝ) (hb : b ≠ 0) : b * (a / b) = a := by
  field_simp

/-! # Part W · Worked combinations (not the exercise's camera) -/

/-! ### W1. A two-axis sensor: `enc` divides by a gain `k` and adds an offset `o`; `dec` undoes it
The route is the skeleton's: R1, R2, then `simp` with both names (R3–R6), then R7. -/
noncomputable def enc (k o : ℝ) (v : Fin 2 → ℝ) : ℝ × ℝ := (v 0 / k + o, v 1 / k + o)
def dec (k o : ℝ) (w : ℝ × ℝ) : Fin 2 → ℝ := ![k * (w.1 - o), k * (w.2 - o)]
example (k o : ℝ) (v : Fin 2 → ℝ) (hk : k ≠ 0) : dec k o (enc k o v) = v := by
  ext i
  fin_cases i
  all_goals simp [dec, enc]
  all_goals field_simp

/-! ### W2. Why the hypothesis `≠ 0` is needed: in Lean `a / 0 = 0`, so the round trip fails at `k = 0` -/
example : (0 : ℝ) * (5 / 0) ≠ 5 := by
  rw [div_zero]
  norm_num

end E186Guide
