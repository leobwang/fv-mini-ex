/- Guide for E176 (Global thread id decodes to block and thread).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Assumed: Lean basics (E001–E033).
-/

namespace E176Guide

/-! # Part R · Reference entries
All numbers are `Nat`. `a / b` rounds down and `a % b` is the remainder, so `a = a % b + b * (a / b)`.
Lean also defines `a / 0 = 0` and `a % 0 = a`. -/

/-! ## Unfolding a definition -/

/-- A definition for R1 and R8 (not the exercise's). -/
def sq (n : Nat) : Nat := n * n

/-! ### R1. `unfold D` · goal: the name `D` applied to arguments → its body -/
example (P : Nat → Prop) (n : Nat) (h : P (n * n)) : P (sq n) := by
  unfold sq
  exact h

/-! ## The quotient `(x + y * z) / y` -/

/-! ### R2. `Nat.zero_lt_of_lt` · `a < b → 0 < b` · context gains `hb : 0 < b` -/
example (a b : Nat) (h : a < b) (P : Prop) (g : 0 < b → P) : P := by
  have hb : 0 < b := Nat.zero_lt_of_lt h
  exact g hb

/-! ### R3. `Nat.add_mul_div_left` · `0 < y → (x + y * z) / y = x / y + z` · goal
Its arguments are `x z` and then the proof of `0 < y`; `y` itself is read off the goal. -/
example (x y z : Nat) (hy : 0 < y) (P : Nat → Prop) (h : P (x / y + z)) :
    P ((x + y * z) / y) := by
  rw [Nat.add_mul_div_left x z hy]
  exact h

/-! ### R4. `Nat.div_eq_of_lt` · `a < b → a / b = 0` · goal: `a / b` → `0` -/
example (a b : Nat) (hab : a < b) (P : Nat → Prop) (h : P 0) : P (a / b) := by
  rw [Nat.div_eq_of_lt hab]
  exact h

/-! ### R5. `Nat.zero_add` · `0 + n = n` · goal: `0 + n` → `n` -/
example (n : Nat) (P : Nat → Prop) (h : P n) : P (0 + n) := by
  rw [Nat.zero_add]
  exact h

/-! ## The remainder `(x + y * z) % y` -/

/-! ### R6. `Nat.add_mul_mod_self_left` · `(x + y * z) % y = x % y` · goal
No side condition: it also holds for `y = 0`. -/
example (x y z : Nat) (P : Nat → Prop) (h : P (x % y)) : P ((x + y * z) % y) := by
  rw [Nat.add_mul_mod_self_left]
  exact h

/-! ### R7. `Nat.mod_eq_of_lt` · `a < b → a % b = a` · goal: `a % b` → `a` -/
example (a b : Nat) (hab : a < b) (P : Nat → Prop) (h : P a) : P (a % b) := by
  rw [Nat.mod_eq_of_lt hab]
  exact h

/-! ## Reusing a general fact at concrete numbers -/

/-! ### R8. `exact ⟨h₁, h₂⟩` · closes `A ∧ B` from a proof of each half
`hP 3 : P (sq 3)` is accepted for `P (3 * 3)`, and `hQ 4 : Q (4 * 4)` for `Q (sq 4)`: `exact`
unfolds `sq` on either side while comparing. -/
example (P Q : Nat → Prop) (hP : ∀ k, P (sq k)) (hQ : ∀ k, Q (k * k)) :
    P (3 * 3) ∧ Q (sq 4) := by
  exact ⟨hP 3, hQ 4⟩

end E176Guide
