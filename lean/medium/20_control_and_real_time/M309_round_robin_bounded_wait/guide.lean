/- Guide for M309 (Round robin: waiting is bounded by (n-1)·q).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`G` stands for "the rest of your goal": the step changes only the part shown inside `G (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (kilometres walked, a pill box).
Assumed: Lean basics.
-/
import Mathlib

namespace M309Guide

/-! # Part R · Reference entries -/

/-! ## Induction and sums -/

/-! ### R1. `induction b with` · goal → two goals; context of the second gains `ih`
Written with `?_`, both cases show up as goals; in a proof you put the tactics after each `=>`. -/
example (A : ℕ → Prop) (h0 : A 0) (h1 : ∀ b, A b → A (b + 1)) (b : ℕ) : A b := by
  induction b with | zero => ?_ | succ b ih => ?_
  · exact h0
  · exact h1 b ih

/-! ### R2. `unfold D`, `unfold D at ha` · goal or context: the name `D` and its arguments → its body -/
def between (a b x : ℕ) : Prop := a ≤ x ∧ x < b
example (a b x : ℕ) (h : a ≤ x ∧ x < b) : between a b x := by
  unfold between
  exact h

example (a b x : ℕ) (A : Prop) (ha : between a b x) (h : a ≤ x ∧ x < b → A) : A := by
  unfold between at ha
  exact h ha

/-! ### R3. `rw [← Nat.add_assoc]` · goal: `a + (b + 1)` → `a + b + 1` -/
example (a b : ℕ) (G : ℕ → Prop) (h : G (a + b + 1)) : G (a + (b + 1)) := by
  rw [← Nat.add_assoc]
  exact h

/-! ### R4. `rw [Finset.sum_range_succ]` · goal: a sum over `range (b + 1)` → shorter sum + last term -/
example (f : ℕ → ℕ) (b : ℕ) (G : ℕ → Prop) (h : G (∑ j ∈ Finset.range b, f j + f b)) :
    G (∑ j ∈ Finset.range (b + 1), f j) := by
  rw [Finset.sum_range_succ]
  exact h

/-! ### R5. `have h3 := hall a` · context gains the `∀` statement at the value `a` -/
example (f : ℕ → ℕ) (c a : ℕ) (A : Prop) (hall : ∀ x, f x ≤ c) (h : f a ≤ c → A) : A := by
  have h3 := hall a
  exact h h3

/-! ### R6. `rw [Nat.succ_mul]` · goal: `(b + 1) * c` → `b * c + c` -/
example (b c : ℕ) (G : ℕ → Prop) (h : G (b * c + c)) : G ((b + 1) * c) := by
  rw [Nat.succ_mul]
  exact h

/-! ### R7. `omega` · closes linear facts over `ℕ` and `ℤ`; other terms count as unknown numbers
`f a` and `b * c` are such unknowns here: only their names matter. -/
example (f : ℕ → ℕ) (a b c x : ℕ) (h1 : x ≤ b * c) (h2 : f a ≤ c) : x + f a ≤ b * c + c := by
  omega

/-- It knows that `a - b` stops at 0 in `ℕ`, so it needs `b ≤ a` in the context for this equation. -/
example (a b : ℕ) (h1 : b ≤ a) : b + (a - b) = a := by
  omega

/-! ## Remainders and witnesses -/

/-! ### R8. `Nat.mod_lt a hb` · context gains `a % b < b`; `hb` is a proof of `b > 0` -/
example (a b c : ℕ) (A : Prop) (hc : c < b) (h : a % b < b → A) : A := by
  have h3 : a % b < b := Nat.mod_lt a (by omega)
  exact h h3

/-! ### R9. `rcases Nat.lt_or_gt_of_ne hab with h3 | h3` · goal → two goals: `a < b`, `a > b` -/
example (a b : ℕ) (A : Prop) (hab : a ≠ b) (h1 : a < b → A) (h2 : a > b → A) : A := by
  rcases Nat.lt_or_gt_of_ne hab with h3 | h3
  · exact h1 h3
  · exact h2 h3

/-! ### R10. `refine ⟨e, by omega, by omega, ?_⟩` · goal: `∃ x, … ∧ … ∧ A x` → `A e` -/
example (A : ℕ → Prop) (a : ℕ) (ha : 4 ≤ a) (h : A (a - 3)) : ∃ x, 1 ≤ x ∧ x ≤ a ∧ A x := by
  refine ⟨a - 3, by omega, by omega, ?_⟩
  exact h

/-! ### R11. `rw [← Nat.mod_add_mod]` · goal: `(a + b) % c` → `(a % c + b) % c` -/
example (a b c : ℕ) (G : ℕ → Prop) (h : G ((a % c + b) % c)) : G ((a + b) % c) := by
  rw [← Nat.mod_add_mod]
  exact h

/-! ### R12. `rw [Nat.add_mod_right]` · goal: `(a + b) % b` → `a % b` -/
example (a b : ℕ) (G : ℕ → Prop) (h : G (a % b)) : G ((a + b) % b) := by
  rw [Nat.add_mod_right]
  exact h

/-! ### R13. `rw [Nat.mod_eq_of_lt hab]` with `hab : a < b` · goal: `a % b` → `a` -/
example (a b : ℕ) (hab : a < b) (G : ℕ → Prop) (h : G a) : G (a % b) := by
  rw [Nat.mod_eq_of_lt hab]
  exact h

/-! ## Using facts and theorems -/

/-! ### R14. `obtain ⟨…⟩ := e` · context gains the parts of an `∧` or an `∃` -/
example (A B D : Prop) (hab : A ∧ B) (h : A → B → D) : D := by
  obtain ⟨h1, h2⟩ := hab
  exact h h1 h2

/-- A defined name in front of the `∧` is no obstacle: `obtain` opens `between` (R2) by itself. -/
example (a b x : ℕ) (D : Prop) (ha : between a b x) (h : a ≤ x → x < b → D) : D := by
  obtain ⟨h1, h2⟩ := ha
  exact h h1 h2

/-- `e` may be a theorem applied to its arguments; the names are the witness, then its properties. -/
example (A : ℕ → Prop) (B : ℕ → ℕ → Prop) (D : Prop) (thm : ∀ a, A a → ∃ x, 1 ≤ x ∧ B a x)
    (a : ℕ) (ha : A a) (h : ∀ x, 1 ≤ x → B a x → D) : D := by
  obtain ⟨x, hx, hb⟩ := thm a ha
  exact h x hx hb

/-! ### R15. `Nat.mul_le_mul_right c hab` · context gains `a * c ≤ b * c` from `hab : a ≤ b` -/
example (a b c : ℕ) (A : Prop) (hab : a ≤ b) (h : a * c ≤ b * c → A) : A := by
  have h3 : a * c ≤ b * c := Nat.mul_le_mul_right c hab
  exact h h3

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Someone who walks at least `c` km every day walks at least `b * c` km in `b` days
(R1, R4, R5, R6, R7) -/
example (km : ℕ → ℕ) (c : ℕ) (hc : ∀ j, c ≤ km j) (b : ℕ) :
    b * c ≤ ∑ j ∈ Finset.range b, km j := by
  induction b with | zero => ?_ | succ b ih => ?_
  · simp
  rw [Finset.sum_range_succ]
  have h3 := hc b
  rw [Nat.succ_mul]
  omega

/-! ### W2. A pill box has `b` compartments in a circle, and compartment `a % b` is used on day `a`.
Within `b` days it is the turn of compartment 0 (R8, R10, R11, R7). `Nat.mod_self` says `b % b = 0`. -/
example (a b : ℕ) (hb : 0 < b) : ∃ x, 1 ≤ x ∧ x ≤ b ∧ (a + x) % b = 0 := by
  have h3 : a % b < b := Nat.mod_lt a hb
  refine ⟨b - a % b, by omega, by omega, ?_⟩
  rw [← Nat.mod_add_mod]
  have h4 : a % b + (b - a % b) = b := by omega
  rw [h4]
  rw [Nat.mod_self]

/-! ### W3. `omega` needs the comparison of two products as a fact (R15, R7) -/
example (cost a b c : ℕ) (h1 : cost ≤ a * c) (h2 : a ≤ b) : cost ≤ b * c + 5 := by
  have h3 : a * c ≤ b * c := Nat.mul_le_mul_right c h2
  omega

end M309Guide
