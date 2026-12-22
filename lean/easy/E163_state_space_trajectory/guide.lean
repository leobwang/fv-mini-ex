/- Guide for E163 (Trajectory of a linear state-space system).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a water tank, another matrix).
Assumed: Lean basics.
-/
import Mathlib

open Matrix

namespace E163Guide

/-! # Part R · Reference entries -/

/-! ## Recursion on time -/

/-! ### R1. `induction k with | zero => ?_ | succ k ih => ?_` · goal list: one goal → two goals
Case `succ` gains the induction hypothesis `ih`. The entry writes `=> ?_` so that both cases show up as
goals; in the exercise you may put the tactics right after each `=>` instead. -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) (k : ℕ) : P k := by
  induction k with | zero => ?_ | succ k ih => ?_
  · exact h0
  · exact hs k ih

/-- The water level of a tank: `v` at time 0, and every step adds `u`. -/
def tank (u v : ℝ) : ℕ → ℝ
  | 0 => v
  | k + 1 => u + tank u v k

/-! ### R2. `rw [f]` for a recursive `f` · goal: one application of `f` → its defining equation
At time 0 the first equation applies, at time `k + 1` the second. -/
example (u v : ℝ) (P : ℝ → Prop) (h : P v) : P (tank u v 0) := by
  rw [tank]
  exact h
example (u v : ℝ) (k : ℕ) (P : ℝ → Prop) (h : P (u + tank u v k)) : P (tank u v (k + 1)) := by
  rw [tank]
  exact h

/-! ## Matrices, vectors and powers -/

/-! ### R3. `pow_zero` · goal: `a ^ 0` → `1` -/
example {M : Type} [Monoid M] (a : M) (P : M → Prop) (h : P 1) : P (a ^ 0) := by
  rw [pow_zero]
  exact h

/-! ### R4. `Matrix.one_mulVec` · goal: identity matrix times `v` → `v` -/
example {n : ℕ} (v : Fin n → ℝ) (P : (Fin n → ℝ) → Prop) (h : P v) :
    P ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) := by
  rw [one_mulVec]
  exact h

/-! ### R5. `Matrix.mulVec_mulVec` · goal: `N` then `M` applied to `v` → the product `M * N` applied once -/
example {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (P : (Fin n → ℝ) → Prop)
    (h : P ((M * N) *ᵥ v)) : P (M *ᵥ (N *ᵥ v)) := by
  rw [mulVec_mulVec]
  exact h

/-! ### R6. `pow_succ'` · goal: `a ^ (k + 1)` → `a * a ^ k`, the new factor on the LEFT -/
example {M : Type} [Monoid M] (a : M) (k : ℕ) (P : M → Prop) (h : P (a * a ^ k)) :
    P (a ^ (k + 1)) := by
  rw [pow_succ']
  exact h

/-! ### R7. `pow_succ` · goal: `a ^ (k + 1)` → `a ^ k * a`, the new factor on the RIGHT -/
example {M : Type} [Monoid M] (a : M) (k : ℕ) (P : M → Prop) (h : P (a ^ k * a)) :
    P (a ^ (k + 1)) := by
  rw [pow_succ]
  exact h

/-! ## Sums of times -/

/-! ### R8. `Nat.add_zero` · goal: `j + 0` → `j` -/
example (j : ℕ) (P : ℕ → Prop) (h : P j) : P (j + 0) := by
  rw [Nat.add_zero]
  exact h

/-! ### R9. `← Nat.add_assoc` · goal: `j + (k + 1)` → `j + k + 1`, which reads `(j + k) + 1` -/
example (j k : ℕ) (P : ℕ → Prop) (h : P (j + k + 1)) : P (j + (k + 1)) := by
  rw [← Nat.add_assoc]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Merge two matrices, then match the power: R5, R7
Here the single `B` acts first, so it ends up on the right of the product, and `pow_succ` is the one that fits. -/
example {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (m : ℕ) :
    B ^ m *ᵥ (B *ᵥ v) = B ^ (m + 1) *ᵥ v := by
  rw [mulVec_mulVec]
  rw [pow_succ]

/-! ### W2. Regroup the time, then unfold: R9, R2 -/
example (u v : ℝ) (j k : ℕ) : tank u v (j + (k + 1)) = u + tank u v (j + k) := by
  rw [← Nat.add_assoc]
  rw [tank]

end E163Guide
