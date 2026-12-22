/- Guide for M304 (Position measurements are enough; velocity measurements are not).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a water tank, other matrices).
Assumed: Lean basics.
-/
import Mathlib

open Matrix

namespace M304Guide

/-! # Part R · Reference entries -/

/-! ## Vectors -/

/-! ### R1. `![a, b]` · the vector with coordinates `a`, `b`; `simp` reads off a coordinate
It is a term of type `Fin 2 → ℝ`, so it can be the whole body of a definition. -/
def pair (a b : ℝ) : Fin 2 → ℝ := ![b, a - 2]
example (a b : ℝ) (P : ℝ → ℝ → Prop) (h : P a b) : P (![a, b] 0) (![a, b] 1) := by
  simp
  exact h

/-! ## Unfolding -/

/-- The water level of a tank: `v` at time 0, and every step adds `u`. -/
def tank (u v : ℝ) : ℕ → ℝ
  | 0 => v
  | k + 1 => u + tank u v k

/-! ### R2. `rw [f]` for a recursive `f` · goal: one application of `f` → its defining equation
At time 0 the first equation applies, at time `k + 1` the second. The literal `1` counts as `0 + 1`. -/
example (u v : ℝ) (P : ℝ → Prop) (h : P v) : P (tank u v 0) := by
  rw [tank]
  exact h
example (u v : ℝ) (P : ℝ → Prop) (h : P (u + tank u v 0)) : P (tank u v 1) := by
  rw [tank]
  exact h
example (u v : ℝ) (k : ℕ) (P : ℝ → Prop) (h : P (u + tank u v k)) : P (tank u v (k + 1)) := by
  rw [tank]
  exact h

/-! ### R3. Unfold a definition: `simp only [D]` · goal: the name → its body -/
def D : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]
example (P : Matrix (Fin 2) (Fin 2) ℝ → Prop) (h : P !![1, 2; 3, 4]) : P D := by
  simp only [D]
  exact h
example (a b : ℝ) (P : (Fin 2 → ℝ) → Prop) (h : P ![b, a - 2]) : P (pair a b) := by
  simp only [pair]
  exact h

/-! ## Matrix times vector → numbers (one `simp` call does R3–R7) -/

/-! ### R4. `Matrix.mulVec` · goal: coordinate `i` of `M *ᵥ v` → row `i` of `M`, dot `v` -/
example (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (i : Fin 2) (P : ℝ → Prop)
    (h : P ((fun j => M i j) ⬝ᵥ v)) : P ((M *ᵥ v) i) := by
  simp only [Matrix.mulVec]
  exact h

/-! ### R5. `dotProduct` · goal: `v ⬝ᵥ w` → a sum of products -/
example (v w : Fin 2 → ℝ) (P : ℝ → Prop) (h : P (∑ i, v i * w i)) : P (v ⬝ᵥ w) := by
  simp only [dotProduct]
  exact h

/-! ### R6. `Fin.sum_univ_two` · goal: a sum over `Fin 2` → two terms -/
example (f : Fin 2 → ℝ) (P : ℝ → Prop) (h : P (f 0 + f 1)) : P (∑ i, f i) := by
  simp only [Fin.sum_univ_two]
  exact h

/-! ### R7. Entry of a literal `!![a, b; c, d] i j` · goal: the entry itself -/
example (a b c d : ℝ) (P : ℝ → Prop) (h : P c) : P (!![a, b; c, d] 1 0) := by
  simp
  exact h

/-! ## Equal vectors -/

/-! ### R8. `ext i` on vectors · context gains `i`; goal `v = w` → `v i = w i` -/
example (v w : Fin 2 → ℝ) (h : ∀ i, v i = w i) : v = w := by
  ext i
  exact h i

/-! ### R9. `fin_cases i` · context loses `i : Fin 2`; goal → one goal per value of `i`
`(fun i => i) ⟨0, ⋯⟩` is how Lean prints the index `0`; `simp` turns it into `0`. -/
example (v w : Fin 2 → ℝ) (h0 : v 0 = w 0) (h1 : v 1 = w 1) (i : Fin 2) : v i = w i := by
  fin_cases i
  · exact h0
  · exact h1

/-! ### R10. `ring` · closes an identity between polynomials -/
example (a b : ℝ) : 2 * (a + b) - 2 * b = 2 * a := by
  ring

/-! ## Different vectors -/

/-! ### R11. `refine ⟨v, w, ?_, ?_⟩` · goal: `∃ x x', … ∧ …` → two goals about the vectors you chose -/
example (Q S : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) (v w : Fin 2 → ℝ) (hq : Q v w) (hs : S v w) :
    ∃ x x', Q x x' ∧ S x x' := by
  refine ⟨v, w, ?_, ?_⟩
  · exact hq
  · exact hs

/-! ### R12. `intro h` on `v ≠ w` · context gains `h : v = w`; goal → `False` -/
example (v w : Fin 2 → ℝ) (f : v = w → False) : v ≠ w := by
  intro h
  exact f h

/-! ### R13. `have h0 := congrFun h i` · context: from `h : v = w`, the equation at coordinate `i` -/
example (v w : Fin 2 → ℝ) (T : Prop) (t : v 0 = w 0 → T) (h : v = w) : T := by
  have h0 := congrFun h 0
  exact t h0

/-! ### R14. `simp at h` · closes the goal when `h` is a false equation between numbers -/
example (T : Prop) (h : (3 : ℝ) = 5) : T := by
  simp at h

/-! ## All times -/

/-! ### R15. `induction k with | zero => ?_ | succ k ih => ?_` · goal list: one goal → two goals
Case `succ` gains the induction hypothesis `ih`. The entry writes `=> ?_` so that both cases show up as
goals; in the exercise you may put the tactics right after each `=>` instead. -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) (k : ℕ) : P k := by
  induction k with | zero => ?_ | succ k ih => ?_
  · exact h0
  · exact hs k ih

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. One coordinate of a matrix-vector product as a formula: one `simp` with R3–R7 -/
def K : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 3, 5]
example (v : Fin 2 → ℝ) : (K *ᵥ v) 1 = 3 * v 0 + 5 * v 1 := by
  simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### W2. A vector rebuilt from two numbers: R8, R9, then `simp` with the definition (R3, R1) -/
example (v : Fin 2 → ℝ) : pair (v 1 + 2) (v 0) = v := by
  ext i
  fin_cases i
  · simp [pair]
  · simp [pair]

/-- Two containers that trade their contents in every step. -/
def swap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
def level (v : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => v
  | k + 1 => swap *ᵥ level v k

/-! ### W3. A quantity that never changes: first one step from ANY state, then induction (R15, R2) -/
theorem swap_total (w : Fin 2 → ℝ) : (swap *ᵥ w) 0 + (swap *ᵥ w) 1 = w 0 + w 1 := by
  simp [swap, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

-- the case `succ` on its own
example (v : Fin 2 → ℝ) (k : ℕ) (ih : level v k 0 + level v k 1 = v 0 + v 1) :
    level v (k + 1) 0 + level v (k + 1) 1 = v 0 + v 1 := by
  rw [level]
  rw [swap_total]
  rw [ih]

-- the whole induction
example (v : Fin 2 → ℝ) (k : ℕ) : level v k 0 + level v k 1 = v 0 + v 1 := by
  induction k with
  | zero => rw [level]
  | succ k ih => rw [level, swap_total, ih]

/-! ### W4. Two literal vectors that differ, here at index 1: R12, R13, R14 -/
example : (![7, 3] : Fin 2 → ℝ) ≠ ![7, 5] := by
  intro h
  have h1 := congrFun h 1
  simp at h1
-- on two literal vectors `simp` alone also works
example : (![7, 3] : Fin 2 → ℝ) ≠ ![7, 5] := by
  simp

end M304Guide
