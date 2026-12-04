/- Guide for E177 (An XOR swizzle is an involution over GF(2)).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a 2-bit swizzle).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

open Matrix

namespace E177Guide

/-! # Part R · Reference entries -/

/-! ## Concrete statements over GF(2) -/

/-! ### R1. `decide` · closes a statement about concrete `ZMod 2` values, matrices included
`ZMod 2` has two elements and decidable equality, and a matrix over it is a finite table, so Lean
can compute both sides and compare. Not for goals that mention a variable such as `v`. -/
example : (1 : ZMod 2) + 1 = 0 := by
  decide

/-! ## A vector equation → one goal per entry -/

/-! ### R2. `ext i` · goal `u = w` (vectors) → context gains `i`, goal is entry `i` -/
example {α : Type} (u w : Fin 3 → α) (h : ∀ i, u i = w i) : u = w := by
  ext i
  exact h i

/-! ### R3. `fin_cases i` · context loses `i : Fin 3`; goal → one goal per value `0, 1, 2` -/
example (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i
  exacts [h0, h1, h2]

/-! ## A literal matrix times a vector (`simp` applies R4, R7, R8, R9 by itself) -/

/-! ### R4. `Matrix.cons_mulVec`, `Matrix.empty_mulVec` · goal: `!![…] *ᵥ v` → the vector of
row-times-`v` dot products, one per row -/
example {α : Type} [NonUnitalNonAssocSemiring α] (a b c d e f p q r : α) (v : Fin 3 → α)
    (P : (Fin 3 → α) → Prop) (h : P ![![a, b, c] ⬝ᵥ v, ![d, e, f] ⬝ᵥ v, ![p, q, r] ⬝ᵥ v]) :
    P (!![a, b, c; d, e, f; p, q, r] *ᵥ v) := by
  simp only [Matrix.cons_mulVec, Matrix.empty_mulVec]
  exact h

/-! ### R5. `dotProduct` · goal: `u ⬝ᵥ v` → the sum `∑ i, u i * v i` -/
example {α : Type} [NonUnitalNonAssocSemiring α] (u v : Fin 3 → α) (P : α → Prop)
    (h : P (∑ i, u i * v i)) : P (u ⬝ᵥ v) := by
  simp only [dotProduct]
  exact h

/-! ### R6. `Fin.sum_univ_three` · goal: a sum over `Fin 3` → three terms -/
example {β : Type} [AddCommMonoid β] (f : Fin 3 → β) (P : β → Prop) (h : P (f 0 + f 1 + f 2)) :
    P (∑ i, f i) := by
  rw [Fin.sum_univ_three]
  exact h

/-! ### R7. Entries of literals: `simp` (`Matrix.of_apply`, `Matrix.cons_val_…`) · goal
`!![…] i j` → the entry in row `i`, column `j`; `![a, b, c] i` → entry `i` of the vector. -/
example {α : Type} (a b c d e f p q r : α) (P : α → α → Prop) (h : P c q) :
    P (!![a, b, c; d, e, f; p, q, r] 0 2) (![p, q, r] 1) := by
  simp
  exact h

/-! ### R8. Entry arithmetic: `simp` (`one_mul`, `zero_mul`, `add_zero`, …) · goal -/
example {α : Type} [Semiring α] (a b c : α) (P : α → Prop) (h : P (a + c)) :
    P (1 * a + 0 * b + 1 * c) := by
  simp
  exact h

/-! ### R9. Equation of two vector literals: `simp` · goal → one equation per entry
Entries that already agree disappear; when all agree, the goal is closed. -/
example {α : Type} (a b c x y z : α) (h : a = x ∧ b = y ∧ c = z) :
    ![a, b, c] = ![x, y, z] := by
  simp
  exact h

/-! ## Characteristic two: XOR twice cancels -/

/-! ### R10. `CharTwo.add_cancel_right` · `a + b + b = a` when `1 + 1 = 0` · goal
`[CharP R 2]` says `1 + 1 = 0` in `R`; `ZMod 2` has this instance. -/
example {R : Type} [Semiring R] [CharP R 2] (a b : R) (P : R → Prop) (h : P a) :
    P (a + b + b) := by
  rw [CharTwo.add_cancel_right]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- A 2-bit swizzle: bit 0 ^= bit 1 (offset `o ↦ o ^ (o >> 1)` on 2 bits). -/
def T : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 0, 1]

/-! ### W1. A concrete matrix equation over `ZMod 2`: R1 -/
example : T * T = 1 := by
  decide

/-! ### W2. The formula for `T *ᵥ v`, one step at a time: unfold `T`, R4, R5, then
`Fin.sum_univ_two` (R6 for two terms), then `simp` for R7, R8, R9 -/
example (v : Fin 2 → ZMod 2) : T *ᵥ v = ![v 0 + v 1, v 1] := by
  simp only [T]
  simp only [Matrix.cons_mulVec, Matrix.empty_mulVec]
  simp only [dotProduct]
  simp only [Fin.sum_univ_two]
  simp

/-! ### W3. The same in one `simp`: name `T`, R5 and the sum lemma -/
theorem T_mulVec (v : Fin 2 → ZMod 2) : T *ᵥ v = ![v 0 + v 1, v 1] := by
  simp [T, dotProduct, Fin.sum_univ_two]

/-! ### W4. The trap: without R5, `simp [T]` stops at `vecHead`/`vecTail`
`vecHead v` is `v 0` and `vecTail v` is `v` without entry 0; unfolding both finishes. -/
example (v : Fin 2 → ZMod 2) : T *ᵥ v = ![v 0 + v 1, v 1] := by
  simp [T]
  simp [Matrix.vecHead, Matrix.vecTail]

/-! ### W5. Over `Fin 3`, R5 without R6 stops at the sum: `simp` expands sums over `Fin 2` by
itself, but not over `Fin 3` -/
example (v : Fin 3 → ZMod 2) : ![1, 1, 0] ⬝ᵥ v = v 0 + v 1 := by
  simp [dotProduct]
  simp [Fin.sum_univ_three]

/-! ### W6. Applying `T` twice: rewrite with W3 twice, then R2, R3, then R7 with R10 -/
example (v : Fin 2 → ZMod 2) : T *ᵥ (T *ᵥ v) = v := by
  rw [T_mulVec]
  rw [T_mulVec]
  ext i
  fin_cases i
  all_goals simp [CharTwo.add_cancel_right]

end E177Guide
