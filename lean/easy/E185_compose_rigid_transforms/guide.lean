/- Guide for E185 (Composing rigid transforms).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (two bare rotations, no
translations).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

open Matrix

namespace E185Guide

/-! # Part R · Reference entries -/

/-! ## Unfolding operations on a structure -/

/-- A rectangle, given by its width and height. -/
structure Rect where
  w : ℝ
  h : ℝ

/-- Turn a rectangle on its side: the fields change places. -/
def Rect.turn (r : Rect) : Rect := ⟨r.h, r.w⟩

/-- A number computed from both fields, so that swapping them shows. -/
def Rect.cut (r : Rect) (c : ℝ) : ℝ := c * r.h + r.w

/-! ### R1. `simp only [D₁, D₂]` · goal: defined names → their bodies, everywhere in the goal
It also reads fields off a literal structure: `(⟨r.h, r.w⟩ : Rect).h` → `r.w`. -/
example (r : Rect) (c : ℝ) (P : ℝ → Prop) (h : P (c * r.w + r.h)) : P (r.turn.cut c) := by
  simp only [Rect.cut, Rect.turn]
  exact h

/-! ## From the group SO(3) to matrices -/

/-! ### R2. `rw [Submonoid.coe_mul]` · goal: cast of a product → product of the casts
`Submonoid.coe_mul : ↑(a * b) = ↑a * ↑b`. SO(n) is a `Submonoid` of the matrices, so this applies to
rotations: `*` on the left is the group's product, `*` on the right the matrix product. -/
example {M : Type} [Monoid M] (S : Submonoid M) (a b : S) (P : M → Prop) (h : P (↑a * ↑b)) :
    P ↑(a * b) := by
  rw [Submonoid.coe_mul]
  exact h

/-! ## Matrix times vector -/

/-! ### R3. `rw [Matrix.mulVec_add]` · goal: `M *ᵥ (u + v)` → `M *ᵥ u + M *ᵥ v` -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop)
    (h : P (M *ᵥ u + M *ᵥ v)) : P (M *ᵥ (u + v)) := by
  rw [Matrix.mulVec_add]
  exact h

/-! ### R4. `rw [Matrix.mulVec_mulVec]` · goal: `M *ᵥ N *ᵥ v` → `(M * N) *ᵥ v`
`*ᵥ` groups to the right: `M *ᵥ N *ᵥ v` is `M *ᵥ (N *ᵥ v)`, i.e. first `N`, then `M`. -/
example (M N : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop)
    (h : P ((M * N) *ᵥ v)) : P (M *ᵥ N *ᵥ v) := by
  rw [Matrix.mulVec_mulVec]
  exact h

/-! ## Regrouping a sum -/

/-! ### R5. `rw [add_assoc]` · goal: `a + b + c` → `a + (b + c)`
`+` groups to the left: `a + b + c` is `(a + b) + c`. Vectors `Fin 3 → ℝ` qualify for `α`. -/
example {α : Type} [AddSemigroup α] (a b c : α) (P : α → Prop) (h : P (a + (b + c))) :
    P (a + b + c) := by
  rw [add_assoc]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A product of two rotations applied to a sum: R2, R3, then R4 right to left, once per
vector. The last `rw` leaves `a = a`, which it closes by itself. -/
example (Q S : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    ((Q * S : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (u + v) =
      Q.1 *ᵥ S.1 *ᵥ u + Q.1 *ᵥ S.1 *ᵥ v := by
  rw [Submonoid.coe_mul]
  rw [Matrix.mulVec_add]
  rw [← Matrix.mulVec_mulVec]
  rw [← Matrix.mulVec_mulVec]

/-! ### W2. The product of two rotations is a rotation, with nothing to prove
An element of `Matrix.specialOrthogonalGroup (Fin 3) ℝ` is a matrix together with a proof that it is
a rotation (`.2`). The group's `*` builds the proof for the product. -/
example (Q S : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ((Q * S : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  exact (Q * S).2

end E185Guide
