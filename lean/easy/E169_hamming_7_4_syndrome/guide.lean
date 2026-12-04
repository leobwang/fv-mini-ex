/- Guide for E169 (Hamming(7,4) codewords have zero syndrome).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (the 3-bit repetition code).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

open Matrix

namespace E169Guide

/-! # Part R · Reference entries -/

/-! ## Checking every case of a finite statement -/

/-! ### R1. `revert v` · context loses `v`; goal gains `∀ v, …`
The inverse of `intro v`. Needed before R2, which refuses a goal that mentions a variable. -/
example (P : (Fin 4 → ZMod 2) → Prop) (h : ∀ v, P v) (v : Fin 4 → ZMod 2) : P v := by
  revert v
  exact h

/-! ### R2. `decide` · closes `∀ v : Fin n → ZMod 2, …` by checking all `2 ^ n` vectors
`Fin n → ZMod 2` is a finite type with decidable equality, so Lean can enumerate it and
evaluate the statement on each vector. The same works for `∀ j : Fin n, …`. -/
example : ∀ v : Fin 2 → ZMod 2, v + v = 0 := by
  decide

/-! ## A single-bit error -/

/-! ### R3. `Pi.single_apply` · goal: entry `i` of `Pi.single j x` → `if i = j then x else 0`
`Pi.single j 1 : Fin n → ZMod 2` is the vector with a `1` at position `j` and `0` elsewhere: a
flip of bit `j`. `decide` evaluates it by itself; this entry only shows what it means. -/
example {α : Type} [Zero α] (i j : Fin 3) (x : α) (P : α → Prop) (h : P (if i = j then x else 0)) :
    P ((Pi.single j x : Fin 3 → α) i) := by
  rw [Pi.single_apply]
  exact h

/-! ## Linearity: the syndrome of a sum -/

/-! ### R4. `Matrix.mulVec_add` · goal: `M *ᵥ (x + y)` → `M *ᵥ x + M *ᵥ y` -/
example {α : Type} [NonUnitalNonAssocSemiring α] (M : Matrix (Fin 2) (Fin 3) α) (x y : Fin 3 → α)
    (P : (Fin 2 → α) → Prop) (h : P (M *ᵥ x + M *ᵥ y)) : P (M *ᵥ (x + y)) := by
  rw [Matrix.mulVec_add]
  exact h

/-! ### R5. `zero_add` · goal: `0 + a` → `a` (here `0` is the zero vector) -/
example {β : Type} [AddZeroClass β] (a : β) (P : β → Prop) (h : P a) : P (0 + a) := by
  rw [zero_add]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- The 3-bit repetition code: one data bit `b` is sent three times. Row `i` of `R` checks that
bits `i` and `i + 1` agree. -/
def R : Matrix (Fin 2) (Fin 3) (ZMod 2) := !![1, 1, 0; 0, 1, 1]
def rep (b : ZMod 2) : Fin 3 → ZMod 2 := ![b, b, b]

/-! ### W1. Every repetition codeword passes the check: R1, then R2 -/
theorem rep_ok (b : ZMod 2) : R *ᵥ rep b = 0 := by
  revert b
  decide

/-! ### W2. The syndrome of a flip at `j` is column `j` of `R`: R1, then R2 -/
theorem rep_flip (j : Fin 3) : R *ᵥ Pi.single j 1 = fun i => R i j := by
  revert j
  decide

/-! ### W3. A codeword with one flipped bit: R4 splits the syndrome, W1 and W2 evaluate the parts,
R5 drops the zero -/
example (b : ZMod 2) (j : Fin 3) : R *ᵥ (rep b + Pi.single j 1) = fun i => R i j := by
  rw [Matrix.mulVec_add]
  rw [rep_ok]
  rw [rep_flip]
  rw [zero_add]

/-! ### W4. The trap: `decide` on a goal with a variable in the context fails
Without the `revert`, `decide` stops with "Expected type must not contain free variables". After
it, the statement is checked for both values of `b`. -/
example (b : ZMod 2) : rep b + rep b = 0 := by
  revert b
  decide

end E169Guide
