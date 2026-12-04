/- Guide for E171 (Ring addressing with ZMod n).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (two-hop neighbours `fwd2`, `back2`,
and the reflection `i ↦ -i` of the ring).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E171Guide

/-- Two hops downstream. -/
def fwd2 {n : ℕ} (i : ZMod n) : ZMod n := i + 2

/-- Two hops upstream. -/
def back2 {n : ℕ} (i : ZMod n) : ZMod n := i - 2

/-- The ring read backwards: node i ↦ node -i. -/
def mirror {n : ℕ} (i : ZMod n) : ZMod n := -i

/-! # Part R · Reference entries -/

/-! ## Addresses: from a node to a natural number and back (both need `[NeZero n]`) -/

/-! ### R1. `ZMod.val_lt` · closes `a.val < n`
`ZMod.val_lt : ∀ {n : ℕ} [NeZero n] (a : ZMod n), a.val < n`. `a.val` is the number of `a` in 0 … n-1. -/
example {n : ℕ} [NeZero n] (a : ZMod n) : a.val < n := by
  exact ZMod.val_lt a

/-! ### R2. `ZMod.natCast_zmod_val` · goal: `↑a.val` (the address cast back into `ZMod n`) → `a`
`ZMod.natCast_zmod_val : ∀ {n : ℕ} [NeZero n] (a : ZMod n), (a.val : ZMod n) = a`. -/
example {n : ℕ} [NeZero n] (a : ZMod n) (P : ZMod n → Prop) (h : P a) : P (a.val : ZMod n) := by
  rw [ZMod.natCast_zmod_val]
  exact h

/-! ## Arithmetic on the ring -/

/-! ### R3. `rw [D]` · goal: the defined name `D`, applied to its argument → its body
With nested names, `rw` unfolds the one you give it, wherever it sits: outermost or inner. -/
example {n : ℕ} (i : ZMod n) (P : ZMod n → Prop) (h : P (i - 2 + 2)) : P (fwd2 (back2 i)) := by
  rw [fwd2]
  rw [back2]
  exact h

/-! ### R4. `ring` · closes an identity of commutative rings; `ZMod n` is one for every `n` -/
example {n : ℕ} (a b : ZMod n) : a + b - b = a := by
  ring

/-! ### R5. `ZMod.natCast_self` · goal: `↑n`, the number `n` cast into `ZMod n` → `0`
`ZMod.natCast_self : ∀ (n : ℕ), (n : ZMod n) = 0`. -/
example {n : ℕ} (P : ZMod n → Prop) (h : P 0) : P (n : ZMod n) := by
  rw [ZMod.natCast_self]
  exact h

/-! ### R6. `add_zero` · goal: `a + 0` → `a` -/
example {n : ℕ} (a : ZMod n) (P : ZMod n → Prop) (h : P a) : P (a + 0) := by
  rw [add_zero]
  exact h

/-! ## Bijections from a two-sided inverse -/

/-! ### R7. `Function.bijective_iff_has_inverse` · goal: `Bijective f` → an inverse `g` and its two laws
`Function.bijective_iff_has_inverse : Bijective f ↔ ∃ g, LeftInverse g f ∧ RightInverse g f`. -/
example {α β : Type} (f : α → β)
    (h : ∃ g, Function.LeftInverse g f ∧ Function.RightInverse g f) : Function.Bijective f := by
  rw [Function.bijective_iff_has_inverse]
  exact h

/-! ### R8. `refine ⟨g, ?_, ?_⟩` · goal: `∃ g, A g ∧ B g` → two goals `A g`, `B g`
One anonymous constructor fills the witness and splits the `∧`. `exact ⟨g, ha, hb⟩` does it in one go. -/
example {α β : Type} (f : α → β) (g : β → α) (hl : Function.LeftInverse g f)
    (hr : Function.RightInverse g f) :
    ∃ g, Function.LeftInverse g f ∧ Function.RightInverse g f := by
  refine ⟨g, ?_, ?_⟩
  exacts [hl, hr]

/-! ### R9. `intro x` on `LeftInverse g f` / `RightInverse g f` · goal: the law for one `x`
`LeftInverse g f` is by definition `∀ x, g (f x) = x`, and `RightInverse g f` is `∀ y, f (g y) = y`.
So a theorem of that `∀` shape proves the law as it stands, without `intro`. -/
example {α β : Type} (f : α → β) (g : β → α) (hl : ∀ x, g (f x) = x) :
    Function.LeftInverse g f := by
  intro x
  exact hl x

example {α β : Type} (f : α → β) (g : β → α) (hr : ∀ y, f (g y) = y) :
    Function.RightInverse g f := by
  intro y
  exact hr y

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Two hops back, then two hops forward: R3, then R4 -/
example {n : ℕ} (i : ZMod n) : fwd2 (back2 i) = i := by
  rw [fwd2, back2]
  ring

/-! ### W2. Twice n hops return home: R5 inside a product, then `ring` -/
example {n : ℕ} (i : ZMod n) : i + 2 * (n : ZMod n) = i := by
  rw [ZMod.natCast_self]
  ring

/-! ### W3. The mirror is its own inverse, so it is a bijection: R7, R8, R9 -/
theorem mirror_mirror {n : ℕ} (i : ZMod n) : mirror (mirror i) = i := by
  rw [mirror, mirror]
  ring

example {n : ℕ} : Function.Bijective (mirror : ZMod n → ZMod n) := by
  rw [Function.bijective_iff_has_inverse]
  exact ⟨mirror, mirror_mirror, mirror_mirror⟩

/-! ### W4. An address on a concrete ring: on 4 nodes, node 3's downstream is node 0 -/
example : ((3 : ZMod 4) + 1).val = 0 := by
  decide

end E171Guide
