/- Guide for M258 (One-time pad perfect secrecy).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use toy objects (the doubling map `twice`, negation `fun k => -k`, digit strings over
`ZMod 3`), NOT the exercise's `enc`; every tactic behaves the same way on both.
Part W: worked combinations on those toy objects.
Assumed: Lean basics (E001–E033), E149 (`unfold`, a `rw` chain). Uses Mathlib's `PMF`.
-/
import Mathlib

namespace M258Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- Doubling in an additive group. -/
def twice {G : Type} [AddGroup G] (x : G) : G := x + x

/-! # Part R · Reference entries -/

/-! ## Distributions: equality, `map`, sums -/

/-! ### R1. `ext c` (lemma `PMF.ext`) · goal `p = q` → context gains `c`, goal `p c = q c` -/
example {α : Type} (p q : PMF α) (h : ∀ x, p x = q x) : p = q := by
  ext c
  exact h c

/-! ### R2. `PMF.map_apply` · goal: `(PMF.map f p) b` → a sum over all inputs `a`
Each term is `p a` when `f a` hits `b`, and `0` otherwise. (`open Classical in` only lets the
example write that `if`; in the exercise Lean supplies it.) -/
open Classical in
example {α β : Type} (f : α → β) (p : PMF α) (b : β) (P : ENNReal → Prop)
    (h : P (∑' a, if b = f a then p a else 0)) : P (PMF.map f p b) := by
  rw [PMF.map_apply]
  exact h

/-! ### R3. `tsum_eq_single a` · goal: `∑' x, f x` → `f a`, plus the side goal "every other term is 0" -/
example {α : Type} (f : α → ENNReal) (a : α) (P : ENNReal → Prop) (h : P (f a))
    (hz : ∀ b, b ≠ a → f b = 0) : P (∑' x, f x) := by
  rw [tsum_eq_single a]
  exact h
  exact hz

/-! ## Unfolding and cancelling in a group -/

/-! ### R4. `unfold d` / `unfold d at h` · goal or hypothesis: the name `d` → its body -/
example {G : Type} [AddGroup G] (x : G) (P : G → Prop) (h : P (x + x)) : P (twice x) := by
  unfold twice
  exact h

example {G : Type} [AddGroup G] (x y : G) (hx : y = twice x) : y = x + x := by
  unfold twice at hx
  exact hx

/-! ### R5. `add_neg_cancel_left` · `a + (-a + b) = b` -/
example {G : Type} [AddGroup G] (a b : G) (P : G → Prop) (h : P b) : P (a + (-a + b)) := by
  rw [add_neg_cancel_left]
  exact h

/-! ### R6. `neg_add_cancel_left` · `-a + (a + b) = b` -/
example {G : Type} [AddGroup G] (a b : G) (P : G → Prop) (h : P b) : P (-a + (a + b)) := by
  rw [neg_add_cancel_left]
  exact h

/-! ## `if` branches -/

/-! ### R7. `if_pos rfl` · goal: `if a = a then x else y` → `x` -/
example {α β : Type} [DecidableEq α] (a : α) (x y : β) (P : β → Prop) (h : P x) :
    P (if a = a then x else y) := by
  rw [if_pos rfl]
  exact h

/-! ### R8. `if_neg` · goal: `if p then x else y` → `y`, plus the side goal `¬p` -/
example {β : Type} (p : Prop) [Decidable p] (x y : β) (P : β → Prop) (h : P y) (hp : ¬p) :
    P (if p then x else y) := by
  rw [if_neg]
  exact h
  exact hp

/-! ## Introducing and using hypotheses -/

/-! ### R9. `intro` · goal `∀ b, b ≠ a → Q b` → context gains `b` and `hb`; `¬p` is `p → False` -/
example {α : Type} (a : α) (Q : α → Prop) (h : ∀ b, Q b) : ∀ b, b ≠ a → Q b := by
  intro b hb
  exact h b

example (p : Prop) (hn : p → False) : ¬p := by
  intro hp
  exact hn hp

/-! ### R10. `apply hb` with `hb : b ≠ a` · goal `False` → goal `b = a` -/
example {α : Type} (a b : α) (hb : b ≠ a) (e : b = a) : False := by
  apply hb
  exact e

/-! ## Uniform distributions and counting -/

/-! ### R11. `PMF.uniformOfFintype_apply` · `uniformOfFintype α a = (↑(Fintype.card α))⁻¹`
One `rw` fixes `a` at its first match, so a goal with two points needs two `rw`s. -/
example {α : Type} [Fintype α] [Nonempty α] (a b : α) :
    PMF.uniformOfFintype α a = PMF.uniformOfFintype α b := by
  rw [PMF.uniformOfFintype_apply]
  rw [PMF.uniformOfFintype_apply]

/-! ### R12. `rw [thm]` with an earlier theorem (here a hypothesis `hg`) · rewrites one side only
The first match fixes `thm`'s variables, so the other side keeps its own argument. -/
example {α β : Type} (g : α → β) (z : β) (hg : ∀ a, g a = z) (a b : α) : g a = g b := by
  rw [hg]
  rw [hg]

/-! ### R13. `simp` · closes a uniform probability on a concrete finite type
It evaluates `uniformOfFintype_apply` (R11) and counts the type: functions, `ZMod n`, `Fin n`, and
the cast of the power (`simp?` reports `PMF.uniformOfFintype_apply`, `Fintype.card_pi`, `ZMod.card`,
`Finset.prod_const`, `Finset.card_univ`, `Fintype.card_fin`, `Nat.cast_pow`, `Nat.cast_ofNat`).
Here: strings of `n` digits mod 3. -/
example (n : ℕ) (c : Fin n → ZMod 3) : PMF.uniformOfFintype (Fin n → ZMod 3) c = (3 ^ n)⁻¹ := by
  simp

/-! # Part W · Worked combinations (toy objects, not the exercise's) -/

/-! ### W1. Negating a uniform element of a group gives a uniform element: R1, R2, R3, R7, R11,
then R9, R8, R9, R10 with `neg_neg : - -a = a`. -/
example {G : Type} [AddGroup G] [Fintype G] :
    PMF.map (fun k => -k) (PMF.uniformOfFintype G) = PMF.uniformOfFintype G := by
  ext c
  rw [PMF.map_apply]
  rw [tsum_eq_single (-c)]
  rw [neg_neg, if_pos rfl]
  rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]
  intro k hk
  rw [if_neg]
  intro h
  apply hk
  rw [h, neg_neg]

end M258Guide
