/- Guide for M330 (Dally–Seitz with a channel numbering: no circular wait).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a hop-by-2 relation on ℕ, a
finite set of naturals).
Assumed: Lean basics, and `Relation.TransGen` with its constructors `single` and `tail` (E173).
-/
import Mathlib

namespace M330Guide

/-! # Part R · Reference entries -/

/-! ## Facts that hold along every chain -/

/-! ### R1. `induction h` on `h : Relation.TransGen r a b` · goal list: one goal per constructor
`single`: the chain is one step `a → b✝`. `tail`: a shorter chain `a → … → b✝` (with its induction
hypothesis) followed by one step `b✝ → c✝`. The end point `b` is replaced by a fresh one, so `b`
must be a variable that is not also `a` (Traps). -/
example {C : Type} (r Q : C → C → Prop) (a b : C) (h : Relation.TransGen r a b)
    (hs : ∀ x y, r x y → Q x y) (ht : ∀ x y z, Q x y → r y z → Q x z) : Q a b := by
  induction h
  · exact hs _ _ ‹_›
  · exact ht _ _ _ ‹_› ‹_›

/-! ### R2. `induction h with | single hab => … | tail _ hbc ih => …` · the same two goals, named
After `with`, each line names one constructor's premises in order. `single` has one (the step),
`tail` has three (the shorter chain, the last step, and the induction hypothesis `ih`). `_` skips a
premise. Each line's tactics must close that goal. -/
example {C : Type} (r Q : C → C → Prop) (a b : C) (h : Relation.TransGen r a b)
    (hs : ∀ x y, r x y → Q x y) (ht : ∀ x y z, Q x y → r y z → Q x z) : Q a b := by
  induction h with
  | single hab => exact hs _ _ hab
  | tail _ hbc ih => exact ht _ _ _ ih hbc

/-! ### R3. `lt_trans` · `a < b → b < c → a < c` · closes the goal `a < c` from two strict steps -/
example (f : ℕ → ℕ) (x y z : ℕ) (hxy : f x < f y) (hyz : f y < f z) : f x < f z := by
  exact lt_trans hxy hyz

/-! ### R4. `omega` · closes a goal of linear arithmetic over ℕ/ℤ, using the hypotheses
A term it cannot read, such as `f c`, is an unknown number. Two different terms are two unrelated
unknowns, even when another hypothesis says their arguments are equal (Traps). -/
example (f : ℕ → ℕ) (c : ℕ) (h : f c < f c) : False := by
  omega

/-! ## Unpacking a configuration and choosing an extreme element -/

/-! ### R5. `rintro ⟨h1, h2⟩` · goal `¬ D` with `D` defined as `A ∧ B` → context gains `h1 h2`
`¬ D` is `D → False`; `rintro` assumes `D`, looks through the definition, and splits the `∧`. -/
def Both (A B : Prop) : Prop := A ∧ B

example (A B : Prop) (h : A → B → False) : ¬ Both A B := by
  rintro ⟨h1, h2⟩
  exact h h1 h2

/-! ### R6. `Finset.exists_max_image` · a nonempty finite set has an element where `f` is largest
`Finset.exists_max_image s f hs : ∃ x ∈ s, ∀ x' ∈ s, f x' ≤ f x`, for `hs : s.Nonempty` and any
`f` into a linear order such as `ℕ`. `obtain` names the element, its membership and its maximality. -/
example {β : Type} (s : Finset β) (f : β → ℕ) (hs : s.Nonempty) (G : Prop)
    (h : ∀ x ∈ s, (∀ x' ∈ s, f x' ≤ f x) → G) : G := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s f hs
  exact h x hx hmax

/-! ### R7. `obtain ⟨y, hy, hxy⟩ := h x hx` · use `h : ∀ x ∈ s, ∃ y ∈ s, R x y` at one `x`
`h x hx` is `∃ y ∈ s, R x y`, and `obtain` names the witness, its membership and its property. -/
example {β : Type} (s : Finset β) (R : β → β → Prop) (x : β) (hx : x ∈ s)
    (h : ∀ x ∈ s, ∃ y ∈ s, R x y) (G : Prop) (hG : ∀ y ∈ s, R x y → G) : G := by
  obtain ⟨y, hy, hxy⟩ := h x hx
  exact hG y hy hxy

/-! ### R8. `have h1 := hr _ _ (hd x)` · context gains a ∀-hypothesis applied to arguments
With no type written, `h1` gets the type of the right side. Each `_` is filled by Lean from the
next argument: here `hd x : r (g x) (k x)` fixes both `_`. -/
example {β : Type} (r : β → β → Prop) (g k : β → β) (f : β → ℕ) (x : β)
    (hd : ∀ y, r (g y) (k y)) (hr : ∀ a b, r a b → f a < f b) : f (g x) < f (k x) := by
  have h1 := hr _ _ (hd x)
  exact h1

/-! ### R9. `rw [he] at h` · a hypothesis (not the goal) is rewritten with `he : a = b` -/
example {β : Type} (f : β → ℕ) (a b : β) (n : ℕ) (he : a = b) (h : f a ≤ n) : f b ≤ n := by
  rw [he] at h
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A chain of "+2" hops keeps the parity: induction on the chain (R2), `rw … at` (R9), R4
`skip2 a b` says a step goes from `a` to `b = a + 2`. `omega` cannot see inside `skip2`, so each
step is unfolded first with `rw [skip2] at …`. -/
def skip2 (a b : ℕ) : Prop := b = a + 2

example (a b : ℕ) (h : Relation.TransGen skip2 a b) : a % 2 = b % 2 := by
  induction h with
  | single hab => rw [skip2] at hab; omega
  | tail _ hbc ih => rw [skip2] at hbc; omega

/-! ### W2. No nonempty finite set of naturals is closed under `+ 1`: take its largest element
R6 picks the largest element `m`, R8 applies its maximality at `m + 1` (which is in `s` because `s`
is closed), and R4 sees `m + 1 ≤ m`. With an infinite set (all of ℕ) the statement is false:
finiteness is what gives a largest element. -/
example (s : Finset ℕ) (hne : s.Nonempty) (hup : ∀ n ∈ s, n + 1 ∈ s) : False := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s (fun n => n) hne
  have h := hmax _ (hup m hm)
  omega

end M330Guide
