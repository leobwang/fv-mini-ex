/- Guide for E146 (Trivial functional dependencies hold).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` is a predicate on elements. A hypothesis `k` in an entry is only there to finish the example; it
shows what the step produced.
Part W: a worked combination on an object that is NOT the exercise's (`Below`, an upper bound for a
function on a finite set).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E146Guide

/-! # Part R · Reference entries -/

/-! ## Opening the goal -/

/-! ### R1. `intro x hx` on `∀ x ∈ S, P x` · context gains `x` and `hx : x ∈ S`; goal → `P x`
`∀ x ∈ S, P x` is short for `∀ x, x ∈ S → P x`, so it takes two names: the element, then its
membership proof. -/
example {α : Type} (S : Finset α) (P : α → Prop) (k : ∀ x, x ∈ S → P x) : ∀ x ∈ S, P x := by
  intro x hx
  exact k x hx

/-- `c` is an upper bound for `f` on the finite set `S`. -/
def Below {α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ) : Prop :=
  ∀ x ∈ S, f x ≤ c

/-! ### R2. `intro x hx` on a defined predicate · goal: the name is unfolded to reach its `∀`
`Below S f c` does not start with `∀`, but its body does, and `intro` looks through the name. -/
example {α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ) (k : ∀ x, x ∈ S → f x ≤ c) :
    Below S f c := by
  intro x hx
  exact k x hx

/-! ## Using the hypotheses -/

/-! ### R3. `have hT := hST hx` · context gains `hT : x ∈ T`
`hST : S ⊆ T` is used as a function: give it a proof of `x ∈ S`, get a proof of `x ∈ T`. The element
`x` is implicit, so it is not written. -/
example {α : Type} (S T : Finset α) (x : α) (G : Prop) (k : x ∈ T → G) (hST : S ⊆ T) (hx : x ∈ S) :
    G := by
  have hT := hST hx
  exact k hT

/-! ### R4. `have e := h x hx` · context gains `e : f x ≤ c`: a defined `∀` applied to an element
`h : Below S f c` is also a function, from an element and its membership proof to the fact. Here `x`
is explicit, so it is written. -/
example {α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ) (x : α) (G : Prop) (k : f x ≤ c → G)
    (h : Below S f c) (hx : x ∈ S) : G := by
  have e := h x hx
  exact k e

/-! # Part W · Worked combination (not the exercise's objects) -/

/-! ### W1. A bound on `T` gives any larger bound on a part `S` of `T`: R2, R3, R4 -/
example {α : Type} (S T : Finset α) (f : α → ℤ) (c d : ℤ) (hST : S ⊆ T) (hcd : c ≤ d)
    (h : Below T f c) : Below S f d := by
  intro x hx
  have hT := hST hx
  have e := h x hT
  exact le_trans e hcd

end E146Guide
