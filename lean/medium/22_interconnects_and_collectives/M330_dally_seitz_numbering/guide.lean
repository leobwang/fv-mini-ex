/- Guide for M330 (Dally–Seitz with a channel numbering: no circular wait).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: a worked combination on objects that are NOT the exercise's (a finite set of naturals).
Assumed: Lean basics (easy tier E001–E033).
-/
import Mathlib

namespace M330Guide

/-! # Part R · Reference entries -/

/-! ## Unpacking a configuration and choosing an extreme element -/

/-! ### R1. `rintro ⟨h1, h2⟩` · goal `¬ D` with `D` defined as `A ∧ B` → context gains `h1 h2`
`¬ D` is `D → False`; `rintro` assumes `D`, looks through the definition, and splits the `∧`. -/
def Both (A B : Prop) : Prop := A ∧ B

example (A B : Prop) (h : A → B → False) : ¬ Both A B := by
  rintro ⟨h1, h2⟩
  exact h h1 h2

/-! ### R2. `Finset.exists_max_image` · a nonempty finite set has an element where `f` is largest
`Finset.exists_max_image s f hs : ∃ x ∈ s, ∀ x' ∈ s, f x' ≤ f x`, for `hs : s.Nonempty` and any
`f` into a linear order such as `ℕ`. `obtain` names the element, its membership and its maximality. -/
example {β : Type} (s : Finset β) (f : β → ℕ) (hs : s.Nonempty) (G : Prop)
    (h : ∀ x ∈ s, (∀ x' ∈ s, f x' ≤ f x) → G) : G := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s f hs
  exact h x hx hmax

/-! ### R3. `obtain ⟨y, hy, hxy⟩ := h x hx` · use `h : ∀ x ∈ s, ∃ y ∈ s, R x y` at one `x`
`h x hx` is `∃ y ∈ s, R x y`, and `obtain` names the witness, its membership and its property. -/
example {β : Type} (s : Finset β) (R : β → β → Prop) (x : β) (hx : x ∈ s)
    (h : ∀ x ∈ s, ∃ y ∈ s, R x y) (G : Prop) (hG : ∀ y ∈ s, R x y → G) : G := by
  obtain ⟨y, hy, hxy⟩ := h x hx
  exact hG y hy hxy

/-! ## Comparing ranks -/

/-! ### R4. `have h1 := hr _ _ (hd x)` · context gains a ∀-hypothesis applied to arguments
With no type written, `h1` gets the type of the right side. Each `_` is filled by Lean from the
next argument: here `hd x : r (g x) (k x)` fixes both `_`. -/
example {β : Type} (r : β → β → Prop) (g k : β → β) (f : β → ℕ) (x : β)
    (hd : ∀ y, r (g y) (k y)) (hr : ∀ a b, r a b → f a < f b) : f (g x) < f (k x) := by
  have h1 := hr _ _ (hd x)
  exact h1

/-! ### R5. `rw [he] at h` · a hypothesis (not the goal) is rewritten with `he : a = b` -/
example {β : Type} (f : β → ℕ) (a b : β) (n : ℕ) (he : a = b) (h : f a ≤ n) : f b ≤ n := by
  rw [he] at h
  exact h

/-! ### R6. `omega` · closes a goal of linear arithmetic over ℕ/ℤ, using the hypotheses
A term it cannot read, such as `f c`, is an unknown number. Two different terms are two unrelated
unknowns, even when another hypothesis says their arguments are equal (Traps). -/
example (f : ℕ → ℕ) (c : ℕ) (h : f c < f c) : False := by
  omega

/-! # Part W · Worked combination (not the exercise's objects) -/

/-! ### W1. No nonempty finite set of naturals is closed under `+ 1`: take its largest element
R2 picks the largest element `m`, R4 applies its maximality at `m + 1` (which is in `s` because `s`
is closed), and R6 sees `m + 1 ≤ m`. With an infinite set (all of ℕ) the statement is false:
finiteness is what gives a largest element. -/
example (s : Finset ℕ) (hne : s.Nonempty) (hup : ∀ n ∈ s, n + 1 ∈ s) : False := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s (fun n => n) hne
  have h := hmax _ (hup m hm)
  omega

end M330Guide
