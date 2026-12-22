/- Guide for M246 (Armstrong's axioms: soundness and derived rules).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal". A hypothesis `k` (or `k₁`, `k₂`, `k₃`) in an entry is only there
to finish the example; it shows what the step produced.
Part W: worked combinations on objects that are NOT the exercise's (`Reach`, routes between numbers;
`Below`, an upper bound for a function on a finite set).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace M246Guide

/-- Toy "derivation" relation. `E` lists the direct roads between places (numbers), and `Reach E a b`
says that there is a route from `a` to `b`. -/
inductive Reach (E : List (ℕ × ℕ)) : ℕ → ℕ → Prop
  /-- a road listed in `E` -/
  | edge {a b : ℕ} (h : (a, b) ∈ E) : Reach E a b
  /-- the map repeats: move both ends by `c` -/
  | shift {a b : ℕ} (c : ℕ) (h : Reach E a b) : Reach E (a + c) (b + c)
  /-- one route after another -/
  | join {a b c : ℕ} (h₁ : Reach E a b) (h₂ : Reach E b c) : Reach E a c

/-- Every road in `E` goes up (or stays level). -/
def AllUp (E : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ E, e.1 ≤ e.2

/-- `c` is an upper bound for `f` on the finite set `S`. -/
def Below {α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ) : Prop :=
  ∀ x ∈ S, f x ≤ c

/-! # Part R · Reference entries -/

/-! ## Induction on a derivation -/

/-! ### R1. `intro x hx` on a defined predicate · context gains `x`, `hx`; goal: the `∀` is used up
`Below S f c` does not start with `∀`, but its body does, and `intro` looks through the name. -/
example {α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ) (k : ∀ x, x ∈ S → f x ≤ c) :
    Below S f c := by
  intro x hx
  exact k x hx

/-! ### R2. `induction h with` on a derivation · goal → one goal per rule
`h` is not a number or a list but a proof of `Reach E a b`. Each case has the premises of its rule, and
an induction hypothesis for each premise that is itself a `Reach`. Normally you write each proof right
after its `=>`; `?_` postpones it, so that the infoview shows the three goals together. -/
example (E : List (ℕ × ℕ)) (a b : ℕ) (P : ℕ → ℕ → Prop) (h : Reach E a b)
    (k₁ : ∀ a b, (a, b) ∈ E → P a b) (k₂ : ∀ a b c, P a b → P (a + c) (b + c))
    (k₃ : ∀ a b c, P a b → P b c → P a c) : P a b := by
  induction h with
    | edge h => ?_
    | shift c h ih => ?_
    | join h₁ h₂ ih₁ ih₂ => ?_
  exact k₁ _ _ h
  exact k₂ _ _ c ih
  exact k₃ _ _ _ ih₁ ih₂

/-! ### R3. A hypothesis about an endpoint goes along · context: `hs` in each case, `ih` is an implication
`hs : P a` mentions `a`, which changes from case to case. `induction` restates `hs` for each case and
makes it a premise of each `ih`. -/
example (E : List (ℕ × ℕ)) (a b : ℕ) (P : ℕ → Prop) (hs : P a) (h : Reach E a b)
    (k₁ : ∀ a b, (a, b) ∈ E → P a → P b)
    (k₂ : ∀ a b c, (P a → P b) → P (a + c) → P (b + c)) : P b := by
  induction h with
    | edge h => ?_
    | shift c h ih => ?_
    | join h₁ h₂ ih₁ ih₂ => ?_
  exact k₁ _ _ h hs
  exact k₂ _ _ c ih hs
  have hm := ih₁ hs
  exact ih₂ hm

/-! ## Using facts of the form `∀ x ∈ S, …` -/

/-! ### R4. `have e := hE _ h` on a list of pairs · context gains the fact about the pair `(a, b)`
Lean fills `_` with `(a, b)`, read off `h`. `(a, b).1` computes to `a`, so `exact e` proves `a ≤ b`. -/
example (E : List (ℕ × ℕ)) (a b : ℕ) (hE : AllUp E) (h : (a, b) ∈ E) : a ≤ b := by
  have e := hE _ h
  exact e

/-! ### R5. `have e := h x hx` · context gains `e : f x ≤ c`: a defined `∀` applied to an element -/
example {α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ) (x : α) (G : Prop) (k : f x ≤ c → G)
    (h : Below S f c) (hx : x ∈ S) : G := by
  have e := h x hx
  exact k e

/-! Two bounded `∀`s and then a premise: the arguments follow the order of the statement. -/
example {α : Type} (S : Finset α) (f g : α → ℤ) (x y : α) (G : Prop) (k : g x ≤ g y → G)
    (h : ∀ x ∈ S, ∀ y ∈ S, f x ≤ f y → g x ≤ g y) (hx : x ∈ S) (hy : y ∈ S) (hxy : f x ≤ f y) :
    G := by
  have e := h x hx y hy hxy
  exact k e

/-! ### R6. `have hT := hST hx` · context gains `hT : x ∈ T`
`hST : S ⊆ T` is used as a function. The element `x` is implicit, so it is not written. -/
example {α : Type} (S T : Finset α) (x : α) (G : Prop) (k : x ∈ T → G) (hST : S ⊆ T) (hx : x ∈ S) :
    G := by
  have hT := hST hx
  exact k hT

/-! ### R7. `rcases Finset.mem_union.mp hx with h | h` · one goal → two; context: `x ∈ S`, then `x ∈ T`
`Finset.mem_union : x ∈ S ∪ T ↔ x ∈ S ∨ x ∈ T`, and `.mp` uses it left to right. -/
example {α : Type} [DecidableEq α] (S T : Finset α) (x : α) (G : Prop) (k₁ : x ∈ S → G)
    (k₂ : x ∈ T → G) (hx : x ∈ S ∪ T) : G := by
  rcases Finset.mem_union.mp hx with hS | hT
  · exact k₁ hS
  · exact k₂ hT

/-! ### R8. `Finset.mem_union_left`, `Finset.mem_union_right` · goal: `x ∈ S ∪ T` → `x` in one part
The explicit argument is the OTHER set, the one `x` need not be in. -/
example {α : Type} [DecidableEq α] (S T : Finset α) (x : α) (hx : x ∈ S) : x ∈ S ∪ T := by
  refine Finset.mem_union_left T ?_
  exact hx

example {α : Type} [DecidableEq α] (S T : Finset α) (x : α) (hx : x ∈ T) : x ∈ S ∪ T := by
  refine Finset.mem_union_right S ?_
  exact hx

/-! ### R9. `refine ih ?_ x hx` · goal → the premise of `ih`
`ih` ends in `Below T f d`, a `∀` behind a name, so it takes `x` and `hx` after its premise. -/
example {α : Type} (S T : Finset α) (f : α → ℤ) (c d : ℤ) (x : α) (hx : x ∈ T)
    (ih : Below S f c → Below T f d) (k : Below S f c) : f x ≤ d := by
  refine ih ?_ x hx
  exact k

/-! ## Building derivations -/

/-! ### R10. `refine h₁.join ?_` · goal: `Reach E a c` → the second half, `Reach E b c`
`h₁.join h₂` is short for `Reach.join h₁ h₂`: a rule is a function from derivations to a derivation. With
both halves at hand, write `exact h₁.join h₂`. -/
example (E : List (ℕ × ℕ)) (a b c : ℕ) (h₁ : Reach E a b) (h₂ : Reach E b c) : Reach E a c := by
  refine h₁.join ?_
  exact h₂

/-! ### R11. `apply Reach.edge` · goal: the conclusion of a rule → its premise -/
example (E : List (ℕ × ℕ)) (a b : ℕ) (k : (a, b) ∈ E) : Reach E a b := by
  apply Reach.edge
  exact k

/-! ### R12. `Finset.subset_union_left`, `Finset.subset_union_right` · close `S ⊆ S ∪ T`, `T ⊆ S ∪ T` -/
example {α : Type} [DecidableEq α] (S T : Finset α) : S ⊆ S ∪ T := by
  exact Finset.subset_union_left

example {α : Type} [DecidableEq α] (S T : Finset α) : T ⊆ S ∪ T := by
  exact Finset.subset_union_right

/-! ### R13. `have e := h.shift c` · context gains a new derivation; goal unchanged
`h` fills the first explicit argument whose type is a `Reach`, so `h.shift c` is `Reach.shift c h`. -/
example (E : List (ℕ × ℕ)) (a b c : ℕ) (G : Prop) (h : Reach E a b)
    (k : Reach E (a + c) (b + c) → G) : G := by
  have e := h.shift c
  exact k e

/-! ### R14. `rw [Finset.union_self] at h` · context: `S ∪ S` → `S` inside `h` -/
example {α : Type} [DecidableEq α] (S : Finset α) (P : Finset α → Prop) (G : Prop) (k : P S → G)
    (h : P (S ∪ S)) : G := by
  rw [Finset.union_self] at h
  exact k h

/-! ### R15. `rw [Finset.union_comm S T] at h` · context: `S ∪ T` → `T ∪ S` inside `h`
The arguments `S T` say which union to swap. -/
example {α : Type} [DecidableEq α] (S T : Finset α) (P : Finset α → Prop) (G : Prop)
    (k : P (T ∪ S) → G) (h : P (S ∪ T)) : G := by
  rw [Finset.union_comm S T] at h
  exact k h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. If every road goes up, every route goes up: R2, with R4 for the listed roads -/
example (E : List (ℕ × ℕ)) (a b : ℕ) (hE : AllUp E) (h : Reach E a b) : a ≤ b := by
  induction h with
    | edge h => ?_
    | shift c h ih => ?_
    | join h₁ h₂ ih₁ ih₂ => ?_
  have e := hE _ h
  exact e
  omega
  omega

/-! ### W2. The order of a union does not matter for a bound: R1, R7, then R8 and R5 in each half -/
example {α : Type} [DecidableEq α] (S T : Finset α) (f : α → ℤ) (c : ℤ) (h : Below (S ∪ T) f c) :
    Below (T ∪ S) f c := by
  intro x hx
  rcases Finset.mem_union.mp hx with hT | hS
  · exact h x (Finset.mem_union_right S hT)
  · exact h x (Finset.mem_union_left T hS)

/-! ### W3. A new rule for routes, built from the old ones: R10, R13, then a repair with `rw … at`
The rule gives `c + d` where the goal has `d + c`. -/
example (E : List (ℕ × ℕ)) (a b c d : ℕ) (h₁ : Reach E a b) (h₂ : Reach E b c) :
    Reach E (a + d) (d + c) := by
  have h := (h₁.join h₂).shift d
  rw [Nat.add_comm c d] at h
  exact h

end M246Guide
