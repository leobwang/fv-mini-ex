/- Guide for M247 (Heath's theorem: lossless two-way decomposition).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`G` is any goal and `P` any property. A hypothesis `k` in an entry is only there to finish the example;
it shows what the step produced.
Part W: worked combinations on objects that are NOT the exercise's (upper bounds, a set of integers
with its gaps filled).
Assumed: Lean basics.
-/
import Mathlib

namespace M247Guide

/-- `c` is an upper bound for `f` on the finite set `S`. -/
def Below {α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ) : Prop :=
  ∀ x ∈ S, f x ≤ c

/-- `S` with its gaps filled: the integers `n` that lie between two members of `S`. -/
def fill (S : Set ℤ) : Set ℤ :=
  {n | (∃ a ∈ S, a ≤ n) ∧ (∃ b ∈ S, n ≤ b)}

/-! # Part R · Reference entries -/

/-! ## Showing that a set lies inside another -/

/-! ### R1. `intro x hx` on `S ⊆ T` · context gains `x`, `hx`; goal → `x ∈ T` -/
example {α : Type} (S T : Set α) (k : ∀ x, x ∈ S → x ∈ T) : S ⊆ T := by
  intro x hx
  exact k x hx

/-! ### R2. `refine ⟨⟨a, ?_, ?_⟩, b, ?_, ?_⟩` · goal: a set-builder membership → one goal per `?_`
`n ∈ fill S` is, by definition, `(∃ a ∈ S, a ≤ n) ∧ (∃ b ∈ S, n ≤ b)`, and `refine` looks through the name.
You choose the witnesses `a` and `b`. A part you can already prove may be written in place of its `?_`. -/
example (S : Set ℤ) (n a b : ℤ) (ha : a ∈ S) (h₁ : a ≤ n) (hb : b ∈ S) (h₂ : n ≤ b) :
    n ∈ fill S := by
  refine ⟨⟨a, ?_, ?_⟩, b, ?_, ?_⟩
  exacts [ha, h₁, hb, h₂]

/-! ### R3. `intro x hx` on a defined predicate · context gains `x`, `hx`; goal: the body, at `x` -/
example {α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ) (k : ∀ x, x ∈ S → f x ≤ c) :
    Below S f c := by
  intro x hx
  exact k x hx

/-! ## Equality of sets -/

/-! ### R4. `ext x` (lemma `Set.ext`) · goal: `S = T` → an "iff" about one element `x` -/
example {α : Type} (S T : Set α) (k : ∀ x, x ∈ S ↔ x ∈ T) : S = T := by
  ext x
  exact k x

/-! ### R5. `constructor` on `↔` · goal → two goals, one per direction -/
example (A B : Prop) (k₁ : A → B) (k₂ : B → A) : A ↔ B := by
  constructor
  exacts [k₁, k₂]

/-! ### R6. `rintro ⟨⟨a, ha, h₁⟩, b, hb, h₂⟩` · context gains the parts of a set-builder membership
Like `refine` in R2, `rintro` looks through the name `fill`. Each `∃ a ∈ S, …` takes three names: the
witness, its membership, the property. -/
example (S : Set ℤ) (n : ℤ) (G : Prop) (k : ∀ a ∈ S, a ≤ n → ∀ b ∈ S, n ≤ b → G) :
    n ∈ fill S → G := by
  rintro ⟨⟨a, ha, h₁⟩, b, hb, h₂⟩
  exact k a ha h₁ b hb h₂

/-! ## Using bounded `∀` statements -/

/-! ### R7. `have hx' := Finset.mem_inter.mp hx` · context: `x ∈ S ∩ T` → `x ∈ S ∧ x ∈ T` -/
example {α : Type} [DecidableEq α] (S T : Finset α) (x : α) (G : Prop) (k : x ∈ S ∧ x ∈ T → G)
    (hx : x ∈ S ∩ T) : G := by
  have hx' := Finset.mem_inter.mp hx
  exact k hx'

/-! ### R8. `have e := h x hx` · context gains the fact that `h` states for `x` -/
example {α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ) (x : α) (G : Prop) (k : f x ≤ c → G)
    (h : Below S f c) (hx : x ∈ S) : G := by
  have e := h x hx
  exact k e

/-! ### R9. `have e := e₁.symm.trans e₂` · context gains `b = c`, from `a = b` and `a = c`
`e₁.symm : b = a` turns an equation around; `.trans` glues two equations at their common value. -/
example {β : Type} (a b c : β) (G : Prop) (k : b = c → G) (e₁ : a = b) (e₂ : a = c) : G := by
  have e := e₁.symm.trans e₂
  exact k e

/-! ## Equality of functions, one argument at a time -/

/-! ### R10. `funext x` · goal: `f = g` → `f x = g x` -/
example {α β : Type} (f g : α → β) (k : ∀ x, f x = g x) : f = g := by
  funext x
  exact k x

/-! ### R11. `rw [h]`, then `Finset.mem_univ` · goal: membership in a union that covers the type
`Finset.univ` is the finite set of all elements of a finite type. -/
example {α : Type} [DecidableEq α] [Fintype α] (S T : Finset α) (h : S ∪ T = Finset.univ) (x : α) :
    x ∈ S ∪ T := by
  rw [h]
  exact Finset.mem_univ x

/-! ### R12. `rcases Finset.mem_union.mp hx with hx | hx` · goal → two goals, one per set -/
example {α : Type} [DecidableEq α] (S T : Finset α) (x : α) (G : Prop) (k₁ : x ∈ S → G)
    (k₂ : x ∈ T → G) (hx : x ∈ S ∪ T) : G := by
  rcases Finset.mem_union.mp hx with hx | hx
  exacts [k₁ hx, k₂ hx]

/-! ## Using an inclusion -/

/-! ### R13. `have e := h hx` for `h : S ⊆ T` · context: `x ∈ S` → `x ∈ T`
`h` takes only the membership proof; Lean reads the element `x` off it. -/
example {α : Type} (S T : Set α) (x : α) (G : Prop) (k : x ∈ T → G) (h : S ⊆ T) (hx : x ∈ S) :
    G := by
  have e := h hx
  exact k e

/-! ## Refuting a general claim with one example -/

/-! ### R14. `intro h` on `¬ A` · context gains `h : A`; goal → `False` -/
example (A : Prop) (k : A → False) : ¬ A := by
  intro h
  exact k h

/-! ### R15. `have h1 := h s` · context gains the instance of `h : ∀ S, P S` at an `s` you choose -/
example (P : Set ℤ → Prop) (G : Prop) (k : P {0, 5} → G) (h : ∀ S, P S) : G := by
  have h1 := h {0, 5}
  exact k h1

/-! ### R16. `simp` and `simp [D]` · closes a goal about literals
Membership in a literal set needs no name. A predicate `D` of yours must be named, or `simp` does not
look inside it. `![3, 4, 9]` is the function on `Fin 3` with `0 ↦ 3`, `1 ↦ 4`, `2 ↦ 9`. -/
example : ![3, 4] ∈ ({![7, 7], ![3, 4]} : Set (Fin 2 → ℤ)) := by
  simp

example : Below {0, 1} ![3, 4, 9] 5 := by
  simp [Below]

/-! ### R17. `simp at h` · closes the goal when `h` is a false statement about literals -/
example (G : Prop) (h : ![3, 5] ∈ ({![7, 7], ![3, 4]} : Set (Fin 2 → ℤ))) : G := by
  simp at h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. More members, fewer gaps: `fill` keeps `⊆`. R1 and R6 in one `rintro`, then R2
with two parts filled in, then R13 -/
example (S T : Set ℤ) (hST : S ⊆ T) : fill S ⊆ fill T := by
  rintro n ⟨⟨a, ha, h₁⟩, b, hb, h₂⟩
  refine ⟨⟨a, ?_, h₁⟩, b, ?_, h₂⟩
  · exact hST ha
  · exact hST hb

/-! ### W2. Two bounds on two sets that cover the type give a bound everywhere: R11, R12, R8 -/
example {α : Type} [DecidableEq α] [Fintype α] (S T : Finset α) (f : α → ℤ) (c d : ℤ)
    (hST : S ∪ T = Finset.univ) (hS : Below S f c) (hT : Below T f d) (x : α) : f x ≤ max c d := by
  have hx : x ∈ S ∪ T := by rw [hST]; exact Finset.mem_univ x
  rcases Finset.mem_union.mp hx with hx | hx
  · exact le_max_of_le_left (hS x hx)
  · exact le_max_of_le_right (hT x hx)

/-! ### W3. Shifting a set by one does not always give the set back: R14, R15, R16, R17
`(fun x => x + 1) '' S` is the set of all `x + 1` with `x ∈ S`. -/
example : ¬ ∀ S : Set ℤ, (fun x => x + 1) '' S = S := by
  intro h
  have h1 := h {0}
  have h2 : (1 : ℤ) ∈ (fun x => x + 1) '' {0} := by simp
  rw [h1] at h2
  simp at h2

end M247Guide
