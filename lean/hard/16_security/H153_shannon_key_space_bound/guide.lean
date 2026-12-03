/- Guide for H153 (Shannon key space bound).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use their own objects: a family of distributions `g` with `AllSame g`, a round-trip
structure `Codec` with its field `round`, and plain `p : PMF α`, `f : α → β`, `s : Set β`; NOT the
exercise's `Scheme`, `PerfectlySecret` and `correct`.
Part W: worked combinations on those objects.
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace H153Guide

/-! ## Objects used by the entries (not the exercise's) -/

/-- Every index gives the same distribution. -/
def AllSame {ι β : Type} (g : ι → PMF β) : Prop := ∀ i j, g i = g j

/-- A pair of maps where `unwrap` undoes `wrap`. -/
structure Codec (A B : Type) where
  wrap : A → B
  unwrap : B → A
  round : ∀ a, unwrap (wrap a) = a

/-! # Part R · Reference entries -/

/-! ## Supports of distributions -/

/-! ### R1. `rw [← PMF.mem_support_map_iff]` · goal: some possible input `a` of `p` has `f a = b` →
`b` is a possible output of `p.map f`
`PMF.mem_support_map_iff : b ∈ (PMF.map f p).support ↔ ∃ a ∈ p.support, f a = b`, read right to left. -/
example {α β : Type} (p : PMF α) (f : α → β) (b : β) (h : b ∈ (p.map f).support) :
    ∃ a ∈ p.support, f a = b := by
  rw [← PMF.mem_support_map_iff]
  exact h

/-! ### R2. `rw [hg i j]` · goal: `g i` → `g j`, for a hypothesis whose type is a definition
`hg : AllSame g` unfolds when you give it arguments; `hg i j : g i = g j`. -/
example {ι β : Type} (g : ι → PMF β) (hg : AllSame g) (i j : ι) (P : PMF β → Prop)
    (h : P (g j)) : P (g i) := by
  rw [hg i j]
  exact h

/-! ### R3. `rw [PMF.mem_support_map_iff]` · goal: R1 read left to right -/
example {α β : Type} (p : PMF α) (f : α → β) (b : β) (h : ∃ a ∈ p.support, f a = b) :
    b ∈ (p.map f).support := by
  rw [PMF.mem_support_map_iff]
  exact h

/-! ### R4. `exact ⟨a, ha, rfl⟩` · closes `∃ x ∈ s, f x = f a` -/
example {α β : Type} (p : PMF α) (f : α → β) (a : α) (ha : a ∈ p.support) :
    ∃ x ∈ p.support, f x = f a := by
  exact ⟨a, ha, rfl⟩

/-! ## Injectivity -/

/-! ### R5. `intro x y hxy` · goal `Function.Injective f` → context gains `x y`, `hxy : f x = f y` -/
example {α β : Type} (f : α → β) (h : ∀ x y, f x = f y → x = y) : Function.Injective f := by
  intro x y hxy
  exact h x y hxy

/-! ### R6. `rw [← c.round a]` · a structure field that is a proof is a lemma about the structure
`c.round a : c.unwrap (c.wrap a) = a`; right to left it puts a round trip around `a`. -/
example {A B : Type} (c : Codec A B) (a : A) (P : A → Prop) (h : P (c.unwrap (c.wrap a))) :
    P a := by
  rw [← c.round a]
  exact h

/-! ## Empty or not -/

/-! ### R7. `rcases isEmpty_or_nonempty α with hα | ⟨⟨a⟩⟩` · goal list: one goal → two
`isEmpty_or_nonempty α : IsEmpty α ∨ Nonempty α`. The first goal gains `hα : IsEmpty α`; in the
second the pattern `⟨⟨a⟩⟩` opens `Nonempty α` and the context gains an element `a : α`. -/
example {α : Type} (P : Prop) (h₁ : IsEmpty α → P) (h₂ : α → P) : P := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a⟩⟩
  · exact h₁ hα
  · exact h₂ a

/-! ### R8. `inferInstance`, `simp` · an empty type is finite and has `0` elements
With `hα : IsEmpty α` in context, Lean finds `Finite α` as an instance, and `simp` knows
`Nat.card α = 0` (`Nat.card_of_isEmpty`). -/
example {α : Type} (hα : IsEmpty α) (n : ℕ) : Finite α ∧ Nat.card α ≤ n := by
  constructor
  · exact inferInstance
  · simp

/-! ## Getting witnesses -/

/-! ### R9. `obtain ⟨x, hx⟩ := p.support_nonempty` · context gains a possible outcome `x` of `p` -/
example {α : Type} (p : PMF α) (P : Prop) (h : ∀ x ∈ p.support, P) : P := by
  obtain ⟨x, hx⟩ := p.support_nonempty
  exact h x hx

/-! ### R10. `choose f hf hfq using h` · `h : ∀ a, ∃ b ∈ s, Q a b` → a function `f` and its two facts -/
example {α β : Type} (s : Set β) (Q : α → β → Prop) (h : ∀ a, ∃ b ∈ s, Q a b) (P : Prop)
    (k : ∀ f : α → β, (∀ a, f a ∈ s) → (∀ a, Q a (f a)) → P) : P := by
  choose f hf hfq using h
  exact k f hf hfq

/-! ## Elements of a set as a type -/

/-! ### R11. `(⟨f a, hf a⟩ : s)` and `simp only [Subtype.mk.injEq] at hxy` · context: equal pairs →
equal first parts
An element of the set `s` used as a type is a pair of a value and its membership proof. Write the
type `: s`: `⟨…⟩` alone does not know what to build. -/
example {α β : Type} (s : Set β) (f : α → β) (hf : ∀ a, f a ∈ s) (x y : α)
    (hxy : (fun a => (⟨f a, hf a⟩ : s)) x = (fun a => (⟨f a, hf a⟩ : s)) y) : f x = f y := by
  simp only [Subtype.mk.injEq] at hxy
  exact hxy

/-! ## Counting -/

/-! ### R12. `Nat.card_le_card_of_injective e he` · an injective map compares the counts
`Nat.card_le_card_of_injective (e : α → γ) : Function.Injective e → Nat.card α ≤ Nat.card γ`,
with `[Finite γ]`. -/
example {α γ : Type} [Finite γ] (e : α → γ) (he : Function.Injective e) :
    Nat.card α ≤ Nat.card γ := by
  exact Nat.card_le_card_of_injective e he

/-! ### R13. `Finite.of_injective e he` · an injective map into a finite type: the source is finite
`Finite.of_injective (e : α → γ) : Function.Injective e → Finite α`, with `[Finite γ]`. -/
example {α γ : Type} [Finite γ] (e : α → γ) (he : Function.Injective e) : Finite α := by
  exact Finite.of_injective e he

/-! ### R14. `rw [← Nat.card_eq_fintype_card]` · goal: `Fintype.card α` → `Nat.card α`
One `rw` rewrites the first type it meets; write it once per type. -/
example {α β : Type} [Fintype α] [Fintype β] (h : Nat.card α ≤ Nat.card β) :
    Fintype.card α ≤ Fintype.card β := by
  rw [← Nat.card_eq_fintype_card]
  rw [← Nat.card_eq_fintype_card]
  exact h

/-! ### R15. `apply le_trans h` · goal `a ≤ c` → `b ≤ c`, given `h : a ≤ b` -/
example (a b c : ℕ) (h : a ≤ b) (h' : b ≤ c) : a ≤ c := by
  apply le_trans h
  exact h'

/-! ### R16. `Finite.card_subtype_le` · a set has at most as many elements as its type
`Finite.card_subtype_le (q : β → Prop) : Nat.card {x // q x} ≤ Nat.card β` (`[Finite β]`);
`↑s` is `{x // x ∈ s}`, so `_` lets Lean find `q`. -/
example {β : Type} [Finite β] (s : Set β) : Nat.card s ≤ Nat.card β := by
  exact Finite.card_subtype_le _

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A possible input gives a possible output: R3, R4 -/
example {α β : Type} (p : PMF α) (f : α → β) (a : α) (ha : a ∈ p.support) :
    f a ∈ (p.map f).support := by
  rw [PMF.mem_support_map_iff]
  exact ⟨a, ha, rfl⟩

/-! ### W2. An injective map whose values lie in `s` stays injective as a map into `s`: R5, R11 -/
example {α β : Type} (s : Set β) (f : α → β) (hf : ∀ a, f a ∈ s) (hinj : Function.Injective f) :
    Function.Injective (fun a => (⟨f a, hf a⟩ : s)) := by
  intro x y hxy
  simp only [Subtype.mk.injEq] at hxy
  exact hinj hxy

end H153Guide
