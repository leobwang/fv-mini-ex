/- Guide for M245 (Conjunctive-query containment via homomorphisms (Chandra–Merlin)).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis such as `k` or `g` in an entry is only there to finish the example; it shows what the goal
became.
The entries use three toy definitions (`Hits`, `Inside`, `Swaps`), NOT the exercise's queries; every
tactic behaves the same on both.
Part W: worked combinations on the toys and on plain sets.
Assumed: Lean basics.
-/
import Mathlib

namespace M245Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- The values that `f` takes on `S`: a set-builder set with `∃` and `∧` inside, behind a name. -/
def Hits {α β : Type} (f : α → β) (S : Set α) : Set β :=
  {y | ∃ x, x ∈ S ∧ y = f x}

/-- `F` and `G` turn a set into a set, over any type. `Inside F G`: `F` always gives the smaller set.
A `∀` over all types, and a `⊆`, behind a name. -/
def Inside (F G : (α : Type) → Set α → Set α) : Prop :=
  ∀ (α : Type) (S : Set α), F α S ⊆ G α S

/-- `f` swaps the numbers `0, …, n - 1` in pairs and leaves none in place. -/
def Swaps {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∀ i, f i ≠ i ∧ f (f i) = i

/-- Lean can compute whether `Swaps f` holds: there are finitely many `i` to try. -/
instance decSwaps {n : ℕ} (f : Fin n → Fin n) : Decidable (Swaps f) := by
  unfold Swaps; infer_instance

/-! # Part R · Reference entries -/

/-! ## Statements with a `∀` or an `↔` -/

/-! ### R1. `constructor` · goal `A ↔ B` → two goals `A → B` and `B → A`; goal `A ∧ B` → `A` and `B` -/
example (A B : Prop) (k₁ : A → B) (k₂ : B → A) : A ↔ B := by
  constructor
  exact k₁
  exact k₂

/-! ### R2. `intro α S x hx` · goal: a `∀`, then a `⊆`, become variables and hypotheses
`intro` sees through the name `Inside`, and `F α S ⊆ G α S` is `∀ x, x ∈ F α S → x ∈ G α S`.
`∀ y ∈ l, p y` is `∀ y, y ∈ l → p y`, so it needs two names as well. -/
example (F G : (α : Type) → Set α → Set α)
    (k : ∀ (α : Type) (S : Set α) (x : α), x ∈ F α S → x ∈ G α S) : Inside F G := by
  intro α S x hx
  exact k α S x hx

example {α : Type} (l : List α) (p : α → Prop) (k : ∀ (y : α), y ∈ l → p y) : ∀ y ∈ l, p y := by
  intro y hy
  exact k y hy

/-! ### R3. `have h2 := h T A hx` · context: use a `∀` over all types at ONE type and ONE set
Give the type first, then the set, then the member: `h ℕ {n | n < 3} : F ℕ … ⊆ G ℕ …`, and a proof of
`S ⊆ T` applied to a proof of `x ∈ S` gives `x ∈ T`. Write `_` for what Lean can read off `hx`. -/
example (F G : (α : Type) → Set α → Set α) (h : Inside F G) (hx : 1 ∈ F ℕ {n | n < 3}) (Q : Prop)
    (k : 1 ∈ G ℕ {n | n < 3} → Q) : Q := by
  have h2 := h ℕ _ hx
  exact k h2

/-! ## Members of a set `{y | ∃ x, … ∧ …}` -/

/-! ### R4. `refine ⟨x, ?_, ?_⟩` · goal `y ∈ {y | ∃ x, A ∧ B}` → one goal per `?_`
The first slot is the witness. The brackets see through the name `Hits` and through `∈`. -/
example {α β : Type} (f : α → β) (S : Set α) (x : α) (y : β) (k₁ : x ∈ S) (k₂ : y = f x) :
    y ∈ Hits f S := by
  refine ⟨x, ?_, ?_⟩
  exact k₁
  exact k₂

/-! ### R5. `obtain ⟨x, hx, hy⟩ := h` · context: the same brackets open a hypothesis
The pattern `rfl` in place of `hy : y = f x` replaces `y` by `f x` everywhere. `rintro` is `intro` with
these patterns. -/
example {α β : Type} (f : α → β) (S : Set α) (y : β) (P : β → Prop) (h : y ∈ Hits f S)
    (k : ∀ x ∈ S, P (f x)) : P y := by
  obtain ⟨x, hx, hy⟩ := h
  rw [hy]
  exact k x hx

example {α β : Type} (f : α → β) (S : Set α) (P : β → Prop) (k : ∀ x ∈ S, P (f x)) :
    ∀ y ∈ Hits f S, P y := by
  rintro y ⟨x, hx, rfl⟩
  exact k x hx

/-! ### R6. `show G'` · goal: replace it by one that is equal by computing
`a ∈ {x | p x}` is `p a`, `(g ∘ f) x` is `g (f x)` and `id x` is `x`. `exact` compares in the same way, so
the `show` line can be left out when you give the proof directly. -/
example {α : Type} (p : α → Prop) (a : α) (k : p a) : a ∈ {x | p x} := by
  show p a
  exact k

example {α β γ : Type} (f : α → β) (g : β → γ) (S : Set γ) (x : α) (k : g (f x) ∈ S) :
    (g ∘ f) x ∈ S := by
  show g (f x) ∈ S
  exact k

example {α : Type} (S : Set α) (x : α) (k : x ∈ S) : id x ∈ S := by
  show x ∈ S
  exact k

/-! ### R7. `rw [← h]`, then `rfl` · goal: use `h : f ∘ g = u` from right to left, then regroup `∘`
`rfl` closes an equation whose two sides compute to the same term, such as `u = id ∘ u`.
`h.symm` is the same equation turned around: `u = f ∘ g`. -/
example {α β γ δ : Type} (g : α → β) (f : β → γ) (e : γ → δ) (u : α → γ) (h : f ∘ g = u) :
    e ∘ u = (e ∘ f) ∘ g := by
  rw [← h]
  rfl

example {α β : Type} (u : α → β) : u = id ∘ u := by
  rfl

example {α : Type} (a b : α) (h : a = b) : b = a := by
  exact h.symm

/-! ## Settling a concrete case by computing -/

/-! ### R8. `rw [L]` with `L : … ↔ …` · goal: replace a statement by an equivalent one, also under `¬`
`L` is a theorem of the form `∀ n, A n ↔ B n`; Lean finds the `n` by looking for `A` in the goal. -/
example (A B : ℕ → Prop) (L : ∀ n, A n ↔ B n) (k : ¬ B 3) : ¬ A 3 := by
  rw [L]
  exact k

/-! ### R9. `decide` · closes a statement that Lean can compute to `true`
`∃ f : Fin 2 → Fin 2, …` is a search through 2 · 2 functions; `¬ ∃ f : Fin 3 → Fin 3, …` tries all 27. -/
example : ∃ f : Fin 2 → Fin 2, Swaps f := by
  decide

example : ¬ ∃ f : Fin 3 → Fin 3, Swaps f := by
  decide

/-! ### R10. `refine ⟨![1, 0, 3, 2], ?_⟩` · goal `∃ f, …`: give the function as a vector of its values
`![a, b, c]` is the function on `Fin 3` with `0 ↦ a`, `1 ↦ b`, `2 ↦ c`. -/
example : ∃ f : Fin 4 → Fin 4, Swaps f := by
  refine ⟨![1, 0, 3, 2], ?_⟩
  decide

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A hypothesis about EVERY set is strongest at a well-chosen set: R1, R3, R6
`x` lies in every set that contains all entries of `l` exactly when `x` is an entry of `l`. For `→`,
use the smallest such set, the set of the entries themselves. -/
example (l : List ℕ) (x : ℕ) : (∀ S : Set ℕ, (∀ y ∈ l, y ∈ S) → x ∈ S) ↔ x ∈ l := by
  constructor
  · intro h
    exact h {y | y ∈ l} (fun y hy => hy)
  · intro hx S hS
    exact hS x hx

/-! ### W2. A value of `g` on the values of `f` is a value of `g ∘ f`: R5, R4 -/
example {α β γ : Type} (f : α → β) (g : β → γ) (S : Set α) : Hits g (Hits f S) ⊆ Hits (g ∘ f) S := by
  rintro z ⟨y, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨x, hx, rfl⟩

/-! ### W3. A theorem turns a statement Lean cannot compute into one it can: R8, R9 -/
example (Pairs : ℕ → Prop) (L : ∀ n, Pairs n ↔ ∃ f : Fin n → Fin n, Swaps f) :
    Pairs 2 ∧ ¬ Pairs 3 := by
  constructor
  · rw [L]
    decide
  · rw [L]
    decide

end M245Guide
