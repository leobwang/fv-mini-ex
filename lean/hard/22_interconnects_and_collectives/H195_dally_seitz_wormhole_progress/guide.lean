/- Guide for H195 (Dally–Seitz: an acyclic CDG guarantees wormhole progress).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a "gap of two" order on
`Fin 6`, the least even number above 5, a "+1" relay on ℕ).
Assumed: Lean basics, `by_contra` (E065), and `Relation.TransGen` with its constructors `single`
and `tail` (E173).
-/
import Mathlib

namespace H195Guide

/-! # Part R · Reference entries -/

/-! ## Finite and acyclic: a well-founded relation -/

/-! ### R1. `have : IsTrans α r := ⟨ht⟩` · context gains a local instance "r is transitive"
`IsTrans α r` is a type class with one field, `∀ a b c, r a b → r b c → r a c`. `⟨…⟩` builds it
from a proof of that field. After the `have`, lemmas that ask for `[IsTrans α r]` find it. -/
example {α : Type} (r : α → α → Prop) (ht : ∀ a b c, r a b → r b c → r a c)
    (h : IsTrans α r → False) : False := by
  have : IsTrans α r := ⟨ht⟩
  exact h this

/-! ### R2. `show r b a` · goal `flip r a b` → `r b a`: `flip` swaps the two arguments
`flip r a b` is by definition `r b a`, so `show` (or `exact` with a proof of `r b a`) accepts it. -/
example {α : Type} (r : α → α → Prop) (a b : α) (h : r b a) : flip r a b := by
  show r b a
  exact h

/-! ### R3. `Relation.TransGen.trans` · `TransGen r a b → TransGen r b c → TransGen r a c`
Joins two chains end to start. It closes the goal `TransGen r a c`. -/
example {α : Type} (r : α → α → Prop) (a b c : α) (hab : Relation.TransGen r a b)
    (hbc : Relation.TransGen r b c) : Relation.TransGen r a c := by
  exact Relation.TransGen.trans hab hbc

/-! ### R4. `have : Std.Irrefl r := ⟨hi⟩` · context gains a local instance "no `r a a`"
The one field is `∀ a, ¬ r a a`. -/
example {α : Type} (r : α → α → Prop) (hi : ∀ a, ¬ r a a)
    (h : Std.Irrefl r → False) : False := by
  have : Std.Irrefl r := ⟨hi⟩
  exact h this

/-! ### R5. `Finite.wellFounded_of_trans_of_irrefl r` · closes `WellFounded r`
On a type with finitely many elements, a transitive irreflexive relation has no infinite descending
chain. Both facts must be instances (R1, R4); give `r` (or `_`) explicitly. -/
example {α : Type} [Finite α] (r : α → α → Prop) [IsTrans α r] [Std.Irrefl r] : WellFounded r := by
  exact Finite.wellFounded_of_trans_of_irrefl r

/-! ## Inside a chain of channels -/

/-! ### R6. `obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hx` · context: split a list at a member
`List.append_of_mem : a ∈ l → ∃ s t, l = s ++ a :: t`. -/
example {α : Type} (l : List α) (x : α) (hx : x ∈ l) (G : Prop)
    (h : ∀ l₁ l₂, l = l₁ ++ x :: l₂ → G) : G := by
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hx
  exact h l₁ l₂ hl

/-! ### R7. `List.IsChain.right_of_append` · context gains: the right part of a chain is a chain
`List.IsChain r l` says every two neighbours of `l` are related: `r l[0] l[1]`, `r l[1] l[2]`, …
`h.right_of_append : IsChain r l₂` for `h : IsChain r (l₁ ++ l₂)`. -/
example {α : Type} (r : α → α → Prop) (l₁ l₂ : List α) (h : List.IsChain r (l₁ ++ l₂)) :
    List.IsChain r l₂ := by
  have h2 := h.right_of_append
  exact h2

/-! ### R8. `List.relationReflTransGen_of_exists_isChain` · context gains: first element →* last
For `hch : IsChain r l` and `hne : l ≠ []`, it gives `ReflTransGen r (l.head hne) (l.getLast hne)`:
zero or more `r` steps lead from the first element to the last. For `l = x :: t`, the proof of
`hne` is `List.cons_ne_nil x t`, and `(x :: t).head _` is `x` by definition. -/
example {α : Type} (r : α → α → Prop) (x : α) (t : List α) (hch : List.IsChain r (x :: t)) :
    Relation.ReflTransGen r x ((x :: t).getLast (List.cons_ne_nil x t)) := by
  have key := List.relationReflTransGen_of_exists_isChain (x :: t) hch (List.cons_ne_nil x t)
  exact key

/-! ### R9. `unfold D` · goal: the name `D` → its body
`lastOf l h` is defined as `l.getLast h`. -/
def lastOf {α : Type} (l : List α) (h : l ≠ []) : α := l.getLast h

example {α : Type} (l : List α) (hne : l ≠ []) (P : α → Prop) (h : P (l.getLast hne)) :
    P (lastOf l hne) := by
  unfold lastOf
  exact h

/-! ### R10. `simp only [he]` · goal: rewrite `l` where a proof about `l` depends on it
In `l.getLast hne` the proof `hne : l ≠ []` mentions `l`, so `rw [he]` fails with "motive is not
type correct". `simp only [he]` rewrites `l` and builds the new proof itself (printed `⋯`). -/
example {α : Type} (l l' : List α) (hne : l ≠ []) (he : l = l') (P : α → Prop)
    (h : ∀ h', P (l'.getLast h')) : P (l.getLast hne) := by
  simp only [he]
  exact h _

/-! ### R11. `List.getLast_append_of_ne_nil` · goal: last of `l₁ ++ l₂` → last of `l₂`
`List.getLast_append_of_ne_nil (h₁ : l₁ ++ l₂ ≠ []) (h₂ : l₂ ≠ []) :
(l₁ ++ l₂).getLast h₁ = l₂.getLast h₂`. Pass `_` for `h₁`: `rw` finds it in the goal. -/
example {α : Type} (l₁ : List α) (x : α) (t : List α) (P : α → Prop)
    (h : P ((x :: t).getLast (List.cons_ne_nil x t))) :
    P ((l₁ ++ x :: t).getLast (by simp)) := by
  rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil x t)]
  exact h

/-! ## A minimal element -/

/-! ### R12. `obtain ⟨m, hm, hmin⟩ := hwf.has_min S hS` · context gains a minimal element of `S`
`WellFounded.has_min : WellFounded r → ∀ S : Set α, S.Nonempty → ∃ a ∈ S, ∀ x ∈ S, ¬ r x a`.
No element of `S` is `r`-below `m`. -/
example {α : Type} (r : α → α → Prop) (hwf : WellFounded r) (S : Set α) (hS : S.Nonempty) (G : Prop)
    (h : ∀ m ∈ S, (∀ x ∈ S, ¬ r x m) → G) : G := by
  obtain ⟨m, hm, hmin⟩ := hwf.has_min S hS
  exact h m hm hmin

/-! ### R13. `hS.image f` · `(f '' S).Nonempty` from `hS : S.Nonempty`
`f '' S` is the image `{f i | i ∈ S}`; `Set.Nonempty.image` says it has an element when `S` does. -/
example {ι β : Type} (f : ι → β) (S : Set ι) (hS : S.Nonempty) (h : (f '' S).Nonempty → False) :
    False := by
  have hT := hS.image f
  exact h hT

/-! ### R14. `obtain ⟨i, hi, rfl⟩ := hy` with `hy : y ∈ f '' S` · context: `y` becomes `f i`
`y ∈ f '' S` means `∃ i, i ∈ S ∧ f i = y`. The pattern `rfl` substitutes `f i` for `y` everywhere. -/
example {ι β : Type} (f : ι → β) (S : Set ι) (y : β) (Q : β → Prop) (hy : y ∈ f '' S) (hQ : Q y)
    (h : ∀ i ∈ S, Q (f i) → False) : False := by
  obtain ⟨i, hi, rfl⟩ := hy
  exact h i hi hQ

/-! ### R15. `⟨i, hi, rfl⟩ : f i ∈ f '' S` · closes a membership in an image
The witness `i`, the proof `hi : i ∈ S`, and the proof `f i = f i`; also `Set.mem_image_of_mem f hi`. -/
example {ι β : Type} (f : ι → β) (S : Set ι) (i : ι) (hi : i ∈ S) : f i ∈ f '' S := by
  exact ⟨i, hi, rfl⟩

/-! ## The contradiction -/

/-! ### R16. `rintro ⟨ha, hb⟩` · goal `¬ D`, with `D` defined as `A ∧ B` → context gains `ha hb`
`¬ D` is `D → False`, so `rintro` assumes `D`; the pattern looks through the definition and takes
the `∧` apart. -/
def Both (A B : Prop) : Prop := A ∧ B

example (A B : Prop) (h : A → B → False) : ¬ Both A B := by
  rintro ⟨ha, hb⟩
  exact h ha hb

/-! ### R17. `apply hn` with `hn : ¬ A` · goal `False` → `A`
`¬ A` is `A → False`, so `apply` leaves the premise `A` to prove. The same works for `hn x hx` when
`hn : ∀ x ∈ S, ¬ A x`, and for a lemma whose conclusion is `¬ A`. -/
example (A : Prop) (hn : ¬ A) (ha : A) : False := by
  apply hn
  exact ha

/-! ### R18. `Relation.TransGen.head'` · `r a b → ReflTransGen r b c → TransGen r a c`
One step first, then zero or more: one or more steps in total. -/
example {α : Type} (r : α → α → Prop) (a b c : α) (hab : r a b) (hbc : Relation.ReflTransGen r b c) :
    Relation.TransGen r a c := by
  exact Relation.TransGen.head' hab hbc

/-! ## Everything at once: `Set.univ` -/

/-! ### R19. `by_contra h` · goal `G` → `False`, context gains `h : ¬G`
Proof by contradiction (classical): assume the goal is false and derive `False`. -/
example (G : Prop) (h0 : ¬G → False) : G := by
  by_contra h
  exact h0 h

/-! ### R20. `Set.univ_nonempty` · `(Set.univ : Set ι).Nonempty`, when `[Nonempty ι]`
`Set.univ` is the set of all elements of `ι`. -/
example {ι : Type} [Nonempty ι] (h : (Set.univ : Set ι).Nonempty → False) : False := by
  have hU := Set.univ_nonempty (α := ι)
  exact h hU

/-! ### R21. `Set.mem_univ x` · `x ∈ Set.univ`
Every element lies in `Set.univ`. -/
example {ι : Type} (x : ι) : x ∈ (Set.univ : Set ι) := by
  exact Set.mem_univ x

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. "At least two apart" on `Fin 6` is well-founded: two local instances (R1, R4), then R5
`gap2 a b` says `b` is at least two above `a`. Mathlib has no instances for it; `omega` proves both
fields. -/
def gap2 (a b : Fin 6) : Prop := a.val + 2 ≤ b.val

example : WellFounded gap2 := by
  have : IsTrans (Fin 6) gap2 := ⟨fun a b c hab hbc => by unfold gap2 at *; omega⟩
  have : Std.Irrefl gap2 := ⟨fun a h => by unfold gap2 at h; omega⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-! ### W2. The least even number above 5: R12 on a set given by a property
`wellFounded_lt` is the well-foundedness of `<` on ℕ. `hmin` then says no member of the set is
below `m`. -/
example : ∃ m, (5 < m ∧ Even m) ∧ ∀ x, 5 < x ∧ Even x → ¬ x < m := by
  obtain ⟨m, hm, hmin⟩ :=
    (wellFounded_lt (α := ℕ)).has_min {x | 5 < x ∧ Even x} ⟨6, by decide, ⟨3, rfl⟩⟩
  exact ⟨m, hm, fun x hx => hmin x hx⟩

/-! ### W3. A "+1" relay: one step, then a chain list (R8), gives one or more steps (R18) -/
def up1 (a b : ℕ) : Prop := b = a + 1

example : Relation.TransGen up1 0 3 := by
  have hch : List.IsChain up1 [1, 2, 3] := by simp [up1]
  have key := List.relationReflTransGen_of_exists_isChain [1, 2, 3] hch (by simp)
  exact Relation.TransGen.head' (show up1 0 1 from rfl) key

end H195Guide
