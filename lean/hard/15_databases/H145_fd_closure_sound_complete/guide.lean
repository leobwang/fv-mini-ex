/- Guide for H145 (The attribute-closure algorithm is sound and complete).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal", and `G` for a goal the step does not touch. A hypothesis `k` in an
entry is only there to finish the example; it shows what the step produced.
Part W: worked combinations on objects that are NOT the exercise's (`Below`, an upper bound for a
function on a finite set; `withHalves`, a set of numbers together with their halves).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace H145Guide

/-- `c` is an upper bound for `f` on the finite set `S`. -/
def Below {α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ) : Prop :=
  ∀ x ∈ S, f x ≤ c

/-- `S` together with the half (rounded down) of each of its numbers. `S.image g` is `{g x | x ∈ S}`. -/
def withHalves (S : Finset ℕ) : Finset ℕ :=
  S ∪ S.image (fun n => n / 2)

/-- `n` rounds of `withHalves`. -/
def halvesAfter (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  withHalves^[n] S

/-! # Part R · Reference entries -/

/-! ## Statements behind a name, and membership taken apart -/

/-! ### R1. `intro x hx` on a defined predicate · context gains `x`, `hx`; goal: the `∀` is used up
`Below S f c` does not start with `∀`, but its body does, and `intro` looks through the name. -/
example {α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ) (k : ∀ x, x ∈ S → f x ≤ c) :
    Below S f c := by
  intro x hx
  exact k x hx

/-! ### R2. `have e := h x hx` · context gains `e : f x ≤ c`: a defined `∀` applied to an element -/
example {α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ) (x : α) (G : Prop) (k : f x ≤ c → G)
    (h : Below S f c) (hx : x ∈ S) : G := by
  have e := h x hx
  exact k e

/-! ### R3. `rcases Finset.mem_union.mp hx with h | h` · one goal → two; context: `x ∈ S`, then `x ∈ T`
`Finset.mem_union : x ∈ S ∪ T ↔ x ∈ S ∨ x ∈ T`, and `.mp` uses it left to right. In the second example
the `∪` is hidden inside `withHalves`; `.mp` finds it without unfolding. -/
example {α : Type} [DecidableEq α] (S T : Finset α) (x : α) (G : Prop) (k₁ : x ∈ S → G)
    (k₂ : x ∈ T → G) (hx : x ∈ S ∪ T) : G := by
  rcases Finset.mem_union.mp hx with hS | hT
  · exact k₁ hS
  · exact k₂ hT

example (S : Finset ℕ) (x : ℕ) (G : Prop) (k₁ : x ∈ S → G)
    (k₂ : x ∈ S.image (fun n => n / 2) → G) (hx : x ∈ withHalves S) : G := by
  rcases Finset.mem_union.mp hx with hS | hI
  · exact k₁ hS
  · exact k₂ hI

/-! ### R4. `obtain ⟨i, hi, hix⟩ := Finset.mem_biUnion.mp hx` · context: `hx` → an index `i` and its facts
`I.biUnion g` is the union of the sets `g i` for `i ∈ I`. -/
example {ι α : Type} [DecidableEq α] (I : Finset ι) (g : ι → Finset α) (x : α) (G : Prop)
    (k : ∀ i, i ∈ I → x ∈ g i → G) (hx : x ∈ I.biUnion g) : G := by
  obtain ⟨i, hi, hix⟩ := Finset.mem_biUnion.mp hx
  exact k i hi hix

/-! ### R5. `obtain ⟨hS, hp⟩ := Finset.mem_filter.mp hx` · context: `hx` → membership and the condition
The infoview prints `S.filter p` as `Finset.filter p S`, and a filter with a condition written out as
`{x ∈ S | …}` (second example). -/
example {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p] (x : α) (G : Prop)
    (k : x ∈ S → p x → G) (hx : x ∈ S.filter p) : G := by
  obtain ⟨hS, hp⟩ := Finset.mem_filter.mp hx
  exact k hS hp

example (S : Finset ℕ) (n : ℕ) (G : Prop) (k : n ∈ S → n ≤ 7 → G)
    (hn : n ∈ S.filter (fun m => m ≤ 7)) : G := by
  obtain ⟨hS, hp⟩ := Finset.mem_filter.mp hn
  exact k hS hp

/-! ### R6. `have hl := List.mem_toFinset.mp hx` · context gains `hl : x ∈ l`
`l.toFinset` is the finite set of the elements of the list `l`. -/
example {α : Type} [DecidableEq α] (l : List α) (x : α) (G : Prop) (k : x ∈ l → G)
    (hx : x ∈ l.toFinset) : G := by
  have hl := List.mem_toFinset.mp hx
  exact k hl

/-! ### R7. `have hT := hST hx` · context gains `hT : x ∈ T`
`hST : S ⊆ T` is used as a function. The element `x` is implicit, so it is not written. -/
example {α : Type} (S T : Finset α) (x : α) (G : Prop) (k : x ∈ T → G) (hST : S ⊆ T) (hx : x ∈ S) :
    G := by
  have hT := hST hx
  exact k hT

/-! ### R8. `refine h ?_ x hx` · goal → the premise of `h`
`h` ends in `Below T f d`, a `∀` behind a name, so it takes `x` and `hx` after its premise. -/
example {α : Type} (S T : Finset α) (f : α → ℤ) (c d : ℤ) (x : α) (hx : x ∈ T)
    (h : Below S f c → Below T f d) (k : Below S f c) : f x ≤ d := by
  refine h ?_ x hx
  exact k

/-! ## Iterating a function -/

/-! ### R9. `induction n with` on a goal about `f^[n]` · goal → `f^[0] x`, then `f^[n + 1] x` with `ih`
`f^[0] x` is `x` by computation, so `exact k₀ : P x` closes the first goal without a rewrite. Normally
you write each proof right after its `=>`; `?_` postpones it, so that the infoview shows both goals. -/
example {α : Type} (f : α → α) (x : α) (n : ℕ) (P : α → Prop) (k₀ : P x)
    (k₁ : ∀ n, P (f^[n] x) → P (f^[n + 1] x)) : P (f^[n] x) := by
  induction n with
    | zero => ?_
    | succ n ih => ?_
  exact k₀
  exact k₁ n ih

/-! `le_rfl : a ≤ a` closes a `≤` whose two sides are the same by computation. `omega` fails on this goal:
it does not compute `f^[0] x`, and takes it as a new unknown. -/
example (f : ℕ → ℕ) (x : ℕ) : x ≤ f^[0] x := by
  exact le_rfl

/-! ### R10. `rw [Function.iterate_succ_apply']` · goal: `f^[n + 1] x` → `f (f^[n] x)`
The last application comes out in front. Without the `'` the lemma gives `f^[n] (f x)`. -/
example {α : Type} (f : α → α) (x : α) (n : ℕ) (P : α → Prop) (k : P (f (f^[n] x))) :
    P (f^[n + 1] x) := by
  rw [Function.iterate_succ_apply']
  exact k

/-! ### R11. `by_cases he : a = b` · one goal → two; context: `he : a = b`, then `he : ¬a = b` -/
example {α : Type} (a b : α) (G : Prop) (k₁ : a = b → G) (k₂ : ¬a = b → G) : G := by
  by_cases he : a = b
  · exact k₁ he
  · exact k₂ he

/-! ### R12. `rw [he]` with `he : f a = a` · goal: every `f a` → `a`, so `f (f a) = f a` → `f a = a` -/
example {α : Type} (f : α → α) (a : α) (he : f a = a) : f (f a) = f a := by
  rw [he]
  exact he

/-! ### R13. `have hB := h.resolve_left hA` · context gains `hB : B` from `h : A ∨ B` and `hA : ¬A` -/
example (A B G : Prop) (k : B → G) (h : A ∨ B) (hA : ¬A) : G := by
  have hB := h.resolve_left hA
  exact k hB

/-! ## Subsets and counting -/

/-! ### R14. `Finset.subset_union_left` · closes `S ⊆ S ∪ T`, also with the `∪` hidden behind a name
Its arguments are implicit. In a `have`, write the type out, or Lean cannot know which `S` you mean. -/
example {α : Type} [DecidableEq α] (S T : Finset α) : S ⊆ S ∪ T := by
  exact Finset.subset_union_left

example (S : Finset ℕ) (G : Prop) (k : S ⊆ withHalves S → G) : G := by
  have hsub : S ⊆ withHalves S := Finset.subset_union_left
  exact k hsub

/-! ### R15. `have hs := hST.ssubset_of_ne hne` · context gains the strict inclusion `hs : S ⊂ T`
`hne` must say `S ≠ T`. If you have `h : ¬T = S`, the flipped fact is `Ne.symm h`. -/
example {α : Type} (S T : Finset α) (G : Prop) (k : S ⊂ T → G) (hST : S ⊆ T) (hne : ¬T = S) : G := by
  have hs := hST.ssubset_of_ne (Ne.symm hne)
  exact k hs

/-! ### R16. `have hlt := Finset.card_lt_card hs` · context gains `hlt : S.card < T.card`
`S.card` is the number of elements of `S`. -/
example {α : Type} (S T : Finset α) (G : Prop) (k : S.card < T.card → G) (hs : S ⊂ T) : G := by
  have hlt := Finset.card_lt_card hs
  exact k hlt

/-! ### R17. `omega` · closes a goal of linear arithmetic over `ℕ` and `ℤ`, using the context
Terms such as `S.card` are unknowns to it. -/
example {α : Type} (S T : Finset α) (n k : ℕ) (h : n + k ≤ S.card) (hlt : S.card < T.card) :
    n + (k + 1) ≤ T.card := by
  omega

/-! ### R18. `have hu := Finset.card_le_univ S` · context gains `hu : S.card ≤ Fintype.card α`
`[Fintype α]` says that `α` is finite, and `Fintype.card α` is its number of elements. -/
example {α : Type} [Fintype α] (S : Finset α) (G : Prop) (k : S.card ≤ Fintype.card α → G) : G := by
  have hu := Finset.card_le_univ S
  exact k hu

/-! ### R19. `unfold d at h ⊢` · context and goal: the name `d` → its body, in `h` and in the goal (`⊢`)
Without this step `omega` fails: to it, `(halvesAfter 3 S).card` and `(withHalves^[3] S).card` are two
different unknowns. -/
example (S : Finset ℕ) (b : ℕ) (g : (withHalves^[3] S).card ≤ 5) (h : b ≤ (halvesAfter 3 S).card) :
    (halvesAfter 3 S).card + b ≤ 10 := by
  unfold halvesAfter at h ⊢
  omega

/-! ### R20. `have e := Finset.eq_of_subset_of_card_le hST hle` · context gains `e : S = T`
The bound `hle : T.card ≤ S.card` is about the larger set: it has no room for more elements. -/
example {α : Type} (S T : Finset α) (G : Prop) (k : S = T → G) (hST : S ⊆ T)
    (hle : T.card ≤ S.card) : G := by
  have e := Finset.eq_of_subset_of_card_le hST hle
  exact k e

/-! ### R21. `have key : ∀ n : ℕ, P n` before using it at one number · goal → `∀ n, P n`, then the old goal
`Fintype.card α` is one fixed number. The claim for every `n` gives induction a variable to run on. -/
example {α : Type} [Fintype α] (P : ℕ → Prop) (k : ∀ n, P n) : P (Fintype.card α) := by
  have key : ∀ n : ℕ, P n
  · exact k
  exact key (Fintype.card α)

/-! ### R22. `refine hST.trans ?_` · goal: `S ⊆ U` → `T ⊆ U`; `subset_rfl` closes `S ⊆ S`
With both halves at hand, write `exact hST.trans hTU`. -/
example {α : Type} (S T U : Finset α) (hST : S ⊆ T) (hTU : T ⊆ U) : S ⊆ U := by
  refine hST.trans ?_
  exact hTU

example {α : Type} (S : Finset α) : S ⊆ S := by
  exact subset_rfl

/-! ## Membership built up -/

/-! ### R23. `rw [← he]` with `he : f S = S` · goal: `x ∈ S` → `x ∈ f S`
The backward rewrite makes the goal longer on purpose: `f S` may be easier to enter. -/
example {α : Type} (f : Finset α → Finset α) (S : Finset α) (x : α) (he : f S = S) (k : x ∈ f S) :
    x ∈ S := by
  rw [← he]
  exact k

/-! ### R24. `refine Finset.mem_union_right S ?_` · goal: `x ∈ S ∪ T` → `x ∈ T`
The explicit argument is the OTHER set. It works through a name such as `withHalves`, too. -/
example {α : Type} [DecidableEq α] (S T : Finset α) (x : α) (k : x ∈ T) : x ∈ S ∪ T := by
  refine Finset.mem_union_right S ?_
  exact k

example (S : Finset ℕ) (x : ℕ) (k : x ∈ S.image (fun n => n / 2)) : x ∈ withHalves S := by
  refine Finset.mem_union_right S ?_
  exact k

/-! ### R25. `refine Finset.mem_biUnion.mpr ⟨i, ?_, hix⟩` · goal: `x ∈ I.biUnion g` → `i ∈ I`
You name the index `i`; `hix : x ∈ g i` is the proof that `x` is in its set. -/
example {ι α : Type} [DecidableEq α] (I : Finset ι) (g : ι → Finset α) (x : α) (i : ι)
    (hix : x ∈ g i) (k : i ∈ I) : x ∈ I.biUnion g := by
  refine Finset.mem_biUnion.mpr ⟨i, ?_, hix⟩
  exact k

/-! ### R26. `refine Finset.mem_filter.mpr ⟨?_, hp⟩`, `refine List.mem_toFinset.mpr ?_` · goal, one layer each
The same lemmas as R5 and R6, right to left. -/
example {α : Type} [DecidableEq α] (l : List α) (p : α → Prop) [DecidablePred p] (x : α) (hp : p x)
    (k : x ∈ l) : x ∈ l.toFinset.filter p := by
  refine Finset.mem_filter.mpr ⟨?_, hp⟩
  refine List.mem_toFinset.mpr ?_
  exact k

/-! ## A relation with two chosen elements -/

/-! ### R27. `rcases hs with rfl | rfl` on `hs : s ∈ {f 0, f 1}` · one goal → two, `s` replaced in each
Membership in `{a, b}` is by definition `s = a ∨ s = b`, and `rfl` substitutes the equation. -/
example {β : Type} (f : ℕ → β) (s : β) (P : β → Prop) (k₀ : P (f 0)) (k₁ : P (f 1))
    (hs : s ∈ ({f 0, f 1} : Set β)) : P s := by
  rcases hs with rfl | rfl
  · exact k₀
  · exact k₁

/-! ### R28. `of_decide_eq_true h`, `decide_eq_true hp` · between `decide p = true` and `p`
`decide p : Bool` is `true` if the proposition `p` holds and `false` if not. -/
example (p G : Prop) [Decidable p] (k : p → G) (h : decide p = true) : G := by
  have hp := of_decide_eq_true h
  exact k hp

example (p G : Prop) [Decidable p] (k : decide p = true → G) (hp : p) : G := by
  have h := decide_eq_true hp
  exact k h

/-! ### R29. `have e := h.symm` · context gains the equation the other way round, `e : b = a` -/
example {β : Type} (a b : β) (G : Prop) (k : b = a → G) (h : a = b) : G := by
  have e := h.symm
  exact k e

/-! ### R30. `have e := h _ hs` · context gains `e`: a general hypothesis used on one chosen object
`h` speaks about every set `s`. Lean fills `_` with the set that `hs` is about, so the choice is made by
the proof `hs` you hand over. -/
example {β : Type} (Good Nice : Set β → Prop) (a b : β) (G : Prop) (k : Nice {a, b} → G)
    (h : ∀ s : Set β, Good s → Nice s) (hs : Good {a, b}) : G := by
  have e := h _ hs
  exact k e

/-! ### R31. `simp` · closes `a ∈ {a, b}` and `b ∈ {a, b}` -/
example {β : Type} (a b : β) : b ∈ ({a, b} : Set β) := by
  simp

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A growth bound for an iterated function: R9, R10, R2, R17
`hf` is used at the point `f^[n] x`, the one that the rewritten goal is about. -/
example (f : ℕ → ℕ) (hf : ∀ y, y + 2 ≤ f y) (x n : ℕ) : x + 2 * n ≤ f^[n] x := by
  induction n with
    | zero => ?_
    | succ n ih => ?_
  exact le_rfl
  rw [Function.iterate_succ_apply']
  have e := hf (f^[n] x)
  omega

/-! ### W2. A bound on a union of selected sets: R1, then R4 and R5 open the membership, then R2 -/
example {ι α : Type} [DecidableEq α] (I : Finset ι) (p : ι → Prop) [DecidablePred p]
    (g : ι → Finset α) (f : α → ℤ) (c : ℤ) (h : ∀ i ∈ I, p i → Below (g i) f c) :
    Below ((I.filter p).biUnion g) f c := by
  intro x hx
  obtain ⟨i, hi, hix⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hI, hp⟩ := Finset.mem_filter.mp hi
  exact h i hI hp x hix

/-! ### W3. If `S` already has as many elements as the whole type, a larger `T` is `S`: R18, R17, R20 -/
example {α : Type} [Fintype α] (S T : Finset α) (hST : S ⊆ T) (hS : S.card = Fintype.card α) :
    S = T := by
  have hu := Finset.card_le_univ T
  have hle : T.card ≤ S.card := by omega
  exact Finset.eq_of_subset_of_card_le hST hle

/-! ### W4. Choosing the test object: `h` speaks about every colouring `c`, so pick the one that is `true`
exactly on `S` (R30, R28). -/
example {β : Type} [DecidableEq β] (S : Finset β) (y : β)
    (h : ∀ c : β → Bool, (∀ x ∈ S, c x = true) → c y = true) : y ∈ S := by
  have hc : ∀ x ∈ S, (fun z => decide (z ∈ S)) x = true := fun x hx => decide_eq_true hx
  have e := h _ hc
  exact of_decide_eq_true e

/-! ### W5. Two elements of a two-element set: four cases (R27 twice) -/
example (s t : ℤ) (hs : s ∈ ({0, 5} : Set ℤ)) (ht : t ∈ ({0, 5} : Set ℤ)) :
    s * t = 0 ∨ s = t := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

end H145Guide
