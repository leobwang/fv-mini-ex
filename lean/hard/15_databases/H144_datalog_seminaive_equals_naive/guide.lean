/- Guide for H144 (Semi-naive Datalog evaluation equals naive evaluation).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis such as `h`, `k₁` or `g` in an entry is only there to finish the example; it shows what the
goal or the context became.
Some entries use toys on numbers (`Twice`, `Dbl`, `Stage`, `acc`), NOT the exercise's program; every step
behaves the same on both.
Part W: worked combinations on the toys and on plain sets.
Assumed: Lean basics.
-/
import Mathlib

namespace H144Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- The doubles of the numbers in `S`. -/
def Twice (S : Set ℕ) : Set ℕ := {n | ∃ m, m ∈ S ∧ n = 2 * m}

/-- One round of the rules "1 is in" and "if `m` is in, then `2 * m` is in". `→o` bundles a function
with a proof (`monotone'`) that a larger input gives a larger output. -/
def Dbl : Set ℕ →o Set ℕ where
  toFun S := {1} ∪ Twice S
  monotone' := by
    rintro S S' hS n (h | ⟨m, hm, hn⟩)
    · exact Or.inl h
    · exact Or.inr ⟨m, hS hm, hn⟩

/-- `k` rounds of `Dbl`, starting from the set `{3}`. -/
def Stage (k : ℕ) : Set ℕ := Dbl^[k] {3}

/-- A pair computed stage by stage: a running sum, and the next number to add (1, 3, 5, …). -/
def acc : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 => ((acc k).1 + (acc k).2, (acc k).2 + 2)

/-! # Part R · Reference entries -/

/-! ## Unrolling one round of an iterated function -/

/-! ### R1. `rw [Stage]` · goal: a defined name → its body, at the first place where it occurs -/
example (k : ℕ) (P : Set ℕ → Prop) (h : P (Dbl^[k + 1] {3})) : P (Stage (k + 1)) := by
  rw [Stage]
  exact h

/-! ### R2. `rw [Function.iterate_succ_apply']` · goal: `f^[n + 1] x` → `f (f^[n] x)`
`f^[n] x` is `f` applied `n` times to `x`. The `'` version puts the extra `f` on the outside. -/
example {α : Type} (f : α → α) (x : α) (n : ℕ) (P : α → Prop) (h : P (f (f^[n] x))) :
    P (f^[n + 1] x) := by
  rw [Function.iterate_succ_apply']
  exact h

/-! ### R3. `rfl` · closes an equation between a definition and its body -/
example (k : ℕ) : Dbl (Dbl^[k] {3}) = {1} ∪ Twice (Stage k) := by
  rfl

/-! ## Induction and inclusions -/

/-! ### R4. `induction k with | zero => … | succ k ih => …` · goal list: `P 0`, and `P (k + 1)` from
`ih : P k` -/
example (P : ℕ → Prop) (k₁ : P 0) (k₂ : ∀ k, P k → P (k + 1)) (k : ℕ) : P k := by
  induction k with
    | zero => ?_
    | succ k ih => ?_
  exact k₁
  exact k₂ k ih

/-! ### R5. `exact Set.empty_subset _` · closes `∅ ⊆ S`, also when `∅` is what the left side computes to -/
example (S : Set ℕ) : ∅ ⊆ S := by
  exact Set.empty_subset _

example (S : Set ℕ) : Dbl^[0] ∅ ⊆ S := by
  exact Set.empty_subset _

/-! ### R6. `exact f.monotone h` · closes `f a ≤ f b` from `h : a ≤ b`, for a bundled `f : α →o β`
For sets, `≤` is `⊆`. It also closes the goal when one or both sides are written with the body of `f`. -/
example {α β : Type} [Preorder α] [Preorder β] (f : α →o β) (a b : α) (h : a ≤ b) : f a ≤ f b := by
  exact f.monotone h

example (S T : Set ℕ) (h : S ⊆ T) : {1} ∪ Twice S ⊆ Dbl T := by
  exact Dbl.monotone h

/-! ## Equality of two sets, element by element -/

/-! ### R7. `ext n` · goal `A = B` → context gains `n`, goal `n ∈ A ↔ n ∈ B`; then `constructor` -/
example (A B : Set ℕ) (h : ∀ n, n ∈ A ↔ n ∈ B) : A = B := by
  ext n
  exact h n

/-! ### R8. `rintro (_ | _)`, `rintro ⟨_, _⟩` · goal `n ∈ S → G`: introduce the membership, taken apart
`(_ | _)` splits a union, one goal per side. `⟨_, _, _⟩` opens an "exists" with an "and". They nest. -/
example (A B : Set ℕ) (n : ℕ) (G : Prop) (k₁ : ∀ m, m ∈ A → n = 2 * m → G)
    (k₂ : ∀ m, m ∈ B → n = 2 * m → G) : n ∈ Twice (A ∪ B) → G := by
  rintro ⟨m, hm | hm, hn⟩
  exact k₁ m hm hn
  exact k₂ m hm hn

/-! ### R9. `exact Or.inl ⟨_, h₁, h₂⟩`, `exact ⟨_, Or.inl h₁, h₂⟩` · closes a membership
`Or.inl` / `Or.inr` choose the left / right side of a union. Lean reads the witness `_` off `h₁`. -/
example (A B : Set ℕ) (n m : ℕ) (h₁ : m ∈ A) (h₂ : n = 2 * m) : n ∈ Twice A ∪ B := by
  exact Or.inl ⟨_, h₁, h₂⟩

example (A B : Set ℕ) (n m : ℕ) (h₁ : m ∈ A) (h₂ : n = 2 * m) : n ∈ Twice (A ∪ B) := by
  exact ⟨_, Or.inl h₁, h₂⟩

/-! ## Computing with sets: `∪`, `\` and `∅` -/

/-! ### R10. `obtain ⟨h₁, h₂⟩ := h` · context: `h : A ∧ B` → `h₁ : A` and `h₂ : B` -/
example (A B G : Prop) (g : A → B → G) (h : A ∧ B) : G := by
  obtain ⟨h₁, h₂⟩ := h
  exact g h₁ h₂

/-! ### R11. `rw [Set.union_eq_left]` · goal: `A ∪ B = A` → `B ⊆ A` -/
example {α : Type} (A B : Set α) (P : Prop → Prop) (h : P (B ⊆ A)) : P (A ∪ B = A) := by
  rw [Set.union_eq_left]
  exact h

/-! ### R12. `exact False.elim h` · closes any goal from `h : n ∈ ∅`, which computes to `False` -/
example (n : ℕ) (G : Prop) (h : n ∈ (∅ : Set ℕ)) : G := by
  exact False.elim h

/-! ### R13. `rw [Set.sdiff_empty]` · goal: `A \ ∅` → `A` -/
example {α : Type} (A : Set α) (P : Set α → Prop) (h : P A) : P (A \ ∅) := by
  rw [Set.sdiff_empty]
  exact h

/-! ### R14. `rw [Set.union_sdiff_cancel hs]` · goal: `A ∪ B \ A` → `B`, given `hs : A ⊆ B`
`\` binds tighter than `∪`, so `A ∪ B \ A` is `A ∪ (B \ A)`. -/
example {α : Type} (A B : Set α) (hs : A ⊆ B) (P : Set α → Prop) (h : P B) : P (A ∪ (B \ A)) := by
  rw [Set.union_sdiff_cancel hs]
  exact h

/-! ### R15. `rw [← Set.union_assoc]` · goal: `A ∪ (B ∪ C)` → `A ∪ B ∪ C`, which is `(A ∪ B) ∪ C` -/
example {α : Type} (A B C : Set α) (P : Set α → Prop) (h : P (A ∪ B ∪ C)) : P (A ∪ (B ∪ C)) := by
  rw [← Set.union_assoc]
  exact h

/-! ### R16. `simp only [acc]` · goal: a recursive function at stage `k + 1` → its body
It also computes the components: `(a, b).1` becomes `a`. -/
example (k : ℕ) (P : ℕ → ℕ → Prop) (h : P ((acc k).1 + (acc k).2) ((acc k).2 + 2)) :
    P (acc (k + 1)).1 (acc (k + 1)).2 := by
  simp only [acc]
  exact h

/-! ### R17. `rw [Set.union_sdiff_self]` · goal: `A ∪ B \ A` → `A ∪ B` -/
example {α : Type} (A B : Set α) (P : Set α → Prop) (h : P (A ∪ B)) : P (A ∪ (B \ A)) := by
  rw [Set.union_sdiff_self]
  exact h

/-! ### R18. `rw [Set.union_sdiff_left]` · goal: `(A ∪ B) \ A` → `B \ A` -/
example {α : Type} (A B : Set α) (P : Set α → Prop) (h : P (B \ A)) : P ((A ∪ B) \ A) := by
  rw [Set.union_sdiff_left]
  exact h

/-! ## Zero or successor -/

/-! ### R19. `cases k with | zero => … | succ k => …` · goal list: `P 0` and `P (k + 1)`, no `ih` -/
example (P : ℕ → Prop) (k₁ : P 0) (k₂ : ∀ k, P (k + 1)) (k : ℕ) : P k := by
  cases k with
    | zero => ?_
    | succ k => ?_
  exact k₁
  exact k₂ k

/-! ## The least fixed point `OrderHom.lfp f` of a monotone function `f` -/

/-! ### R20. `rw [← OrderHom.map_lfp]` · goal: `OrderHom.lfp f` → `f (OrderHom.lfp f)` -/
example {α : Type} [CompleteLattice α] (f : α →o α) (P : α → Prop) (h : P (f (OrderHom.lfp f))) :
    P (OrderHom.lfp f) := by
  rw [← OrderHom.map_lfp]
  exact h

/-! ### R21. `apply le_antisymm` · goal `a = b` → two goals, `a ≤ b` and `b ≤ a`
For sets, `≤` is inclusion `⊆`. -/
example {α : Type} [PartialOrder α] (a b : α) (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by
  apply le_antisymm
  exacts [h₁, h₂]

/-! ### R22. `apply Set.iUnion_subset` · goal `⋃ k, S k ⊆ T` → `S i ⊆ T` for every `i` -/
example {α : Type} (S : ℕ → Set α) (T : Set α) (h : ∀ i, S i ⊆ T) : ⋃ k, S k ⊆ T := by
  apply Set.iUnion_subset
  exact h

/-! ### R23. `apply OrderHom.lfp_le` · goal `OrderHom.lfp f ≤ a` → `f a ≤ a` -/
example {α : Type} [CompleteLattice α] (f : α →o α) (a : α) (h : f a ≤ a) : OrderHom.lfp f ≤ a := by
  apply OrderHom.lfp_le
  exact h

/-! ### R24. `rw [Set.mem_iUnion]` · goal or context: `x ∈ ⋃ k, S k` → `∃ i, x ∈ S i`
In the goal, name a stage with `refine ⟨i, ?_⟩`. In a hypothesis, get one with `obtain ⟨i, hi⟩ := h`. -/
example {α : Type} (S : ℕ → Set α) (x : α) (n : ℕ) (h : x ∈ S n) : x ∈ ⋃ k, S k := by
  rw [Set.mem_iUnion]
  refine ⟨n, ?_⟩
  exact h

example {α : Type} (S : ℕ → Set α) (x : α) (G : Prop) (g : ∀ i, x ∈ S i → G) (h : x ∈ ⋃ k, S k) :
    G := by
  rw [Set.mem_iUnion] at h
  obtain ⟨i, hi⟩ := h
  exact g i hi

/-! ### R25. `rw [Set.sdiff_eq_empty] at h` · context: `h : A \ B = ∅` → `h : A ⊆ B` -/
example {α : Type} (A B : Set α) (G : Prop) (g : A ⊆ B → G) (h : A \ B = ∅) : G := by
  rw [Set.sdiff_eq_empty] at h
  exact g h

/-! ### R26. `refine Set.Subset.trans ?_ h` · goal: `A ⊆ C` → `A ⊆ B`, given `h : B ⊆ C` -/
example {α : Type} (A B C : Set α) (k₁ : A ⊆ B) (h : B ⊆ C) : A ⊆ C := by
  refine Set.Subset.trans ?_ h
  exact k₁

/-! # Part W · Worked combinations -/

/-! ### W1. An induction that needs a stronger claim: `(acc k).1` is the square of `k`
First, the step with the claim about `.1` only. After `rw [ih]` the goal still contains `(acc k).2`, and
`ih` says nothing about it. The extra hypothesis `h` is what is missing. -/
example (k : ℕ) (ih : (acc k).1 = k ^ 2) (h : (acc k).2 = 2 * k + 1) :
    (acc (k + 1)).1 = (k + 1) ^ 2 := by
  simp only [acc]
  rw [ih]
  rw [h]
  ring

/-! So prove both components at once: now `ih` has both facts, and there are two of them to prove
· R4, R10, R16 -/
example (k : ℕ) : (acc k).1 = k ^ 2 ∧ (acc k).2 = 2 * k + 1 := by
  induction k with
    | zero => ?_
    | succ k ih => ?_
  · exact ⟨rfl, rfl⟩
  obtain ⟨ih₁, ih₂⟩ := ih
  simp only [acc]
  rw [ih₁, ih₂]
  constructor
  · ring
  · ring

/-! ### W2. Set algebra by rewriting · R14, R17, R18 -/
example (A B C : Set ℕ) (hs : A ⊆ B) : C ∪ A ∪ (B \ A) = C ∪ B := by
  rw [Set.union_assoc]
  rw [Set.union_sdiff_cancel hs]

example (A B : Set ℕ) : (A ∪ (B \ A)) \ A = B \ A := by
  rw [Set.union_sdiff_self]
  rw [Set.union_sdiff_left]

/-! ### W3. A union of stages that a rule does not leave: find the stage of the new element · R8, R24 -/
example : Twice (⋃ k, {n | n ≤ k}) ⊆ ⋃ k, {n | n ≤ k} := by
  rintro n ⟨m, hm, hn⟩
  rw [Set.mem_iUnion] at hm ⊢
  obtain ⟨k, hk⟩ := hm
  refine ⟨2 * k, ?_⟩
  simp only [Set.mem_setOf_eq] at hk ⊢
  omega

end H144Guide
