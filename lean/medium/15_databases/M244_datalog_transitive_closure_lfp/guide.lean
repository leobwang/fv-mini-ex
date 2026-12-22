/- Guide for M244 (Datalog transitive closure is the least fixed point).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis such as `h` or `k` in an entry is only there to finish the example; it shows what the goal
became.
Some entries use a toy operator on sets of numbers (`Dbl`), NOT the exercise's program; every step
behaves the same on both.
Part W: worked combinations on `Dbl` and on the relation "is the predecessor of".
Assumed: Lean basics.
-/
import Mathlib

namespace M244Guide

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

/-! # Part R · Reference entries -/

/-! ## From an equation to two inclusions -/

/-! ### R1. `apply le_antisymm` · goal `a = b` → two goals, `a ≤ b` and `b ≤ a`
For sets, `≤` is inclusion `⊆`. -/
example {α : Type} [PartialOrder α] (a b : α) (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by
  apply le_antisymm
  exacts [h₁, h₂]

/-! ## Upper bound: the least fixed point is below every closed set -/

/-! ### R2. `apply OrderHom.lfp_le` · goal `OrderHom.lfp f ≤ a` → `f a ≤ a`
To bound the least fixed point by `a`, check that one application of `f` does not leave `a`. -/
example {α : Type} [CompleteLattice α] (f : α →o α) (a : α) (h : f a ≤ a) : OrderHom.lfp f ≤ a := by
  apply OrderHom.lfp_le
  exact h

/-! ### R3. `rintro x (h | ⟨y, h₁, h₂⟩)` · goal `S ⊆ T` → one goal per way to be in `S`
`rintro` is `intro` that takes the new hypothesis apart at once: `(_ | _)` splits an "or" (a union),
`⟨_, _, _⟩` opens an "exists" and an "and". It looks through definitions such as `Dbl` and `Twice`. -/
example (T : Set ℕ) (h₁ : ∀ n, n ∈ ({1} : Set ℕ) → n ∈ T) (h₂ : ∀ n m, m ∈ T → n = 2 * m → n ∈ T) :
    Dbl T ⊆ T := by
  rintro n (h | ⟨m, hm, hn⟩)
  exact h₁ n h
  exact h₂ n m hm hn

/-! ### R4. `rintro ⟨x, z⟩ h` · goal about all pairs → context gains the two components and `h` -/
example {V : Type} (S T : Set (V × V)) (k : ∀ x z, (x, z) ∈ S → (x, z) ∈ T) : S ⊆ T := by
  rintro ⟨x, z⟩ h
  exact k x z h

/-! ## Paths: `Relation.TransGen r a b` says that some path of one or more `r`-steps leads from `a` to `b` -/

/-! ### R5. `exact Relation.TransGen.single h` · closes `TransGen r a b` from one step `h : r a b` -/
example {V : Type} (r : V → V → Prop) (a b : V) (h : r a b) : Relation.TransGen r a b := by
  exact Relation.TransGen.single h

/-! ### R6. `apply Relation.TransGen.head h` · goal: a path from `a` → a path from the next node
`h : r a b` is the first step. `exact Relation.TransGen.head h k` closes the goal in one go. -/
example {V : Type} (r : V → V → Prop) (a b c : V) (h : r a b) (k : Relation.TransGen r b c) :
    Relation.TransGen r a c := by
  apply Relation.TransGen.head h
  exact k

/-! ### R7. `simp only [Set.mem_setOf_eq] at h` · context: `h : a ∈ {x | p x}` → `h : p a`
On a pair it also computes the components: `(x, z).1` becomes `x`. -/
example {V : Type} (r : V → V → Prop) (x z : V) (G : Prop) (k : Relation.TransGen r x z → G)
    (h : (x, z) ∈ {p : V × V | Relation.TransGen r p.1 p.2}) : G := by
  simp only [Set.mem_setOf_eq] at h
  exact k h

/-! ### R8. `induction h using Relation.TransGen.head_induction_on with | single h' => … | head h' hc ih => …`
· goal list: the path is one step, or a first step `h'` followed by a shorter path `hc`
The end point `b` is fixed. The start point varies, and `ih` is the claim for the next node. -/
example {V : Type} (r : V → V → Prop) (P : V → Prop) (a b : V) (k₁ : ∀ x, r x b → P x)
    (k₂ : ∀ x y, r x y → P y → P x) (h : Relation.TransGen r a b) : P a := by
  induction h using Relation.TransGen.head_induction_on with
    | single h' => ?_
    | head h' hc ih => ?_
  exact k₁ _ h'
  exact k₂ _ _ h' ih

/-! ## Lower bound: put an element into the least fixed point -/

/-! ### R9. `rw [← OrderHom.map_lfp]` · goal: `OrderHom.lfp f` → `f (OrderHom.lfp f)`
The lemma is `f (OrderHom.lfp f) = OrderHom.lfp f`. Used backwards, it unrolls one round of `f`. -/
example {α : Type} [CompleteLattice α] (f : α →o α) (P : α → Prop) (h : P (f (OrderHom.lfp f))) :
    P (OrderHom.lfp f) := by
  rw [← OrderHom.map_lfp]
  exact h

/-! ### R10. `apply Or.inl`, `apply Or.inr` · goal `a ∈ S ∪ T` → `a ∈ S`, or `a ∈ T`
Membership in a union is an "or" by definition, also when the union is behind a name like `Dbl`. -/
example (n : ℕ) (S : Set ℕ) (h : n ∈ ({1} : Set ℕ)) : n ∈ Dbl S := by
  apply Or.inl
  exact h

example (n : ℕ) (S : Set ℕ) (h : n ∈ Twice S) : n ∈ Dbl S := by
  apply Or.inr
  exact h

/-! ### R11. `exact ⟨_, h₁, h₂⟩` · closes `∃ y, A y ∧ B y`; Lean reads the witness `_` off `h₁`
It also works when the "exists" is behind a name like `Twice`. -/
example (n m : ℕ) (S : Set ℕ) (h₁ : m ∈ S) (h₂ : n = 2 * m) : n ∈ Twice S := by
  exact ⟨_, h₁, h₂⟩

/-! # Part W · Worked combinations -/

/-! ### W1. An upper bound: every number that `Dbl` ever produces is positive · R2, R3 -/
example : OrderHom.lfp Dbl ≤ {n | 0 < n} := by
  apply OrderHom.lfp_le
  rintro n (h | ⟨m, hm, hn⟩)
  · simp only [Set.mem_singleton_iff] at h
    simp only [Set.mem_setOf_eq]
    omega
  · simp only [Set.mem_setOf_eq] at hm ⊢
    omega

/-! ### W2. A concrete member: `4` is in the least fixed point, by unrolling three rounds · R9, R10, R11 -/
example : 4 ∈ OrderHom.lfp Dbl := by
  have h1 : 1 ∈ OrderHom.lfp Dbl := by
    rw [← OrderHom.map_lfp]
    exact Or.inl rfl
  have h2 : 2 ∈ OrderHom.lfp Dbl := by
    rw [← OrderHom.map_lfp]
    exact Or.inr ⟨1, h1, rfl⟩
  rw [← OrderHom.map_lfp]
  exact Or.inr ⟨2, h2, rfl⟩

/-! ### W3. Induction on a path between the components of a pair: steps `n → n + 1` only go up · R4, R7, R8 -/
example : {p : ℕ × ℕ | Relation.TransGen (fun a b => b = a + 1) p.1 p.2} ⊆ {p | p.1 < p.2} := by
  rintro ⟨x, z⟩ h
  simp only [Set.mem_setOf_eq] at h ⊢
  induction h using Relation.TransGen.head_induction_on with
  | single h' => omega
  | head h' hc ih => omega

end M244Guide
