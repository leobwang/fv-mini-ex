/- Guide for M248 (Conflict-equivalent schedules have the same precedence graph).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`G` is any goal and `P` any property. A hypothesis `k` in an entry is only there to finish the example;
it shows what the step produced.
Part W: worked combinations on objects that are NOT the exercise's (lists of numbers whose last
entry is set to zero, bounded functions).
Assumed: Lean basics.
-/
import Mathlib

namespace M248Guide

/-- `c` occurs in the list: a recursive definition whose second case is an `∨`. -/
def Has (c : ℕ) : List ℕ → Prop
  | [] => False
  | x :: l => x = c ∨ Has c l

/-- One step of a relation between lists: the last number `y`, if it is at most 9, is set to zero. -/
inductive Clear : List ℕ → List ℕ → Prop
  | clear (l : List ℕ) (y : ℕ) (hy : y ≤ 9) : Clear (l ++ [y]) (l ++ [0])

/-- Four numbers in increasing order: a defined name whose body is `_ ∧ _ ∧ _`. -/
def InOrder (a b c d : ℕ) : Prop := a ≤ b ∧ b ≤ c ∧ c ≤ d

/-- `c` is an upper bound for `f` on `S`: a defined name whose body is a `∀`. -/
def Below {α : Type} (S : Set α) (f : α → ℤ) (c : ℤ) : Prop := ∀ x ∈ S, f x ≤ c

/-- `f` has an upper bound on `S` that is at least 0: a defined name whose body is an `∃`. -/
def Bounded {α : Type} (S : Set α) (f : α → ℤ) : Prop := ∃ c : ℤ, 0 ≤ c ∧ Below S f c

/-! # Part R · Reference entries -/

/-! ## Taking the hypotheses apart -/

/-! ### R1. `cases h with | clear l y hy => …` · goal and context: the endpoints of a step → their form
`Clear` has one constructor, so there is one case. You choose the names after the constructor's name.
Normally you write the proof right after `=>`; `?_` postpones it, so that the infoview shows the goal. -/
example (P : List ℕ → List ℕ → Prop) (k : ∀ l y, y ≤ 9 → P (l ++ [y]) (l ++ [0]))
    (m m' : List ℕ) (h : Clear m m') : P m m' := by
  cases h with
    | clear l y hy => ?_
  exact k l y hy

/-! ### R2. `induction l with | nil => … | cons x l ih => …` · goal → two goals; the second one has `ih` -/
example (P : List ℕ → Prop) (k₀ : P []) (k₁ : ∀ x l, P l → P (x :: l)) (l : List ℕ) : P l := by
  induction l with
    | nil => ?_
    | cons x l ih => ?_
  exact k₀
  exact k₁ x l ih

/-! ## A negated `∧`, turned around -/

/-! ### R3. `rintro ⟨h₁, h₂, h₃⟩` on `¬ D` · goal → `False`; context gains the three parts of `D` -/
example (a b c d : ℕ) (k : a ≤ b → b ≤ c → c ≤ d → False) : ¬ InOrder a b c d := by
  rintro ⟨h₁, h₂, h₃⟩
  exact k h₁ h₂ h₃

/-! ### R4. `refine h ⟨?_, ?_, ?_⟩` for `h : ¬ D` · goal: `False` → the three parts of `D`
`¬ D` is `D → False`, so `h` applied to a proof of `D` proves `False`. A part you can already prove may
be written in place of its `?_`. -/
example (a b c d : ℕ) (h : ¬ InOrder a b c d) (k₁ : a ≤ b) (k₂ : b ≤ c) (k₃ : c ≤ d) : False := by
  refine h ⟨?_, ?_, ?_⟩
  exacts [k₁, k₂, k₃]

/-! ### R5. `h.symm` · turns `x ≠ y`, `x = y` or `p ∨ q` around -/
example {α : Type} (x y : α) (p q : Prop) (h₁ : x ≠ y) (h₂ : p ∨ q) : y ≠ x ∧ (q ∨ p) := by
  exact ⟨h₁.symm, h₂.symm⟩

/-! ## Computing a recursive definition -/

/-! ### R6. `simp only [List.nil_append, List.cons_append]` · goal: `++` moves out of the way
`[] ++ l` becomes `l`, and `(x :: l) ++ m` becomes `x :: (l ++ m)`. -/
example (l m : List ℕ) (x : ℕ) (P : List ℕ → Prop) (k : P l ∧ P (x :: (l ++ m))) :
    P ([] ++ l) ∧ P (x :: l ++ m) := by
  simp only [List.nil_append, List.cons_append]
  exact k

/-! ### R7. `simp only [D]` for a recursive `D` · goal: one unfolding per `::` that is visible
It stops at a list that is a variable or a `++`. -/
example (c x y : ℕ) (l : List ℕ) (P : Prop → Prop) (k : P (x = c ∨ y = c ∨ Has c l)) :
    P (Has c (x :: y :: l)) := by
  simp only [Has]
  exact k

/-! ## `∃` over a list, and parts that are false -/

/-! ### R8. `simp only [List.exists_mem_cons_iff]` · goal: `∃ x ∈ a :: l, …` → "the head, or in the tail" -/
example {α : Type} (a : α) (l : List α) (Q : α → Prop) (P : Prop → Prop)
    (k : P (Q a ∨ ∃ x ∈ l, Q x)) : P (∃ x ∈ a :: l, Q x) := by
  simp only [List.exists_mem_cons_iff]
  exact k

/-! ### R9. `simp only [h, false_and, false_or]` for `h : ¬ A` · goal: `A ∧ B ∨ C` → `C`
`h` replaces `A` by `False`; `false_and` and `false_or` then delete it. -/
example (A B C : Prop) (P : Prop → Prop) (h : ¬ A) (k : P C) : P (A ∧ B ∨ C) := by
  simp only [h, false_and, false_or]
  exact k

/-! ## Goals `_ ∨ _ ↔ _ ∨ _` -/

/-! ### R10. `exact or_left_comm` · closes `A ∨ B ∨ C ↔ B ∨ A ∨ C` -/
example (A B C : Prop) : A ∨ B ∨ C ↔ B ∨ A ∨ C := by
  exact or_left_comm

/-! ### R11. `refine or_congr ?_ h` for `h : B ↔ B'` · goal: `A ∨ B ↔ A' ∨ B'` → `A ↔ A'` -/
example (A A' B B' : Prop) (h : B ↔ B') (k : A ↔ A') : A ∨ B ↔ A' ∨ B' := by
  refine or_congr ?_ h
  exact k

/-! ## Two lists with the same members -/

/-! ### R12. `simp only [List.mem_append, List.mem_cons]` · goal: list membership → `∨`s -/
example {α : Type} (x a : α) (l m : List α) (P : Prop → Prop) (k : P (x ∈ l ∨ x = a ∨ x ∈ m)) :
    P (x ∈ l ++ a :: m) := by
  simp only [List.mem_append, List.mem_cons]
  exact k

/-! ### R13. `tauto` · closes a goal that follows by the rules for `∧ ∨ ¬ → ↔` alone -/
example (A B C : Prop) : A ∨ B ∨ C ↔ (C ∨ A) ∨ B := by
  tauto

/-! ### R14. `simp only [h]` for `h : ∀ x, x ∈ l ↔ x ∈ m` · goal: rewrites under `∃`
`rw [h]` cannot do this: the `x` of the goal is bound by the `∃`. -/
example {α : Type} (l m : List α) (Q : α → Prop) (P : Prop → Prop) (h : ∀ x, x ∈ l ↔ x ∈ m)
    (k : P (∃ x ∈ m, Q x)) : P (∃ x ∈ l, Q x) := by
  simp only [h]
  exact k

/-! ## Chains of steps -/

/-! ### R15. `induction h with | refl => … | tail hc hstep ih => …` · goal → "no step", "one more step"
`Relation.ReflTransGen r a b` says that some number of `r`-steps, possibly zero, leads from `a` to `b`.
`tail` splits off the last step. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α) (k₀ : P a)
    (k₁ : ∀ x y, r x y → P x → P y) (h : Relation.ReflTransGen r a b) : P b := by
  induction h with
    | refl => ?_
    | tail hc hstep ih => ?_
  exact k₀
  exact k₁ _ _ hstep ih

/-! ### R16. `exact h₁.trans h₂` · closes `A ↔ C`, from `A ↔ B` and `B ↔ C` -/
example (A B C : Prop) (h₁ : A ↔ B) (h₂ : B ↔ C) : A ↔ C := by
  exact h₁.trans h₂

/-! ## An `∃` behind a name -/

/-! ### R17. `rintro ⟨c, hc, hb⟩` on `D → G` · context gains the witness and its properties -/
example {α : Type} (S : Set α) (f : α → ℤ) (G : Prop) (k : ∀ c, 0 ≤ c → Below S f c → G) :
    Bounded S f → G := by
  rintro ⟨c, hc, hb⟩
  exact k c hc hb

/-! ### R18. A `∀` behind a name: `intro x hx` proves it, `h x hx` uses it · goal and context -/
example {α : Type} (S : Set α) (f : α → ℤ) (c d : ℤ) (hcd : c ≤ d) (h : Below S f c) :
    Below S f d := by
  intro x hx
  have e := h x hx
  exact e.trans hcd

/-! ### R19. `h.mpr hb`, `h.mp ha` for `h : A ↔ B` · context: a proof of one side → of the other -/
example (A B G : Prop) (k : A → G) (h : A ↔ B) (hb : B) : G := by
  have ha := h.mpr hb
  exact k ha

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Clearing the last number does not matter when you look for a `c` above 9: R1, R2, R6, R7, R11
The empty list is settled by arithmetic (`or_false` turns `p ∨ False` into `p`). In the other case the
first element is the same on both sides, so R11 can take `Iff.rfl : A ↔ A` and the induction hypothesis
at once. -/
example (c : ℕ) (hc : 9 < c) (m m' : List ℕ) (h : Clear m m') : Has c m ↔ Has c m' := by
  cases h with
  | clear l y hy =>
    induction l with
    | nil =>
      simp only [List.nil_append, Has, or_false]
      omega
    | cons x l ih =>
      simp only [List.cons_append, Has]
      exact or_congr Iff.rfl ih

/-! ### W2. An `∃` does not see the order of two joined lists: R12, R13, R14 -/
example (l m : List ℕ) (Q : ℕ → Prop) (k : ∃ x ∈ m ++ l, Q x) : ∃ x ∈ l ++ m, Q x := by
  have h : ∀ x, x ∈ l ++ m ↔ x ∈ m ++ l := by
    intro x
    simp only [List.mem_append]
    tauto
  simp only [h]
  exact k

/-! ### W3. Any number of clearings never makes the sum larger: R15, then R1 on the last step -/
example (m m' : List ℕ) (h : Relation.ReflTransGen Clear m m') : m'.sum ≤ m.sum := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    cases hstep with
    | clear l y hy =>
      simp only [List.sum_append, List.sum_singleton] at ih ⊢
      omega

/-! ### W4. A bound for `f` on `S` is a bound on every smaller set: R17, `refine ⟨_, _, ?_⟩`, R18 -/
example {α : Type} (S S' : Set α) (f : α → ℤ) (hS : S' ⊆ S) : Bounded S f → Bounded S' f := by
  rintro ⟨c, hc, hb⟩
  refine ⟨c, hc, ?_⟩
  intro x hx
  exact hb x (hS hx)

end M248Guide
