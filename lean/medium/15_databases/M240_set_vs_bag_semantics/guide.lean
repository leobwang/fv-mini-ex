/- Guide for M240 (What transfers from set semantics to bag semantics).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis such as `h` in an entry is only there to finish the example; it shows what the goal became.
The entries on datatypes use a toy language of signals (`Sig n`, its value `val`, and the shape
condition `Passive`), NOT the exercise's queries; every tactic behaves the same on both.
Part W: worked combinations on the toy language and on bags of numbers.
Assumed: Lean basics.
-/
import Mathlib

namespace M240Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- Signals with `n` channels: an input, a delay, an amplifier, two signals side by side. -/
inductive Sig : ℕ → Type
  | inp (n : ℕ) : Sig n
  | delay {n : ℕ} (s : Sig n) : Sig n
  | gain {n : ℕ} (c : ℤ) (s : Sig n) : Sig n
  | join {n m : ℕ} (s : Sig n) (t : Sig m) : Sig (n + m)

/-- The channel values when every input channel carries `x`. -/
def val (x : ℤ) : {n : ℕ} → Sig n → List ℤ
  | _, .inp n => List.replicate n x
  | _, .delay s => val x s
  | _, .gain c s => (val x s).map (fun y => c * y)
  | _, .join s t => val x s ++ val x t

/-- A signal is passive when it contains no amplifier. -/
def Passive : {n : ℕ} → Sig n → Prop
  | _, .inp _ => True
  | _, .delay s => Passive s
  | _, .gain _ _ => False
  | _, .join s t => Passive s ∧ Passive t

/-! # Part R · Reference entries -/

/-! ## Induction when the statement has a shape condition -/

/-! ### R1. `induction s with | …` with `hs : Passive s` in the context · goal list and context:
`hs` turns into the condition on each constructor, and each IH starts with `Passive s →`.
A variable whose type mentions the index `n` (here `i : Fin n`) becomes `∀ i` in the IH by itself. -/
example (P : {n : ℕ} → Sig n → Fin n → Prop) (hi : ∀ n i, P (.inp n) i)
    (hd : ∀ {n : ℕ} (s : Sig n) (i : Fin n), Passive (.delay s) → (Passive s → ∀ i, P s i) →
      P (.delay s) i)
    (hg : ∀ {n : ℕ} (c : ℤ) (s : Sig n) (i : Fin n), Passive (.gain c s) → P (.gain c s) i)
    (hj : ∀ {n m : ℕ} (s : Sig n) (t : Sig m) (i : Fin (n + m)), Passive (.join s t) →
      (Passive s → ∀ i, P s i) → (Passive t → ∀ i, P t i) → P (.join s t) i)
    {n : ℕ} (s : Sig n) (hs : Passive s) (i : Fin n) : P s i := by
  induction s with
    | inp n => ?_
    | delay s ih => ?_
    | gain c s ih => ?_
    | join s t ihs iht => ?_
  exact hi n i
  exact hd s i hs ih
  exact hg c s i hs
  exact hj s t i hs ihs iht

/-! ### R2. `hs`, `hs.1`, `hs.2`, `hs.elim` · use the shape condition; Lean computes it first
On `delay` it is the condition on `s`; on `join` it is an `∧`; on `gain` it is `False`. -/
example {n : ℕ} (s : Sig n) (G : Prop) (ih : Passive s → G) (hs : Passive (.delay s)) : G := by
  exact ih hs

example {n m : ℕ} (s : Sig n) (t : Sig m) (A B : Prop) (ihs : Passive s → A) (iht : Passive t → B)
    (hs : Passive (.join s t)) : A ∧ B := by
  exact ⟨ihs hs.1, iht hs.2⟩

example {n : ℕ} (c : ℤ) (s : Sig n) (G : Prop) (hs : Passive (.gain c s)) : G := by
  exact hs.elim

/-! ### R3. `rfl` · closes `A ↔ B` when both sides compute to the same proposition -/
example {α : Type} (S : Multiset α) (a : α) : a ∈ S ↔ a ∈ {x | x ∈ S} := by
  rfl

/-! ## Computing a membership -/

/-! ### R4. `simp only [val]` · goal: a recursive function on a constructor → the right side of its arm -/
example (x : ℤ) {n m : ℕ} (s : Sig n) (t : Sig m) (P : List ℤ → Prop)
    (h : P (val x s ++ val x t)) : P (val x (.join s t)) := by
  simp only [val]
  exact h

/-! ### R5. `Multiset.mem_filter`, `Set.mem_setOf_eq` · goal: a row that a condition keeps → `∧`, the condition -/
example {α : Type} (p : α → Prop) [DecidablePred p] (S : Multiset α) (a : α) (P : Prop → Prop)
    (h : P (a ∈ S ∧ p a)) : P (a ∈ Multiset.filter p S) := by
  simp only [Multiset.mem_filter]
  exact h

example {α : Type} (p : α → Prop) (a : α) (P : Prop → Prop) (h : P (p a)) : P (a ∈ {x | p x}) := by
  simp only [Set.mem_setOf_eq]
  exact h

/-! ### R6. `Multiset.mem_add`, `Set.mem_union` · goal: membership in `+` or `∪` → `∨` -/
example {α : Type} (S T : Multiset α) (a : α) (P : Prop → Prop) (h : P (a ∈ S ∨ a ∈ T)) :
    P (a ∈ S + T) := by
  simp only [Multiset.mem_add]
  exact h

example {α : Type} (S T : Set α) (a : α) (P : Prop → Prop) (h : P (a ∈ S ∨ a ∈ T)) :
    P (a ∈ S ∪ T) := by
  simp only [Set.mem_union]
  exact h

/-! ### R7. `Multiset.mem_map`, `Set.mem_image` · goal: membership in a mapped collection → `∃` -/
example {α β : Type} (f : α → β) (S : Multiset α) (b : β) (P : Prop → Prop)
    (h : P (∃ a ∈ S, f a = b)) : P (b ∈ Multiset.map f S) := by
  simp only [Multiset.mem_map]
  exact h

example {α β : Type} (f : α → β) (S : Set α) (b : β) (P : Prop → Prop)
    (h : P (∃ x ∈ S, f x = b)) : P (b ∈ f '' S) := by
  simp only [Set.mem_image]
  exact h

/-! ### R8. `Multiset.mem_bind` · goal: membership in a sum of bags `g a` → `∃ a`, membership in `g a` -/
example {α β : Type} (S : Multiset α) (g : α → Multiset β) (b : β) (P : Prop → Prop)
    (h : P (∃ a ∈ S, b ∈ g a)) : P (b ∈ S.bind g) := by
  simp only [Multiset.mem_bind]
  exact h

/-! ## Using the induction hypothesis -/

/-! ### R9. `rw [ih hs]` · goal: `A a` → `B a`, for the IH `ih : C → ∀ a, (A a ↔ B a)` and `hs : C` -/
example {α : Type} (C : Prop) (A B : α → Prop) (a : α) (hs : C) (ih : C → ∀ a, (A a ↔ B a))
    (P : Prop → Prop) (h : P (B a)) : P (A a) := by
  rw [ih hs]
  exact h

/-! ### R10. `simp only [ih hs]` · goal: the same, but the `a` is bound by an `∃`; `rw` fails there -/
example {α : Type} (C : Prop) (A B Q : α → Prop) (hs : C) (ih : C → ∀ a, (A a ↔ B a))
    (P : Prop → Prop) (h : P (∃ a, B a ∧ Q a)) : P (∃ a, A a ∧ Q a) := by
  simp only [ih hs]
  exact h

/-! ### R11. `simp only [eq_comm]` · closes an `↔` whose sides differ in the direction of an equation -/
example {α β : Type} (A : α → Prop) (f : α → β) (b : β) :
    (∃ a, A a ∧ f a = b) ↔ ∃ a, A a ∧ b = f a := by
  simp only [eq_comm]

/-! ## Refuting a general claim -/

/-! ### R12. `intro h` · goal `¬ A` → `False`; context gains `h : A` -/
example {α : Type} (A : α → Prop) (a : α) (ha : ¬ A a) : ¬ ∀ x, A x := by
  intro h
  exact ha (h a)

/-! ### R13. `have h1 := h a b` · context gains the claim for the chosen `a` and `b` -/
example {α β : Type} (A : α → β → Prop) (G : Prop) (a : α) (b : β) (h : ∀ x y, A x y)
    (g : A a b → G) : G := by
  have h1 := h a b
  exact g h1

/-! ### R14. `simp [names] at h1` · computes in `h1`; closes the goal when `h1` becomes `False`
`delay` changes nothing and `gain 2` doubles, so the two values are different. -/
example (h1 : val 5 (.delay (.inp 1)) = val 5 (.gain 2 (.inp 1))) : False := by
  simp [val] at h1

/-! ### R15. `exact absurd h1 (by decide)` · closes any goal; `decide` proves `¬` of the concrete `h1`
Here `h1` equates two bags of numbers, and `decide` counts copies. -/
example (G : Prop) (h1 : ({3, 3} : Multiset ℕ) = {3}) : G := by
  exact absurd h1 (by decide)

/-! ## Equality of bags -/

/-! ### R16. `ext a` (lemma `Multiset.ext`) · goal `S = T` → context gains `a`, goal compares copies of `a` -/
example {α : Type} [DecidableEq α] (S T : Multiset α)
    (h : ∀ a, Multiset.count a S = Multiset.count a T) : S = T := by
  ext a
  exact h a

/-! ### R17. `Multiset.count_add`, `Multiset.count_filter` · goal: copies in `S + T` → a sum; copies
that pass a filter → an `if` -/
example {α : Type} [DecidableEq α] (S T : Multiset α) (a : α) (P : ℕ → Prop)
    (h : P (Multiset.count a S + Multiset.count a T)) : P (Multiset.count a (S + T)) := by
  simp only [Multiset.count_add]
  exact h

example {α : Type} [DecidableEq α] (p : α → Prop) [DecidablePred p] (S : Multiset α) (a : α)
    (P : ℕ → Prop) (h : P (if p a then Multiset.count a S else 0)) :
    P (Multiset.count a (Multiset.filter p S)) := by
  simp only [Multiset.count_filter]
  exact h

/-! ### R18. `Bool.or_eq_true` · goal: `(a || b) = true` → `a = true ∨ b = true` -/
example (a b : Bool) (P : Prop → Prop) (h : P (a = true ∨ b = true)) : P ((a || b) = true) := by
  simp only [Bool.or_eq_true]
  exact h

/-! ### R19. `by_cases h1 : A <;> by_cases h2 : B` · goal list: four goals, one per answer
The order is: both hold, only `A`, only `B`, neither. -/
example (A B G : Prop) (g : A → B → G) (g1 : A → ¬B → G) (g2 : ¬A → B → G) (g3 : ¬A → ¬B → G) :
    G := by
  by_cases h1 : A <;> by_cases h2 : B
  exact g h1 h2
  exact g1 h1 h2
  exact g2 h1 h2
  exact g3 h1 h2

/-! ### R20. `exact absurd ⟨h1, h2⟩ (hno a)` · closes any goal: `h1`, `h2` contradict `hno` -/
example {α : Type} (A B : α → Prop) (a : α) (G : Prop) (hno : ∀ x, ¬ (A x ∧ B x)) (h1 : A a)
    (h2 : B a) : G := by
  exact absurd ⟨h1, h2⟩ (hno a)

/-! ### R21. `simp [h1, h2]` · decides every `if` whose condition is settled by `h1`, `h2`, then finishes -/
example (A B : Prop) [Decidable A] [Decidable B] (k : ℕ) (h1 : A) (h2 : ¬B) :
    (if A ∨ B then k else 0) = k + if B then k else 0 := by
  simp [h1, h2]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A passive signal only carries its input value: R1; R2 and R4 in each case
`x` and `y` do not depend on the index `n`, so `∀ y` is part of the statement here.
Three list facts, needed only here: `List.eq_of_mem_replicate` says that an element of
`List.replicate n x` (the list of `n` copies of `x`) equals `x`; `List.mem_append` turns membership in
`l₁ ++ l₂` into `∨`; `rcases hy with hy | hy` makes one goal for each side of that `∨`. -/
example (x : ℤ) {n : ℕ} (s : Sig n) (hs : Passive s) : ∀ y ∈ val x s, y = x := by
  induction s with
  | inp n =>
    intro y hy
    exact List.eq_of_mem_replicate hy
  | delay s ih => exact ih hs
  | gain c s ih => exact hs.elim
  | join s t ihs iht =>
    intro y hy
    simp only [val, List.mem_append] at hy
    rcases hy with hy | hy
    · exact ihs hs.1 y hy
    · exact iht hs.2 y hy

/-! ### W2. An amplifier breaks W1: R12, R13, R14 -/
example : ¬ ∀ (s : Sig 1), ∀ y ∈ val 5 s, y = 5 := by
  intro h
  have h1 := h (.gain 2 (.inp 1)) 10
  simp [val] at h1

/-! ### W3. `S - T + T = S` is false for bags, because `-` stops at zero copies: R12, R13, R15 -/
example : ¬ ∀ S T : Multiset ℕ, S - T + T = S := by
  intro h
  have h1 := h {1} {1, 2}
  exact absurd h1 (by decide)

/-! ### W4. A WHERE goes through EXCEPT ALL: R16, R17, then one `by_cases` and R21
`Multiset.count_sub` is the EXCEPT ALL version of `Multiset.count_add`. -/
example (p : ℕ → Prop) [DecidablePred p] (S T : Multiset ℕ) :
    (S - T).filter p = S.filter p - T.filter p := by
  ext a
  simp only [Multiset.count_sub, Multiset.count_filter]
  by_cases h1 : p a
  all_goals simp [h1]

end M240Guide
