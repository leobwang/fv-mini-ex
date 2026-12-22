/- Guide for M232 (A NetKAT-style equational theory is sound).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a counter language).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace M232Guide

/-! # The toy: programs on one counter -/

/-- `both p q` runs `p` and `q` separately from the same start. -/
inductive Prog where
  | stay
  | add (k : ℕ)
  | both (p q : Prog)

/-- The set of values the counter can end with, from the start value `n`. -/
def ends : Prog → ℕ → Set ℕ
  | .stay, n => {n}
  | .add k, n => {n + k}
  | .both p q, n => ends p n ∪ ends q n

/-- The largest number that the program can add. -/
def top : Prog → ℕ
  | .stay => 0
  | .add k => k
  | .both p q => max (top p) (top q)

/-- Rewrite rules for programs. -/
inductive Same : Prog → Prog → Prop where
  | refl (p : Prog) : Same p p
  | symm {p q : Prog} (h : Same p q) : Same q p
  | trans {p q r : Prog} (h₁ : Same p q) (h₂ : Same q r) : Same p r
  | both_congr {p p' q q' : Prog} (h₁ : Same p p') (h₂ : Same q q') :
      Same (.both p q) (.both p' q')
  | once (p : Prog) : Same (.both p p) p
  | zero : Same (.add 0) .stay
  | swap {j k : ℕ} (h : j ≠ k) (p : Prog) :
      Same (.both (.add j) (.both (.add k) p)) (.both (.add k) (.both (.add j) p))

/-! # Part R · Reference entries -/

/-! ## Induction on a derivation -/

/-- A small inductive relation: `Up m n` when `n` is reached from `m` by steps of 2. -/
inductive Up : ℕ → ℕ → Prop where
  | here (n : ℕ) : Up n n
  | step {m n : ℕ} (h : Up m n) : Up m (n + 2)

/-! ### R1. `induction h` · goal → one goal per constructor of `h`; each smaller proof gives an `ih`
In the exercise write `induction h with`, then one line `| step h ih => …` per constructor: that form
lets you choose the names. -/
example (Q : ℕ → ℕ → Prop) (h0 : ∀ n, Q n n) (h2 : ∀ m n, Q m n → Q m (n + 2)) (m n : ℕ)
    (h : Up m n) : Q m n := by
  induction h
  · exact h0 _
  · rename_i ih
    exact h2 _ _ ih

/-! ### R2. `h.symm`, `h₁.trans h₂` · closes an equation: turn one around, or chain two -/
example {α : Type} (a b c : α) (h₁ : a = b) (h₂ : b = c) : c = a := by
  have h : a = c := h₁.trans h₂
  exact h.symm

/-! ## Evaluating both sides on one input -/

/-! ### R3. `funext x` · context gains `x`; goal: two equal functions → equal values at `x` -/
example {α β : Type} (g k : α → β) (h : ∀ x, g x = k x) : g = k := by
  funext x
  exact h x

/-! ### R4. `simp only [D]`, `D` defined by cases · goal: `D` of a known constructor → that case's body
`ends p` stays as it is, because `p` is a variable. -/
example (p : Prog) (k n : ℕ) (P : Set ℕ → Prop) (h : P ({n + k} ∪ ends p n)) :
    P (ends (.both (.add k) p) n) := by
  simp only [ends]
  exact h

/-! ### R5. `simp [D]` · goal: evaluates `D` as R4 does, and also uses Mathlib's simplification lemmas
Here `s ∪ s = s` is such a lemma, so nothing is left. -/
example (p : Prog) (n : ℕ) : ends (.both p p) n = ends p n := by
  simp [ends]

/-! ### R6. `rw [h]`, `h : g = g'` an equation of functions · goal: `g` → `g'`, also inside `⋃ x ∈ s, …` -/
example {α β : Type} (s : Set α) (g g' : α → Set β) (P : Set β → Prop) (h : g = g')
    (hP : P (⋃ x ∈ s, g' x)) : P (⋃ x ∈ s, g x) := by
  rw [h]
  exact hP

/-! ## Equality of sets, element by element -/

/-! ### R7. `ext x` · context gains `x`; goal: two equal sets → `x` is in one iff it is in the other -/
example {α : Type} (s t : Set α) (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  ext x
  exact h x

/-! ### R8. `simp only [Set.mem_iUnion, exists_prop, Set.mem_union]` · goal: `∈` → `∃`, `∧`, `∨` -/
example {α β : Type} (s : Set α) (t u : α → Set β) (x : β) (P : Prop → Prop)
    (h : P (∃ y, y ∈ s ∧ (x ∈ t y ∨ x ∈ u y))) : P (x ∈ ⋃ y ∈ s, (t y ∪ u y)) := by
  simp only [Set.mem_iUnion, exists_prop, Set.mem_union]
  exact h

/-! ### R9. `constructor` on `↔` · goal → two goals, one per direction -/
example (A B : Prop) (hab : A → B) (hba : B → A) : A ↔ B := by
  constructor
  · exact hab
  · exact hba

/-! ### R10. `rintro ⟨y, hy, hx⟩` · goal loses `∃ … →`; context gains the witness and its facts
Patterns nest: `⟨y, ⟨z, hz⟩, hx⟩`. -/
example {α : Type} (A B : α → Prop) (G : Prop) (h : ∀ y, A y → B y → G) :
    (∃ y, A y ∧ B y) → G := by
  rintro ⟨y, hy, hx⟩
  exact h y hy hx

/-! ### R11. `rintro (ha | hb)` · goal `A ∨ B → G` → two goals, one per alternative
Inside `⟨…⟩` no parentheses are needed: `⟨y, hy, ha | hb⟩`. -/
example (A B G : Prop) (h1 : A → G) (h2 : B → G) : A ∨ B → G := by
  rintro (ha | hb)
  · exact h1 ha
  · exact h2 hb

/-! ### R12. `refine ⟨y, hy, ?_⟩` · goal: `∃ … ∧ …` → what is left after the witness and first fact
With every part at hand write `exact ⟨y, hy, hx⟩`. -/
example {α : Type} (A B : α → Prop) (y : α) (hy : A y) (hx : B y) : ∃ z, A z ∧ B z := by
  refine ⟨y, hy, ?_⟩
  exact hx

/-! ### R13. `Or.inl ha`, `Or.inr hb` · proves `A ∨ B` from a proof of the left or of the right side -/
example (A B : Prop) (ha : A) : A ∨ B := by
  refine Or.inl ?_
  exact ha

/-! ## Rewriting with `∅` and one-element sets -/

/-! ### R14. `Set.biUnion_empty` · goal: a union over `∅` → `∅` -/
example {α β : Type} (t : α → Set β) (P : Set β → Prop) (h : P ∅) :
    P (⋃ x ∈ (∅ : Set α), t x) := by
  rw [Set.biUnion_empty]
  exact h

/-! ### R15. `Set.biUnion_singleton` · goal: a union over the one-element set `{a}` → its only member -/
example {α β : Type} (a : α) (s : α → Set β) (P : Set β → Prop) (h : P (s a)) :
    P (⋃ x ∈ ({a} : Set α), s x) := by
  rw [Set.biUnion_singleton]
  exact h

/-! ## Reading and writing fields -/

/-! ### R16. `Function.update_self` · goal: read the place just written → the value written
`Function.update g a b` is the function `g`, except that its value at `a` is `b`. -/
example {α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β) (P : β → Prop) (h : P b) :
    P (Function.update g a b a) := by
  rw [Function.update_self]
  exact h

/-! ### R17. `Function.update_of_ne hc` · goal: read ANOTHER place → the old value
`hc : c ≠ a`: the place read comes first, the place written second. -/
example {α β : Type} [DecidableEq α] (g : α → β) (a c : α) (b : β) (hc : c ≠ a) (P : β → Prop)
    (h : P (g c)) : P (Function.update g a b c) := by
  rw [Function.update_of_ne hc]
  exact h

/-! ### R18. `Function.update_comm hac` · goal: two writes to different places change order -/
example {α β : Type} [DecidableEq α] (g : α → β) (a c : α) (b d : β) (hac : a ≠ c)
    (P : (α → β) → Prop) (h : P (Function.update (Function.update g c d) a b)) :
    P (Function.update (Function.update g a b) c d) := by
  rw [Function.update_comm hac]
  exact h

/-! ## `if` -/

/-! ### R19. `if_pos hc`, `if_neg hd` · goal: an `if` with a known condition → one branch
For a condition `b = b` the proof is `rfl`: `rw [if_pos rfl]`. -/
example {α : Type} (c d : Prop) [Decidable c] [Decidable d] (hc : c) (hd : ¬d) (s t u : α)
    (P : α → α → Prop) (h : P s u) : P (if c then s else t) (if d then t else u) := by
  rw [if_pos hc]
  rw [if_neg hd]
  exact h

/-! ### R20. `split_ifs with hc` · goal → one goal per value of the condition; context gains it
Every `if` with that condition is resolved at once, also under `⋃`. -/
example {α : Type} (c : Prop) [Decidable c] (s t : α) (P : α → Prop) (h1 : c → P s)
    (h2 : ¬c → P t) : P (if c then s else t) := by
  split_ifs with hc
  · exact h1 hc
  · exact h2 hc

/-! ## Building a derivation from rules -/

/-! ### R21. `refine .trans rule ?_` · goal: `Same p r` → `Same q r`, when `rule : Same p q`
`_` lets Lean find an argument from the goal. `(by decide)` proves a condition on concrete numbers. -/
example (p r : Prog) (h : Same (.both (.add 2) (.both (.add 1) p)) r) :
    Same (.both (.add 1) (.both (.add 2) p)) r := by
  refine .trans (.swap (by decide) _) ?_
  exact h

/-! ### R22. A congruence rule · goal: the rule is used on ONE part, `.refl _` keeps the other -/
example (p r : Prog) (h : Same (.both p .stay) r) : Same (.both p (.add 0)) r := by
  refine .trans (.both_congr (.refl _) .zero) ?_
  exact h

/-! ### R23. `.symm rule` · goal: the rule is used from right to left -/
example (r : Prog) (h : Same (.add 0) r) : Same .stay r := by
  refine .trans (.symm .zero) ?_
  exact h

/-! ### R24. `unfold D` · goal: a defined name → its body -/
def twice : Prog := .both (.add 2) (.add 2)
example (r : Prog) (h : Same (.both (.add 2) (.add 2)) r) : Same twice r := by
  unfold twice
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Every rule keeps `top`: induction on the derivation, one short proof per rule -/
example (p q : Prog) (h : Same p q) : top p = top q := by
  induction h with
  | refl p => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | both_congr _ _ ih₁ ih₂ => simp only [top]; rw [ih₁, ih₂]
  | once p => simp only [top]; rw [max_self]
  | zero => rfl
  | swap _ p => simp only [top]; rw [max_left_comm]

/-! ### W2. Two sets with a union inside: R7, R8, R9, then R10–R13 in each direction -/
example (s : Set ℕ) (t : ℕ → Set ℕ) : (⋃ y ∈ s, (t y ∪ {y})) = (⋃ y ∈ s, ({y} ∪ t y)) := by
  ext x
  simp only [Set.mem_iUnion, exists_prop, Set.mem_union]
  constructor
  · rintro ⟨y, hy, hx | hx⟩
    · exact ⟨y, hy, Or.inr hx⟩
    · exact ⟨y, hy, Or.inl hx⟩
  · rintro ⟨y, hy, hx | hx⟩
    · exact ⟨y, hy, Or.inr hx⟩
    · exact ⟨y, hy, Or.inl hx⟩

/-! ### W3. A derivation of three steps: a rule, a rule two levels inside, a rule right to left
The goal says after each step what is still to be derived. -/
example : Same (.both (.add 1) (.both (.add 2) (.add 0)))
    (.both (.add 2) (.both (.add 1) (.both .stay .stay))) := by
  refine .trans (.swap (by decide) _) ?_
  refine .trans (.both_congr (.refl _) (.both_congr (.refl _) .zero)) ?_
  exact .both_congr (.refl _) (.both_congr (.refl _) (.symm (.once _)))

end M232Guide
