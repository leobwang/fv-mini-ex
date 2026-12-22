/- Guide for H147 (Conflict-serializable iff the precedence graph is acyclic).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `g` (or `g₁`, `g₂`) in an entry is only there to finish the example; it shows what the goal
became.
Part W: worked combinations on objects that are NOT the exercise's (other relations, sets and numbers).
Assumed: Lean basics (E001–E033) and the schedule model of E147.
-/
import Mathlib

namespace H147Guide

/-- Every `R`-step makes `size` smaller: a defined name whose body is `∀ x y, _ → _`. -/
def Shrinks {α : Type} (size : α → ℕ) (R : α → α → Prop) : Prop :=
  ∀ x y, R x y → size y < size x

open Classical in
/-- The finite set of all `x : α` with the property `p`. -/
noncomputable def sat {α : Type} [Fintype α] (p : α → Prop) : Finset α :=
  Finset.univ.filter (fun x => p x)

/-- Some number lies strictly between `a` and `b`: a defined name whose body is `∃ m, _ ∧ _`. -/
def Between (a b : ℕ) : Prop := ∃ m : ℕ, a < m ∧ m < b

/-- Each number `a` in the list is an arrow from `a` to `a + 1`: a predicate computed by recursion. -/
def Arrow : List ℕ → ℕ → ℕ → Prop
  | [], _, _ => False
  | a :: l, x, y => (a = x ∧ a + 1 = y) ∨ Arrow l x y

/-- A named function whose body is a sum. -/
def mix (u v : ℕ → ℕ) (x : ℕ) : ℕ := u x * 2 + v x

/-! # Part R · Reference entries -/

/-! ## Chains of steps: `Relation.TransGen r a b`, one or more `r`-steps from `a` to `b` -/

/-! ### R1. `induction hab with | single … | tail …` · goal → a chain of one step, one more step
`tail`: the chain reaches a point `b✝` (that part is the first `_`), then `hstep` goes on to `c✝`. The
goal at `b✝` is the induction hypothesis `ih`. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α) (g₁ : ∀ y, r a y → P y)
    (g₂ : ∀ y z, r y z → P y → P z) (hab : Relation.TransGen r a b) : P b := by
  induction hab with
  | single hstep => ?_
  | tail _ hstep ih => ?_
  · exact g₁ _ hstep
  · exact g₂ _ _ hstep ih

/-! ### R2. `have h₁ := h _ _ hxy` · context gains `h₁`, the conclusion of `h` for these arguments
`h` is stated with a defined name whose body is a `∀`. Lean reads `x` and `y` off `hxy`. -/
example {α : Type} (size : α → ℕ) (R : α → α → Prop) (x y : α) (G : Prop)
    (g : size y < size x → G) (h : Shrinks size R) (hxy : R x y) : G := by
  have h₁ := h _ _ hxy
  exact g h₁

/-! ### R3. `exact h₁.trans h₂` (lemma `lt_trans`) · closes `x < z` -/
example (x y z : ℕ) (h₁ : x < y) (h₂ : y < z) : x < z := by
  exact h₁.trans h₂

/-! ### R4. `Relation.TransGen.single h` · closes `TransGen r a b` with one step -/
example {α : Type} (r : α → α → Prop) (a b : α) (h : r a b) : Relation.TransGen r a b := by
  exact Relation.TransGen.single h

/-! ### R5. `h.tail hstep` (`Relation.TransGen.tail`) · closes `TransGen r a c`: one more step at the end -/
example {α : Type} (r : α → α → Prop) (a b c : α) (h : Relation.TransGen r a b) (hstep : r b c) :
    Relation.TransGen r a c := by
  exact h.tail hstep

/-! ### R6. `Relation.TransGen.head hstep h` · closes `TransGen r a c`: one more step at the front -/
example {α : Type} (r : α → α → Prop) (a b c : α) (hstep : r a b) (h : Relation.TransGen r b c) :
    Relation.TransGen r a c := by
  exact Relation.TransGen.head hstep h

/-! ## Finite sets: `Finset` -/

/-! ### R7. `simp only [D]`, then `simp only [Finset.mem_filter_univ]` · goal: membership → the property
`simp [D]` does both steps, and closes the goal if nothing is left to prove. -/
example {α : Type} [Fintype α] (p : α → Prop) (x : α) (g : p x) : x ∈ sat p := by
  simp only [sat]
  simp only [Finset.mem_filter_univ]
  exact g

/-! ### R8. `intro x hx` · goal: `s ⊆ t` → `x ∈ t`; context gains `x` and `hx : x ∈ s` -/
example {α : Type} (s t : Finset α) (g : ∀ x, x ∈ s → x ∈ t) : s ⊆ t := by
  intro x hx
  exact g x hx

/-! ### R9. `rw [hmem] at h ⊢`, with `hmem : ∀ x y, M x y ↔ N x y` · context and goal: `M _ _` → `N _ _`
`⊢` stands for the goal. In each place the first match fixes `x` and `y`, and only copies of `M` with those
same arguments change. The step fails if `h` or the goal has nothing to rewrite. -/
example {α : Type} (M N : α → α → Prop) (hmem : ∀ x y, M x y ↔ N x y) (a b c : α)
    (g : N a b → N a c) (h : M a b) : M a c := by
  rw [hmem] at h ⊢
  exact g h

/-! ### R10. `apply Finset.card_lt_card` · goal: `s.card < t.card` → `s ⊂ t` -/
example {α : Type} (s t : Finset α) (g : s ⊂ t) : s.card < t.card := by
  apply Finset.card_lt_card
  exact g

/-! ### R11. `rw [Finset.ssubset_iff_of_subset hsub]` · goal: `s ⊂ t` → an element of `t` outside `s` -/
example {α : Type} (s t : Finset α) (hsub : s ⊆ t) (g : ∃ x ∈ t, x ∉ s) : s ⊂ t := by
  rw [Finset.ssubset_iff_of_subset hsub]
  exact g

/-! ### R12. `refine ⟨a, ?_, ?_⟩` · goal: `∃ x ∈ t, Q x` → `a ∈ t` and `Q a` -/
example {α : Type} (t : Finset α) (Q : α → Prop) (a : α) (g₁ : a ∈ t) (g₂ : Q a) :
    ∃ x ∈ t, Q x := by
  refine ⟨a, ?_, ?_⟩
  · exact g₁
  · exact g₂

/-! ## Numbers `c * n + i` with `i < n` -/

/-! ### R13. `intro x y hxy` · goal: `Function.Injective f` → `x = y`; context gains `hxy : f x = f y` -/
example {α β : Type} (f : α → β) (g : ∀ x y, f x = f y → x = y) : Function.Injective f := by
  intro x y hxy
  exact g x y hxy

/-! ### R14. `simp only [D] at h` · context: a named function applied to an argument → its body
Without `at h` the step works on the goal. -/
example (u v : ℕ → ℕ) (x y : ℕ) (G : Prop) (g : u x * 2 + v x = y → G) (h : mix u v x = y) : G := by
  simp only [mix] at h
  exact g h

/-! ### R15. `have hm := congrArg (· % n) h` · context gains: the same function applied to both sides
`(· % n)` is short for `fun x => x % n`. -/
example (x y n : ℕ) (G : Prop) (g : x % n = y % n → G) (h : x = y) : G := by
  have hm := congrArg (· % n) h
  exact g hm

/-! ### R16. `simp only [Nat.mul_add_mod']` · `(c * n + i) % n = i % n` -/
example (c n i : ℕ) (P : ℕ → Prop) (g : P (i % n)) : P ((c * n + i) % n) := by
  simp only [Nat.mul_add_mod']
  exact g

/-! ### R17. `simp only [Nat.mod_eq_of_lt hi]` · `i < n → i % n = i` -/
example (n i : ℕ) (hi : i < n) (P : ℕ → Prop) (g : P i) : P (i % n) := by
  simp only [Nat.mod_eq_of_lt hi]
  exact g

/-! ### R18. `have hx := (Fintype.equivFin α x).isLt` · context gains: the number of `x` is below the size
`Fintype.equivFin α` numbers the elements of a finite type `α` from `0` to `Fintype.card α - 1`. -/
example {α : Type} [Fintype α] (x : α) (G : Prop)
    (g : (Fintype.equivFin α x : ℕ) < Fintype.card α → G) : G := by
  have hx := (Fintype.equivFin α x).isLt
  exact g hx

/-! ### R19. `apply (Fintype.equivFin α).injective`, then `apply Fin.ext` · goal: `x = y` → equal numbers
In one line, with `h` the equation of the numbers: `exact (Fintype.equivFin α).injective (Fin.ext h)`. -/
example {α : Type} [Fintype α] (x y : α)
    (h : (Fintype.equivFin α x : ℕ) = Fintype.equivFin α y) : x = y := by
  apply (Fintype.equivFin α).injective
  apply Fin.ext
  exact h

/-! ### R20. `nlinarith` · closes an inequality that needs a product of two hypotheses -/
example (x y z w : ℕ) (h : x < y) (hw : w < z) : x * z + w < y * z := by
  nlinarith

/-! ## The two directions -/

/-! ### R21. `rintro ⟨m, _, hm⟩ x hx` · goal: `Between a b → ∀ x, ¬ P x` → `False`; context gains the parts
The pattern looks through the defined name. `_` drops a part you do not need. `¬ P x` means
`P x → False`, so `hx` can be introduced too. -/
example (a b : ℕ) (P : ℕ → Prop) (g : ∀ m x, m < b → P x → False) : Between a b → ∀ x, ¬ P x := by
  rintro ⟨m, _, hm⟩ x hx
  exact g m x hm hx

/-! ### R22. `exact lt_irrefl _ h` · closes `False`: no number is smaller than itself -/
example (x : ℕ) (h : x < x) : False := by
  exact lt_irrefl _ h

/-! ### R23. `refine ⟨m, hm, ?_⟩` · goal: a defined name whose body is `∃ m, _ ∧ _` → its last part -/
example (a b m : ℕ) (hm : a < m) (g : m < b) : Between a b := by
  refine ⟨m, hm, ?_⟩
  exact g

/-! ## A concrete list -/

/-! ### R24. `rw [h]`, with `h : A ↔ B` · goal: `¬A` → `¬B` -/
example (A B : Prop) (h : A ↔ B) (g : ¬B) : ¬A := by
  rw [h]
  exact g

/-! ### R25. `intro h` · goal: `¬A` → `False`; context gains `h : A` -/
example (A : Prop) (g : A → False) : ¬A := by
  intro h
  exact g h

/-! ### R26. `simp [D]` · computes a recursive predicate on a concrete list, and closes the goal -/
example : Arrow [7, 3, 9] 3 4 := by
  simp [Arrow]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Every step adds 2, so a chain keeps the parity: R1, then R2 in each case -/
example {α : Type} (r : α → α → Prop) (f : α → ℕ) (h : ∀ x y, r x y → f y = f x + 2) (a b : α)
    (hab : Relation.TransGen r a b) : f b % 2 = f a % 2 := by
  induction hab with
  | single hstep =>
    have h₁ := h _ _ hstep
    omega
  | tail _ hstep ih =>
    have h₁ := h _ _ hstep
    omega

/-! ### W2. Erasing a member makes a set smaller: R10 → R11 → R12 -/
example {α : Type} [DecidableEq α] (s : Finset α) (a : α) (ha : a ∈ s) :
    (s.erase a).card < s.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.erase_subset a s)]
  refine ⟨a, ?_, ?_⟩
  · exact ha
  · exact Finset.notMem_erase a s

/-! ### W3. The other half of `n * c + i`: divide both sides, and the remainders disappear (R15) -/
example (n c d i j : ℕ) (hi : i < n) (hj : j < n) (h : n * c + i = n * d + j) : c = d := by
  have hn : 0 < n := by omega
  have hq := congrArg (· / n) h
  simp only [Nat.mul_add_div hn] at hq
  simp only [Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj] at hq
  exact hq

/-! ### W4. A chain through a concrete list: compute each arrow, then join them (R26, R4, R6) -/
example : Relation.TransGen (Arrow [4, 8, 3]) 3 5 := by
  have h₁ : Arrow [4, 8, 3] 3 4 := by simp [Arrow]
  have h₂ : Arrow [4, 8, 3] 4 5 := by simp [Arrow]
  exact Relation.TransGen.head h₁ (Relation.TransGen.single h₂)

end H147Guide
