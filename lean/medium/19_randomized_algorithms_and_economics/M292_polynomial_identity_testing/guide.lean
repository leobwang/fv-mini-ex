/- Guide for M292 (Polynomial identity testing at a random point).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (one polynomial over ℚ, coin flips).
Assumed: Lean basics.
-/
import Mathlib

namespace M292Guide

/-! # Part R · Reference entries -/

/-! ## From two polynomials to one -/

/-! ### R1. `have hne : a - b ≠ 0 := sub_ne_zero.mpr h` · context gains `hne`; goal unchanged -/
example {α : Type} [AddGroup α] (a b : α) (h : a ≠ b) (G : Prop) (g : a - b ≠ 0 → G) : G := by
  have hne : a - b ≠ 0 := sub_ne_zero.mpr h
  exact g hne

/-! ## A subset, one element at a time -/

/-! ### R2. `intro a ha` on `S ⊆ T` · context gains `a` and `ha : a ∈ S`; goal → `a ∈ T` -/
example {α : Type} (S T : Finset α) (h : ∀ a ∈ S, a ∈ T) : S ⊆ T := by
  intro a ha
  exact h a ha

/-! ### R3. `rw [Finset.mem_filter] at ha` · context: `ha` → "in the base set, and satisfies `s`" -/
example {α : Type} (S : Finset α) (s : α → Prop) [DecidablePred s] (a : α) (G : Prop)
    (g : a ∈ S ∧ s a → G) (ha : a ∈ S.filter s) : G := by
  rw [Finset.mem_filter] at ha
  exact g ha

/-! ### R4. `rw [Multiset.mem_toFinset]` · goal: membership in `m.toFinset` → membership in `m` -/
example {α : Type} [DecidableEq α] (m : Multiset α) (a : α) (P : Prop → Prop) (h : P (a ∈ m)) :
    P (a ∈ m.toFinset) := by
  rw [Multiset.mem_toFinset]
  exact h

/-! ### R5. `rw [Polynomial.mem_roots hp]` · goal: `a ∈ p.roots` → `p.IsRoot a`; needs `hp : p ≠ 0` -/
example {F : Type} [Field F] (p : Polynomial F) (hp : p ≠ 0) (a : F) (P : Prop → Prop)
    (h : P (p.IsRoot a)) : P (a ∈ p.roots) := by
  rw [Polynomial.mem_roots hp]
  exact h

/-! ### R6. `rw [Polynomial.IsRoot.def]` · goal: `p.IsRoot a` → the equation `p.eval a = 0` -/
example {F : Type} [Field F] (p : Polynomial F) (a : F) (P : Prop → Prop) (h : P (p.eval a = 0)) :
    P (p.IsRoot a) := by
  rw [Polynomial.IsRoot.def]
  exact h

/-! ### R7. `rw [Polynomial.eval_sub]` · goal: value of a difference → difference of the values -/
example {F : Type} [Field F] (p q : Polynomial F) (a : F) (P : F → Prop)
    (h : P (p.eval a - q.eval a)) : P ((p - q).eval a) := by
  rw [Polynomial.eval_sub]
  exact h

/-! ### R8. `rw [sub_eq_zero]` · goal: `a - b = 0` → `a = b` -/
example {α : Type} [AddGroup α] (a b : α) (P : Prop → Prop) (h : P (a = b)) : P (a - b = 0) := by
  rw [sub_eq_zero]
  exact h

/-! ## Counting: a chain of inequalities -/

/-! ### R9. `calc` · closes the goal `a ≤ d` by a chain; every step has its own proof
Each `_` stands for the right-hand side of the line above. -/
example (a b c d : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) : a ≤ d := by
  calc a
    _ ≤ b := h1
    _ ≤ c := h2
    _ ≤ d := h3

/-! ### R10. `Finset.card_le_card` · goal: compare two sizes → a subset goal -/
example {α : Type} (S T : Finset α) (h : S ⊆ T) : S.card ≤ T.card := by
  apply Finset.card_le_card
  exact h

/-! ### R11. `Multiset.toFinset_card_le m` · closes: dropping repetitions does not add elements -/
example {α : Type} [DecidableEq α] (m : Multiset α) : m.toFinset.card ≤ m.card := by
  exact Multiset.toFinset_card_le m

/-! ### R12. `Polynomial.card_roots' p` · closes: at most `natDegree` roots, with multiplicity -/
example {F : Type} [Field F] (p : Polynomial F) : p.roots.card ≤ p.natDegree := by
  exact Polynomial.card_roots' p

/-! ### R13. `Polynomial.natDegree_sub_le p q` · closes: degree of a difference ≤ the larger degree -/
example {F : Type} [Field F] (p q : Polynomial F) :
    (p - q).natDegree ≤ max p.natDegree q.natDegree := by
  exact Polynomial.natDegree_sub_le p q

/-! ### R14. `max_le` · goal list: `max a b ≤ c` → two goals `a ≤ c` and `b ≤ c` -/
example (a b c : ℕ) (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  apply max_le
  exact ha
  exact hb

/-! ## From a probability to a count -/

/-! ### R15. `rw [PMF.toOuterMeasure_uniformOfFintype_apply]` · goal: uniform probability → `|A| / |α|` -/
example {α : Type} [Fintype α] [Nonempty α] (A : Set α) [Fintype A] (P : ENNReal → Prop)
    (h : P ((Fintype.card A : ENNReal) / (Fintype.card α : ENNReal))) :
    P ((PMF.uniformOfFintype α).toOuterMeasure A) := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  exact h

/-! ### R16. `rw [Fintype.card_subtype]` · goal: size of a set used as a type → size of a `Finset` -/
example {α : Type} [Fintype α] (s : α → Prop) [DecidablePred s] (P : ℕ → Prop)
    (h : P (Finset.univ.filter fun x => x ∈ {a | s a}).card) : P (Fintype.card {a | s a}) := by
  rw [Fintype.card_subtype]
  exact h

/-! ### R17. `simp only [Set.mem_setOf_eq]` · goal: `x ∈ {a | s a}` → `s x`, everywhere -/
example {α : Type} [Fintype α] (s : α → Prop) [DecidablePred s] (P : ℕ → Prop)
    (h : P (Finset.univ.filter fun x => s x).card) :
    P (Finset.univ.filter fun x => x ∈ {a | s a}).card := by
  simp only [Set.mem_setOf_eq]
  exact h

/-! ### R18. `gcongr` · goal: `≤` between two expressions of one shape → `≤` between the differing parts
Here both sides are "a cast number, divided by `c`"; only the numbers `m` and `n` differ. If `m ≤ n` is
already a hypothesis, `gcongr` finds it and closes the goal (second example). -/
example (m n k : ℕ) (c : ENNReal) (h1 : m ≤ k) (h2 : k ≤ n) :
    (m : ENNReal) / c ≤ (n : ENNReal) / c := by
  gcongr
  exact le_trans h1 h2

example (m n : ℕ) (c : ENNReal) (h : m ≤ n) : (m : ENNReal) / c ≤ (n : ENNReal) / c := by
  gcongr

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Membership in a root set, for one polynomial: R2, then R4, R5, R6 -/
example (p : Polynomial ℚ) (hp : p ≠ 0) (S : Finset ℚ) (hS : ∀ a ∈ S, p.eval a = 0) :
    S ⊆ p.roots.toFinset := by
  intro a ha
  rw [Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hp]
  rw [Polynomial.IsRoot.def]
  exact hS a ha

/-! ### W2. A chain of sizes: R9 with R10 and R11 -/
example (S : Finset ℕ) (m : Multiset ℕ) (k : ℕ) (hS : S ⊆ m.toFinset) (hm : m.card ≤ k) :
    S.card ≤ k := by
  calc S.card
    _ ≤ m.toFinset.card := Finset.card_le_card hS
    _ ≤ m.card := Multiset.toFinset_card_le m
    _ ≤ k := hm

/-! ### W3. The probability that two coin flips agree: R15 → R16 → R17 → R18, then a count -/
example (k : ℕ) (hk : 2 ≤ k) :
    (PMF.uniformOfFintype (Bool × Bool)).toOuterMeasure {x | x.1 = x.2} ≤
      (k : ENNReal) / (Fintype.card (Bool × Bool) : ENNReal) := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  rw [Fintype.card_subtype]
  simp only [Set.mem_setOf_eq]
  gcongr
  have hc : (Finset.univ.filter fun x : Bool × Bool => x.1 = x.2).card = 2 := by decide
  rw [hc]
  exact hk

end M292Guide
