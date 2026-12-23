/- Guide for M394 (A* with a consistent heuristic is Dijkstra on reduced costs).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. `G` is a
goal that the step leaves alone. A hypothesis `h` or `k` is only there to finish the example.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

namespace M394Guide

/-- The guide's own recursion with three cases: the total rise along a list of heights. -/
def rise : List ℝ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: l => (b - a) + rise (b :: l)

/-- The guide's own function of two arguments, defined with `fun`. -/
def gap (f : ℕ → ℝ) : ℕ → ℕ → ℝ := fun a b => f b - f a

/-- The guide's own property with a hidden `∀`. -/
def Slow (f : ℕ → ℝ) : Prop := ∀ a b, f b ≤ f a + 1

/-! # Part R · Reference entries -/

/-! ## Induction along a list, and the last element -/

/-! ### R1. `induction l generalizing a with` · goal → a goal for `[]` and one for `b :: l`; `ih` has `∀ a`
The entry writes `=> ?_` so that both cases show up as goals. In the exercise, put the tactics right
after each `=>` instead. -/
example {α : Type} (P : α → List α → Prop) (h0 : ∀ a, P a [])
    (h1 : ∀ a b l, P b l → P a (b :: l)) (a : α) (l : List α) : P a l := by
  induction l generalizing a with | nil => ?_ | cons b l ih => ?_
  · exact h0 a
  · exact h1 a b l (ih b)

/-! ### R2. `simp only [rise]` · goal: a recursive function on a list of a known shape → its body -/
example (a b : ℝ) (l : List ℝ) (P : ℝ → Prop) (h : P (b - a + rise (b :: l))) :
    P (rise (a :: b :: l)) := by
  simp only [rise]
  exact h

example (a : ℝ) (P : ℝ → Prop) (h : P 0) : P (rise [a]) := by
  simp only [rise]
  exact h

/-! ### R3. `List.getLast_singleton` · goal: the last element of `[a]` → `a` -/
example {α : Type} (a : α) (P : α → Prop) (h : P a) : P ([a].getLast (List.cons_ne_nil a [])) := by
  simp only [List.getLast_singleton]
  exact h

/-! ### R4. `rw [ih b]` with `ih : ∀ a, …` · goal: the left side at `b` → the right side at `b` -/
example {α : Type} (s t : α → ℝ) (ih : ∀ a, s a = t a) (b : α) (P : ℝ → Prop) (h : P (t b)) :
    P (s b) := by
  rw [ih b]
  exact h

/-! ### R5. `List.getLast_cons` · goal: the last element of `a :: b :: l` → the last one of `b :: l` -/
example {α : Type} (a b : α) (l : List α) (P : α → Prop)
    (h : P ((b :: l).getLast (List.cons_ne_nil b l))) :
    P ((a :: b :: l).getLast (List.cons_ne_nil a (b :: l))) := by
  rw [List.getLast_cons (List.cons_ne_nil b l)]
  exact h

/-! ### R6. `simp only [gap]` · goal: a function defined with `fun` → its body with the arguments put in -/
example (f : ℕ → ℝ) (a b : ℕ) (P : ℝ → Prop) (h : P (f b - f a)) : P (gap f a b) := by
  simp only [gap]
  exact h

/-! ### R7. `ring` · closes an identity; `f a`, `f b` are unknowns to it -/
example (f : ℕ → ℝ) (a b : ℕ) (t : ℝ) : f b - f a + (t - f b) = t - f a := by
  ring

/-! ## Inequalities, for one move and for a whole list -/

/-! ### R8. `have hab := hf a b` · context gains a hidden `∀` at the values `a`, `b` -/
example (f : ℕ → ℝ) (hf : Slow f) (a b : ℕ) (G : Prop) (k : f b ≤ f a + 1 → G) : G := by
  have hab : f b ≤ f a + 1 := hf a b
  exact k hab

/-! ### R9. `linarith` · closes a linear inequality that follows from hypotheses -/
example (f : ℕ → ℝ) (a b : ℕ) (hab : f b ≤ f a + 1) : 0 ≤ 1 - f b + f a := by
  linarith

/-! ### R10. `refine ⟨hA, ?_⟩` · goal `A ∧ B` → goal `B`, when `hA` proves `A` -/
example (A B : Prop) (hA : A) (k : A → B) : A ∧ B := by
  refine ⟨hA, ?_⟩
  exact k hA

/-! ### R11. `cases l with` · goal → a goal for `[]` and one for `b :: l`, without a new `ih` -/
example {α : Type} (P : List α → Prop) (a : α) (h1 : P [a]) (h2 : ∀ b l, P (a :: b :: l))
    (l : List α) : P (a :: l) := by
  cases l with | nil => ?_ | cons b l => ?_
  · exact h1
  · exact h2 b l

/-! ### R12. `exact le_refl 0` · closes `0 ≤ t` when `t` is `0` by definition -/
example (a : ℝ) : 0 ≤ rise [a] := by
  exact le_refl 0

/-! ### R13. `add_nonneg` · closes `0 ≤ s + t` from `0 ≤ s` and `0 ≤ t` -/
example (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ s + t := by
  exact add_nonneg hs ht

/-! ## Using facts already proved -/

/-! ### R14. `have hb := hall.2 b` · context gains one case of the second half of `hall` -/
example (A G : Prop) (f : ℕ → ℝ) (hall : A ∧ ∀ a, 0 ≤ f a) (b : ℕ) (k : 0 ≤ f b → G) : G := by
  have hb := hall.2 b
  exact k hb

/-! ### R15. `rw [e₁, e₂] at hb` · context: `hb` is rewritten from left to right; goal unchanged -/
example (s t : ℕ → ℝ) (b d : ℕ) (e₁ : ∀ a, s a = t a + a) (e₂ : b = d) (G : Prop)
    (hb : 0 ≤ s b) (k : 0 ≤ t d + d → G) : G := by
  rw [e₁, e₂] at hb
  exact k hb

/-! The same without `at`: the goal changes. Each use of `e` serves one argument: first `a`, then `b`. -/
example (s t : ℕ → ℝ) (e : ∀ a, s a = t a + 1) (a b : ℕ) (P : ℝ → ℝ → Prop)
    (h : P (t a + 1) (t b + 1)) : P (s a) (s b) := by
  rw [e]
  rw [e]
  exact h

/-! ## An equivalence -/

/-! ### R16. `constructor` · goal `A ↔ B` → goals `A → B` and `B → A` -/
example (A B : Prop) (h₁ : A → B) (h₂ : B → A) : A ↔ B := by
  constructor
  · exact h₁
  · exact h₂

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Steps along a list add up to "last minus first": R1, R2, R3, R4, R5, R7
The hypothesis `ih` is needed at the second element `b`, not at `a`: hence `generalizing a`.
The `?_` leaves the second case as the next goal. -/
example (a : ℝ) (l : List ℝ) : rise (a :: l) = (a :: l).getLast (List.cons_ne_nil a l) - a := by
  induction l generalizing a with
  | nil => simp only [rise, List.getLast_singleton]; ring
  | cons b l ih => ?_
  simp only [rise]
  rw [ih b]
  rw [List.getLast_cons (List.cons_ne_nil b l)]
  ring

/-! ### W2. Two values move by the same amount, so their order stays: R15, R16, R9 -/
example (s t w : ℕ → ℝ) (e : ∀ a, s a = t a + w a) (a b : ℕ) (hw : w a = w b) :
    s a ≤ s b ↔ t a ≤ t b := by
  rw [e, e, hw]
  constructor
  · intro hle
    linarith
  · intro hle
    linarith

end M394Guide
