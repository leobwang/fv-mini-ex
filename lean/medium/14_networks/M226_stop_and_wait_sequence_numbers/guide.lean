/- Guide for M226 (Stop-and-wait with sequence numbers survives any channel).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries that need a concrete step relation use a toy: a lift that logs the floors it stops at.
Part W: worked combinations on that toy (NOT the exercise's protocol).
Assumed: Lean basics.
-/
import Mathlib

namespace M226Guide

/-- Toy state: the lift's current floor, and the log of the floors where it stopped. -/
structure Lift where
  floor : ℕ
  log : List ℕ

/-- Toy relation, in a building with top floor `top`. `stop`: below the top, log the current floor.
`climb`: read any entry `k` of the log, and go up one floor if `k` is the current floor. -/
inductive Move (top : ℕ) (e : Lift) : Lift → Prop
  | stop (h : e.floor < top) : Move top e { e with log := e.floor :: e.log }
  | climb (k : ℕ) (h : k ∈ e.log) :
      Move top e { e with floor := if k = e.floor then e.floor + 1 else e.floor }

/-- What we want: the lift never goes above the top floor. -/
def Below (top : ℕ) (e : Lift) : Prop := e.floor ≤ top

/-- The inductive invariant: also, every logged floor is strictly below the top. -/
def LiftInv (top : ℕ) (e : Lift) : Prop := (∀ k ∈ e.log, k < top) ∧ Below top e

/-! # Part R · Reference entries -/

/-! ## A counterexample to "this property is preserved" -/

/-! ### R1. `refine ⟨a, _, ?_, hs, ?_⟩` · goal: `∃ x y, …` → one goal per `?_`
`a` is the first witness. The `_` is the second one, and Lean reads it off `hs : S a b`. -/
example {α : Type} (Q R : α → Prop) (S : α → α → Prop) (a b : α) (hq : Q a) (hs : S a b)
    (hr : R b) : ∃ x y, Q x ∧ S x y ∧ R y := by
  refine ⟨a, _, ?_, hs, ?_⟩
  · exact hq
  · exact hr

/-! ### R2. A constructor is a proof: `Move.climb k ?_` · goal: a step → the step's guard
The relation's parameters (`top` and the old state `e`) are implicit, so you do not write them. -/
example (top k : ℕ) (e : Lift) (h : k ∈ e.log) :
    Move top e { e with floor := if k = e.floor then e.floor + 1 else e.floor } := by
  refine Move.climb k ?_
  exact h

/-! ### R3. `simp [D]` · closes a goal about a state literal: unfolds `D`, then computes -/
example : Below 5 ⟨3, [1, 2]⟩ := by
  simp [Below]

/-! ## Taking a step apart -/

/-! ### R4. `obtain ⟨ha, hb⟩ := h` · context: `h : A ∧ B` → `ha : A`, `hb : B`
It also works when `h` is stated with a definition that unfolds to an `∧`. -/
example (top : ℕ) (e : Lift) (P : Prop) (g : (∀ k ∈ e.log, k < top) → Below top e → P)
    (h : LiftInv top e) : P := by
  obtain ⟨hl, hb⟩ := h
  exact g hl hb

/-! ### R5. `cases hst with | …` · goal → one goal per action that can make the step
In each goal the new state is replaced by that action's result. -/
example (top : ℕ) (e e' : Lift) (Q : Lift → Prop) (hst : Move top e e')
    (h1 : Q { e with log := e.floor :: e.log })
    (h2 : ∀ k, Q { e with floor := if k = e.floor then e.floor + 1 else e.floor }) : Q e' := by
  cases hst
  case stop h => exact h1
  case climb k h => exact h2 k

/-! ### R6. `simp only [D₁, D₂]` · goal: unfolds the definitions and evaluates the fields of a literal
`{ floor := a, log := l }.floor` becomes `a`. -/
example (top k : ℕ) (e : Lift) (h : (∀ j ∈ k :: e.log, j < top) ∧ e.floor ≤ top) :
    LiftInv top { e with log := k :: e.log } := by
  simp only [LiftInv, Below]
  exact h

/-! ## Facts about every element of a list -/

/-! ### R7. `intro x hx` · goal `∀ x ∈ l, Q x` → `Q x`; context gains `x` and `hx : x ∈ l` -/
example {β : Type} (l : List β) (Q : β → Prop) (h : ∀ x ∈ l, Q x) : ∀ x ∈ l, Q x := by
  intro x hx
  exact h x hx

/-! ### R8. `List.mem_cons` · context: `x ∈ a :: l` → `x = a ∨ x ∈ l` -/
example {β : Type} (a x : β) (l : List β) (G : Prop) (g : x = a ∨ x ∈ l → G) (hx : x ∈ a :: l) :
    G := by
  simp only [List.mem_cons] at hx
  exact g hx

/-! ### R9. `rcases hx with rfl | hx` · goal → two goals; in the first, `x = a` is used up
`rfl` replaces one side of the equation by the other everywhere, so one of the names disappears. -/
example {β : Type} (a x : β) (l : List β) (Q : β → Prop) (h1 : Q x) (h2 : x ∈ l → Q x)
    (hx : x = a ∨ x ∈ l) : Q x := by
  rcases hx with rfl | hx
  · exact h1
  · exact h2 hx

/-! ### R10. `obtain ⟨h1, h2⟩ : T := h x hx` · context gains the facts about one element
Writing the type `T` yourself lets you state it with `a` and `b` where Lean would keep the pair
projections `(a, b).1` and `(a, b).2`. The two forms are equal by computation, so Lean accepts it.
For an element that is a variable `x`, there is nothing to tidy up: leave out `: T`. -/
example (l : List (ℕ × ℕ)) (n a b : ℕ) (G : Prop) (g : a ≤ n → b = a + 1 → G)
    (h : ∀ x ∈ l, x.1 ≤ n ∧ x.2 = x.1 + 1) (hx : (a, b) ∈ l) : G := by
  obtain ⟨h1, h2⟩ : a ≤ n ∧ b = a + 1 := h (a, b) hx
  exact g h1 h2

/-! ### R11. `exact ⟨h1, h2⟩` · closes an `∧`, also when the goal still shows `(a, b).1` -/
example (a b n : ℕ) (h1 : a ≤ n) (h2 : b = a + 1) : (a, b).1 ≤ n ∧ (a, b).2 = (a, b).1 + 1 := by
  exact ⟨h1, h2⟩

/-! A part can also be a term such as `le_rfl : n ≤ n`, or a tactic proof written in place, `by omega`. -/
example (a b n : ℕ) (h2 : b = a + 1) : (n, b).1 ≤ n ∧ b = a + 1 := by
  exact ⟨le_rfl, h2⟩

example (a b n : ℕ) (h1 : a ≤ n) (h2 : b = a + 1) : a ≤ n + 1 ∧ b = a + 1 := by
  exact ⟨by omega, h2⟩

/-! ## An `if` in the new state -/

/-! ### R12. `split_ifs with hj` · goal → two goals, one per branch
Every `if` with the same condition is resolved at once. -/
example {β : Type} (j n : ℕ) (a b : β) (P Q : β → Prop) (h1 : P a ∧ Q a) (h2 : P b ∧ Q b) :
    P (if j = n then a else b) ∧ Q (if j = n then a else b) := by
  split_ifs with hj
  · exact h1
  · exact h2

/-! ### R13. `subst hj` · context: uses up `hj : j = t` and replaces the variable `j` by `t` everywhere -/
example {β : Type} (l : List β) (j : ℕ) (Q : ℕ → Prop) (h : Q j) (hj : j = l.length) :
    Q l.length := by
  subst hj
  exact h

/-! ## Prefixes -/

/-! ### R14. `List.prefix_iff_eq_take` · goal and context: `l₁ <+: l₂` → `l₁ = List.take l₁.length l₂` -/
example {β : Type} (l₁ l₂ l : List β) (g : l₁ = List.take l₁.length l → l₂ = List.take l₂.length l)
    (hp : l₁ <+: l) : l₂ <+: l := by
  rw [List.prefix_iff_eq_take] at hp ⊢
  exact g hp

/-! ### R15. `List.length_append`, `List.length_singleton` · goal: `(l ++ [a]).length` → `l.length + 1` -/
example {β : Type} (l : List β) (a : β) (P : ℕ → Prop) (h : P (l.length + 1)) :
    P (l ++ [a]).length := by
  rw [List.length_append]
  rw [List.length_singleton]
  exact h

/-! ### R16. `List.take_add_one` · goal: `take (n + 1)` → `take n`, then the element at `n` if there is one
`l[n]?` is an `Option`: `some a` if `n < l.length`, else `none`. `Option.toList` is `[a]` or `[]`. -/
example {β : Type} (l : List β) (n : ℕ) (P : List β → Prop)
    (h : P (List.take n l ++ l[n]?.toList)) : P (List.take (n + 1) l) := by
  rw [List.take_add_one]
  exact h

/-! ### R17. `rfl` · closes `l ++ [a] = l ++ (some a).toList`: both sides compute to the same list -/
example {β : Type} (l : List β) (a : β) : l ++ [a] = l ++ (some a).toList := by
  rfl

/-! ### R18. `omega` · closes linear arithmetic over `ℕ`; `l.length` counts as an unknown number
It uses the hypotheses that are `=`, `≤`, `<` or `¬` of these, and does not unfold your definitions. -/
example {β : Type} (l : List β) (j i : ℕ) (h1 : j ≤ i) (h2 : i ≤ l.length) (h3 : ¬j = l.length) :
    j < l.length := by
  omega

/-! ## Induction over a run -/

/-! ### R19. `induction hr with | refl => … | tail _ hst ih => …` · goal → two goals
`refl`: no steps, so prove `Q` of the start state. `tail`: a run to `b`, then one last step
`hst : S b c`; `ih : Q b` is the induction hypothesis. -/
example {α : Type} (S : α → α → Prop) (Q : α → Prop) (a x : α) (h0 : Q a)
    (hstep : ∀ y z, S y z → Q y → Q z) (hr : Relation.ReflTransGen S a x) : Q x := by
  induction hr
  case refl => exact h0
  case tail b c hrun hst ih => exact hstep b c hst ih

/-! ### R20. `h.2.2` · the last part of `h : A ∧ B ∧ C`; `h.1` is the first, `h.2.1` the second -/
example (A B C : Prop) (h : A ∧ B ∧ C) : C := by
  have hc := h.2.2
  exact hc

/-! # Part W · Worked combinations (the lift, not the exercise's protocol) -/

/-! ### W1. `Below` alone is not inductive: R1 with R2 inside, then R3 for each goal
At the top floor, a log that contains the top floor lets the lift climb through the roof. -/
example : ∃ e e' : Lift, Below 3 e ∧ Move 3 e e' ∧ ¬ Below 3 e' := by
  refine ⟨⟨3, [3]⟩, _, ?_, Move.climb 3 ?_, ?_⟩
  · simp [Below]
  · simp
  · simp [Below]

/-! ### W2. The action that adds to the log: R6, then R7, R8, R9 on the longer list -/
example (top : ℕ) (e : Lift) (hl : ∀ k ∈ e.log, k < top) (hb : e.floor ≤ top)
    (h : e.floor < top) : LiftInv top { e with log := e.floor :: e.log } := by
  simp only [LiftInv, Below]
  refine ⟨?_, hb⟩
  intro k hk
  simp only [List.mem_cons] at hk
  rcases hk with rfl | hk
  · exact h
  · exact hl k hk

/-! ### W3. The action with an `if`: get the fact about `k` first, then R6, R12, R18 -/
example (top k : ℕ) (e : Lift) (hl : ∀ k ∈ e.log, k < top) (hb : e.floor ≤ top) (h : k ∈ e.log) :
    LiftInv top { e with floor := if k = e.floor then e.floor + 1 else e.floor } := by
  have hlt := hl k h
  simp only [LiftInv, Below]
  split_ifs with hk
  · refine ⟨hl, ?_⟩
    omega
  · exact ⟨hl, hb⟩

/-! ### W4. From "one step keeps it" to "every reachable state has it": R19, then R20 -/
example (top : ℕ) (e : Lift) (step : ∀ a b, LiftInv top a → Move top a b → LiftInv top b)
    (hr : Relation.ReflTransGen (Move top) ⟨0, []⟩ e) : Below top e := by
  have hinv : LiftInv top e := by
    induction hr with
    | refl => simp [LiftInv, Below]
    | tail _ hst ih => exact step _ _ ih hst
  exact hinv.2

end M226Guide
