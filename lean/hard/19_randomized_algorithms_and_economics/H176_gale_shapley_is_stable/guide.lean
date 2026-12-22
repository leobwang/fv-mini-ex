/- Guide for H176 (Gale–Shapley ends in a stable perfect matching).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
For a step that changes the context, `G` is any goal and `g` finishes it.
Part W: worked combinations on objects that are NOT the exercise's (a shelf, a pair of counters).
Assumed: Lean basics.
-/
import Mathlib

namespace H176Guide

/-! # Objects of the examples -/

/-- A shelf with a number of items on it. -/
structure Shelf where
  items : ℕ

/-- One step: somebody takes `k` items, at least one and at most all of them. -/
inductive Take (s : Shelf) : Shelf → Prop
  | take (k : ℕ) (hle : k ≤ s.items) (hpos : 0 < k) : Take s { items := s.items - k }

/-- No step is possible from `s`. -/
def Closed (s : Shelf) : Prop := ∀ t, ¬ Take s t

/-- Is `x` allowed? `none` means that there is no limit. -/
def within (limit : Option ℕ) (x : ℕ) : Bool :=
  match limit with
  | none => true
  | some b => decide (x ≤ b)

/-- Two counters. -/
structure Two where
  a : ℕ
  b : ℕ

/-- One step: the counters change places, and the old `a` goes up by one. -/
inductive Hop (s : Two) : Two → Prop
  | hop : Hop s { a := s.b, b := s.a + 1 }

/-! # Part R · Reference entries -/

/-! ## One changed value, one changed pair -/

/-! ### R1. `rw [Function.update_apply]` · goal: the value of an updated function → an `if`
`Function.update f i b` is the function `f` with its value at `i` replaced by `b`. -/
example {α β : Type} [DecidableEq α] (f : α → β) (i j : α) (b : β) (P : β → Prop)
    (h : P (if j = i then b else f j)) : P (Function.update f i b j) := by
  rw [Function.update_apply]
  exact h

/-! The same in a hypothesis, inside a written-out record: `simp only [Function.update_apply] at h`. -/
example (f : ℕ → ℕ) (i j c : ℕ) (G : Prop) (h : (Shelf.mk (Function.update f i 5 j)).items = c)
    (g : (if j = i then 5 else f j) = c → G) : G := by
  simp only [Function.update_apply] at h
  exact g h

/-! ### R2. `split_ifs with hc` · goal list: one goal for each branch of the `if`, with its condition -/
example (c : Prop) [Decidable c] (x y : ℕ) (P : ℕ → Prop) (hx : P x) (hy : P y) :
    P (if c then x else y) := by
  split_ifs with hc
  · exact hx
  · exact hy

/-! The same for an `if` in a hypothesis: `split_ifs at h with hc`. -/
example (c : Prop) [Decidable c] (x y z : ℕ) (G : Prop) (h : (if c then x else y) = z)
    (g : c → x = z → G) (g' : ¬c → y = z → G) : G := by
  split_ifs at h with hc
  · exact g hc h
  · exact g' hc h

/-! ### R3. `subst h` · context: `h : x = y` disappears, and so does the variable `y` -/
example {α : Type} (Q : α → α → Prop) (x y : α) (h : x = y) (g : Q x x) : Q x y := by
  subst h
  exact g

/-! ### R4. `simp only [d, l₁, l₂]` · goal: opens the definition `d`, applies the lemmas `l₁`, `l₂`, nothing else
`true_and` is `(True ∧ A) = A`; an equation `i = i` counts as `True`. -/
def double (n : ℕ) : ℕ := n + n
example (i n : ℕ) (P : Prop → Prop) (h : P (n + n = 6)) : P (i = i ∧ double n = 6) := by
  simp only [double, true_and]
  exact h

/-! A false alternative disappears with `false_and`, `false_or`, and the hypothesis that refutes it. -/
example (i j : ℕ) (A B : Prop) (P : Prop → Prop) (hi : ¬i = j) (h : P B) : P (i = j ∧ A ∨ B) := by
  simp only [hi, false_and, false_or]
  exact h

/-! ### R5. `rw [← Equiv.symm_apply_eq]` · goal: `x = e k` → `e.symm x = k`
`e : α ≃ β` is a bijection, and `e.symm : β ≃ α` is its inverse. -/
example {α β : Type} (e : α ≃ β) (x : β) (k : α) (P : Prop → Prop) (h : P (e.symm x = k)) :
    P (x = e k) := by
  rw [← Equiv.symm_apply_eq]
  exact h

/-! ### R6. `rw [Fin.ext_iff]`, then `dsimp only` · goal: an equation in `Fin n` → an equation in `ℕ`
`dsimp only` computes `↑⟨k, hk⟩` to `k`. -/
example (n k : ℕ) (hk : k < n) (x : Fin n) (P : Prop → Prop) (h : P ((x : ℕ) = k)) :
    P (x = ⟨k, hk⟩) := by
  rw [Fin.ext_iff]
  dsimp only
  exact h

/-! ### R7. `omega` · closes linear goals over `ℕ` and `ℤ`, using the context; it splits `↔`, `∧`, `∨`, `¬` itself -/
example (a b : ℕ) : a ≤ b ↔ a = b ∨ a < b := by
  omega

/-! ## A step, and what it changes -/

/-! ### R8. `obtain ⟨h1, h2, h3⟩ := h` · context: a conjunction → its parts
It works on a defined Prop too: `obtain` opens the definition. For `∃ x, Q x ∧ R x` the first name is
the object. -/
example (A B C G : Prop) (h : A ∧ B ∧ C) (g : A → B → C → G) : G := by
  obtain ⟨h1, h2, h3⟩ := h
  exact g h1 h2 h3

example {α : Type} (Q R : α → Prop) (G : Prop) (h : ∃ x, Q x ∧ R x) (g : ∀ x, Q x → R x → G) : G := by
  obtain ⟨x, hq, hr⟩ := h
  exact g x hq hr

/-! ### R9. `cases h with | rule a h₁ h₂ => …` · context: the step's data; goal: the new state written out -/
example (Q : Shelf → Prop) (s t : Shelf) (h : Take s t)
    (g : ∀ k, k ≤ s.items → 0 < k → Q { items := s.items - k }) : Q t := by
  cases h with | take k hle hpos => ?_
  exact g k hle hpos

/-! ### R10. `generalize e = x at h ⊢` · context and goal: the term `e` → a new variable `x` -/
example (f : ℕ → ℕ) (a : ℕ) (P Q : ℕ → Prop) (h : Q (f (a + 1))) (g : ∀ x, Q x → P x) :
    P (f (a + 1)) := by
  generalize f (a + 1) = x at h ⊢
  exact g x h

/-! ### R11. `simp only [d, hv, decide_eq_true_eq] at h` · context: a `Bool` program → the Prop it tests
`hv` says which branch of the `match` is taken. -/
example (limit : Option ℕ) (x b : ℕ) (G : Prop) (hv : limit = some b) (h : within limit x = true)
    (g : x ≤ b → G) : G := by
  simp only [within, hv, decide_eq_true_eq] at h
  exact g h

/-! In the branch `none` the program returns `true`, so `¬ … = true` is absurd, and the goal is closed. -/
example (limit : Option ℕ) (x : ℕ) (G : Prop) (hv : limit = none) (h : ¬within limit x = true) : G := by
  simp only [within, hv, not_true_eq_false] at h

/-! ### R12. `cases h` for `h : some a = some b` · context: `a` and `b` become the same variable -/
example {α : Type} (Q : α → α → Prop) (a b : α) (h : some a = some b) (g : Q a a) : Q a b := by
  cases h
  exact g

/-! `none` is never `some b`: here `cases h` closes the goal. -/
example {α : Type} (b : α) (G : Prop) (h : none = some b) : G := by
  cases h

/-! ### R13. `exact absurd h h'` · closes any goal, from `h : A` and `h' : ¬A` -/
example (A G : Prop) (h : A) (h' : ¬A) : G := by
  exact absurd h h'

/-! ### R14. `h.mp`, `h.mpr` · use one direction of `h : A ↔ B` -/
example (A B : Prop) (h : A ↔ B) (hb : B) : A := by
  refine h.mpr ?_
  exact hb

example (A B G : Prop) (h : A ↔ B) (ha : A) (g : B → G) : G := by
  have hb := h.mp ha
  exact g hb

/-! To prove `A ∨ B`, give a proof of one side: `.inl ha` or `.inr hb`. -/
example (A B : Prop) (hb : B) : A ∨ B := by
  exact .inr hb

/-! ### R15. `rcases h with ⟨h1, h2⟩ | h3` · goal list: one goal for each side of an `∨` -/
example (A B C G : Prop) (h : A ∧ B ∨ C) (g : A → B → G) (g' : C → G) : G := by
  rcases h with ⟨h1, h2⟩ | h3
  · exact g h1 h2
  · exact g' h3

/-! ### R16. `refine ⟨w, ?_, ?_⟩` · goal: `∃ x, Q x ∧ R x` → the two claims about your witness `w` -/
example {α : Type} (Q R : α → Prop) (w : α) (hq : Q w) (hr : R w) : ∃ x, Q x ∧ R x := by
  refine ⟨w, ?_, ?_⟩
  · exact hq
  · exact hr

/-! `if_pos hc` proves that an `if` equals its first branch, when `hc` proves the condition. -/
example (c : Prop) [Decidable c] (x y : ℕ) (hc : c) : (if c then x else y) = x := by
  exact if_pos hc

/-! ## Chains of inequalities -/

/-! ### R17. `lt_trans`, `h.le`, `.trans`, `not_lt` · chains and negations of `<`, `≤` -/
example {α : Type} [LinearOrder α] (a b c : α) (h1 : a < b) (h2 : b < c) : a < c := by
  exact lt_trans h1 h2

example {α : Type} [LinearOrder α] (a b c : α) (h1 : a < b) (h2 : b ≤ c) : a ≤ c := by
  exact h1.le.trans h2

example {α : Type} [LinearOrder α] (a b : α) (G : Prop) (h : ¬a < b) (g : b ≤ a → G) : G := by
  have h1 := not_lt.mp h
  exact g h1

example {α : Type} [LinearOrder α] (a b : α) (h : b ≤ a) : ¬a < b := by
  exact not_lt.mpr h

/-! ### R18. `cases hv : e with | none => … | some b => …` · goal list: the two possible values of `e`
`hv` records which one it is; `e` is replaced in the goal. -/
example (f : ℕ → Option ℕ) (i : ℕ) (P : Option ℕ → Prop) (g₀ : f i = none → P none)
    (g : ∀ b, f i = some b → P (some b)) : P (f i) := by
  cases hv : f i with
  | none => ?_
  | some b => ?_
  · exact g₀ hv
  · exact g b hv

/-! ## Counting without numbers: the pigeonhole -/

/-! ### R19. `by_contra h` · context gains the negation of the goal; the goal becomes `False` -/
example (A : Prop) (g : ¬A → False) : A := by
  by_contra h
  exact g h

/-! ### R20. `choose g hg using h` · context: `∀ x, ∃ y, …` → a function `g` that picks such a `y` -/
example {α β : Type} (R : α → β → Prop) (G : Prop) (h : ∀ x, ∃ y, R x y)
    (k : ∀ g : α → β, (∀ x, R x (g x)) → G) : G := by
  choose g hg using h
  exact k g hg

/-! ### R21. `intro x y he` on `Function.Injective g` · goal: `x = y`, from `he : g x = g y` -/
example {α β : Type} (g : α → β) (k : ∀ x y, g x = g y → x = y) : Function.Injective g := by
  intro x y he
  exact k x y he

/-! ### R22. `rw [he] at h` · context: rewrites `h` instead of the goal -/
example {α : Type} (Q : α → Prop) (a b : α) (G : Prop) (he : a = b) (h : Q a) (g : Q b → G) : G := by
  rw [he] at h
  exact g h

/-! ### R23. `Finite.surjective_of_injective` · context gains: every `y` is some `g x`
For `g : α → α` on a finite type `α`, such as `Fin n`. -/
example {α : Type} [Finite α] (g : α → α) (hg : Function.Injective g) (y : α) (G : Prop)
    (k : ∀ x, g x = y → G) : G := by
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hg y
  exact k x hx

/-! ## Runs that have stopped -/

/-! ### R24. `push Not at h` · context: `¬∃ x, …` → `∀ x, …` with the negation moved inwards -/
example {α β : Type} (f : α → β) (b : β) (G : Prop) (h : ¬∃ x, f x = b) (g : (∀ x, f x ≠ b) → G) :
    G := by
  push Not at h
  exact g h

/-! ### R25. `exact hst _ (.rule a h₁ h₂)` · closes `False`: a step from a state that has none
The `_` is the state after the step; Lean reads it off the rule. -/
example (s : Shelf) (hst : Closed s) (hpos : 0 < s.items) : False := by
  exact hst _ (.take s.items (le_refl _) hpos)

/-! ### R26. `induction hr with | refl => … | tail _ hstep ih => …` · goal list: one goal per rule
`Relation.ReflTransGen r a b`: finitely many `r`-steps lead from `a` to `b`. Its rules are `refl` (zero
steps) and `tail` (a run to `b✝`, then one step `r b✝ c✝`). `ih` is the goal for `b✝`. -/
example {α : Type} (r : α → α → Prop) (Q : α → Prop) (a b : α) (g₀ : Q a)
    (g : ∀ x y, r x y → Q x → Q y) (hr : Relation.ReflTransGen r a b) : Q b := by
  induction hr with
  | refl => ?_
  | tail _ hstep ih => ?_
  · exact g₀
  · exact g _ _ hstep ih

/-! # Part W · Worked combinations -/

/-! ### W1. Who has the value `c` after one change? (R1, R2, R12) -/
example (f : Fin 4 → Option ℕ) (k j : Fin 4) (b c : ℕ) (h : Function.update f k (some b) j = some c) :
    j = k ∧ b = c ∨ j ≠ k ∧ f j = some c := by
  rw [Function.update_apply] at h
  split_ifs at h with hj
  · cases h
    exact .inl ⟨hj, rfl⟩
  · exact .inr ⟨hj, h⟩

/-! ### W2. A claim that a step does not keep, and the part that is missing (R8, R9, R26)
Start `{ a := 0, b := 0 }`, claim `s.a ≤ s.b`. After a step the claim reads `s.b ≤ s.a + 1`, and the old
claim says nothing about that. So this becomes a second part of the invariant, and both parts survive. -/
def Close (s : Two) : Prop := s.a ≤ s.b ∧ s.b ≤ s.a + 1

theorem close_hop (s t : Two) (h : Close s) (hstep : Hop s t) : Close t := by
  obtain ⟨h1, h2⟩ := h
  cases hstep with | hop => ?_
  refine ⟨?_, ?_⟩
  · exact h2
  · exact Nat.succ_le_succ h1

example (s : Two) (hr : Relation.ReflTransGen Hop { a := 0, b := 0 } s) : s.a ≤ s.b := by
  have hc : ∀ t, Relation.ReflTransGen Hop { a := 0, b := 0 } t → Close t := by
    intro t ht
    induction ht with
    | refl => simp [Close]
    | tail _ hstep ih => exact close_hop _ _ ih hstep
  exact (hc s hr).1

/-! ### W3. The pigeonhole as a chain (R20, R21, R22, R23)
Every `x` is worth some points `k`, and no two of them are worth the same. All values are used. -/
example (n : ℕ) (Worth : Fin n → Fin n → Prop) (hall : ∀ x, ∃ k, Worth x k)
    (hone : ∀ x y k, Worth x k → Worth y k → x = y) (k : Fin n) : ∃ x, Worth x k := by
  choose g hg using hall
  have hgi : Function.Injective g := by
    intro x y he
    have h1 := hg x
    rw [he] at h1
    exact hone x y (g y) h1 (hg y)
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hgi k
  have h1 := hg x
  rw [hx] at h1
  exact ⟨x, h1⟩

end H176Guide
