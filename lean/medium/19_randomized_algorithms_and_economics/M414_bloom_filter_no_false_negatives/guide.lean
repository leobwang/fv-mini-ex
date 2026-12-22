/- Guide for M414 (A Bloom filter has no false negatives).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (an alarm, a price table).
Assumed: Lean basics.
-/
import Mathlib

namespace M414Guide

/-! # Part R · Reference entries -/

/-! ## Induction on a list, with a start value that changes -/

/-! ### R1. `induction xs with` · goal → two goals (`nil`, `cons`); the `cons` goal gains `ih`
The goal keeps its `∀ b`, so `ih` holds for every `b`. `intro b` in each case comes afterwards.
The arms here are `?_`, so both goals stay open; in a proof you write tactics after `=>`. -/
example {α β : Type} (Q : List α → β → Prop) (xs : List α) (h0 : ∀ b, Q [] b)
    (h1 : ∀ x xs, (∀ b, Q xs b) → ∀ b, Q (x :: xs) b) : ∀ b, Q xs b := by
  induction xs with | nil => ?_ | cons x xs ih => ?_
  · intro b
    exact h0 b
  · intro b
    exact h1 x xs ih b

/-! ### R2. `rw [List.foldl_nil]` · goal: folding over `[]` → the start value -/
example {α β : Type} (f : β → α → β) (b : β) (P : β → Prop) (h : P b) : P (List.foldl f b []) := by
  rw [List.foldl_nil]
  exact h

/-! ### R3. `rw [List.foldl_cons]` · goal: folding over `x :: xs` → fold over `xs` from `f b x` -/
example {α β : Type} (f : β → α → β) (b : β) (x : α) (xs : List α) (P : β → Prop)
    (h : P (List.foldl f (f b x) xs)) : P (List.foldl f b (x :: xs)) := by
  rw [List.foldl_cons]
  exact h

/-! ### R4. `rw [ih]` with `ih : ∀ b, F b ↔ G b` · goal: `F` of any value → `G` of that value
`rw` accepts an `↔` like an equation, and finds the `b` that occurs in the goal. -/
example {α β : Type} (F G : β → Prop) (f : β → α → β) (b : β) (x : α) (P : Prop → Prop)
    (ih : ∀ b, F b ↔ G b) (h : P (G (f b x))) : P (F (f b x)) := by
  rw [ih]
  exact h

/-! ### R5. `rw [List.exists_mem_cons_iff]` · goal: `∃` over `a :: l` → `a` itself, or `∃` over `l` -/
example {α : Type} (p : α → Prop) (a : α) (l : List α) (P : Prop → Prop)
    (h : P (p a ∨ ∃ x ∈ l, p x)) : P (∃ x ∈ a :: l, p x) := by
  rw [List.exists_mem_cons_iff]
  exact h

/-! ## Reading a function after one write -/

/-! ### R6. `by_cases hq : q` · goal → two goals; the context gains `hq : q` or `hq : ¬q` -/
example (q G : Prop) (h1 : q → G) (h2 : ¬q → G) : G := by
  by_cases hq : q
  · exact h1 hq
  · exact h2 hq

/-! ### R7. `rw [Function.update_self]` · goal: the value at the written place → the new value
`Function.update f a v` is `f`, except that its value at `a` is `v`. -/
example {ι β : Type} [DecidableEq ι] (f : ι → β) (a : ι) (v : β) (P : β → Prop) (h : P v) :
    P (Function.update f a v a) := by
  rw [Function.update_self]
  exact h

/-! ### R8. `rw [Function.update_of_ne hne]` · goal: the value at another place → the old value
`hne : b ≠ a` has the place you read first. `Ne.symm` turns `a ≠ b` into `b ≠ a`. -/
example {ι β : Type} [DecidableEq ι] (f : ι → β) (a b : ι) (v : β) (P : β → Prop) (hab : ¬a = b)
    (h : P (f b)) : P (Function.update f a v b) := by
  rw [Function.update_of_ne (Ne.symm hab)]
  exact h

/-! ### R9. `simp`, `simp [hq]` · removes trivial parts of `∨` and `∃`; closes the `↔` if both sides agree
Trivial parts: `true = true`, `false = true`, `a = a`, `∃ x ∈ [], …`, and `q` when `hq : ¬q` is given. -/
example {α : Type} (A : Prop) (p : α → Prop) : A ↔ A ∨ ∃ x ∈ [], p x := by
  simp

example (A B : Prop) (a : ℕ) : (true = true ∨ A) ↔ B ∨ a = a ∨ A := by
  simp

example (q A B : Prop) (hq : ¬q) : (B ∨ A) ↔ B ∨ q ∨ A := by
  simp [hq]

example (A : Prop) (P : Prop → Prop) (h : P A) : P (false = true ∨ A) := by
  simp
  exact h

/-! ## Definitions, and the list of all indices -/

/-! ### R10. `unfold d` · goal: the defined name `d`, with its arguments, → its body -/
def bump (a : ℕ) (f : ℕ → ℕ) : ℕ → ℕ := Function.update f a 5
example (a b : ℕ) (f : ℕ → ℕ) (P : ℕ → Prop) (h : P (Function.update f a 5 b)) : P (bump a f b) := by
  unfold bump
  exact h

/-! ### R11. `simp only [List.mem_finRange, true_and]` · goal: `∃ i ∈ List.finRange k` → `∃ i`
`List.finRange k` is the list of all elements of `Fin k`, so `i ∈ List.finRange k` is always true. -/
example (k : ℕ) (p : Fin k → Prop) (P : Prop → Prop) (h : P (∃ i, p i)) :
    P (∃ i ∈ List.finRange k, p i) := by
  simp only [List.mem_finRange, true_and]
  exact h

/-! ### R12. `rw [or_assoc]` · goal: `(a ∨ b) ∨ c` → `a ∨ b ∨ c` -/
example (a b c : Prop) (P : Prop → Prop) (h : P (a ∨ b ∨ c)) : P ((a ∨ b) ∨ c) := by
  rw [or_assoc]
  exact h

/-! ## Boolean tests on a list -/

/-! ### R13. `rw [List.all_eq_true]`, `intro x hx` · goal: the test `all` → one element of the list -/
example {α : Type} (p : α → Bool) (l : List α) (h : ∀ x ∈ l, p x = true) : l.all p = true := by
  rw [List.all_eq_true]
  intro x hx
  exact h x hx

/-! ### R14. `exact ⟨a, ha, b, rfl⟩` · closes nested `∃`: value, proof, value, proof
`refine` with `?_` shows the last part, which is an equation with the same term on both sides. -/
example {α β γ : Type} (f : β → α → γ) (l : List α) (a : α) (b : β) (ha : a ∈ l) :
    ∃ x ∈ l, ∃ y, f y x = f b a := by
  refine ⟨a, ha, b, ?_⟩
  rfl

/-! ### R15. `rw [Bool.eq_iff_iff]` · goal: an equation of Booleans → an `↔` of propositions -/
example (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  rw [Bool.eq_iff_iff]
  exact h

/-! ### R16. `rw [List.any_eq_true]` · goal: the test `any` → `∃ x ∈ l` -/
example {α : Type} (p : α → Bool) (l : List α) (P : Prop → Prop) (h : P (∃ x ∈ l, p x = true)) :
    P (l.any p = true) := by
  rw [List.any_eq_true]
  exact h

/-! ### R17. `simp only [lemma]` · goal: rewrites under `∃ x` and `∀ x`, where `rw` fails
The second step: `x ∈ [a]` means `x = a` (`List.mem_singleton`), and `∃ x, x = a ∧ p x` means `p a`
(`exists_eq_left`). -/
example {α : Type} (F : α → Prop) (p : α → Prop) (l : List α) (P : Prop → Prop)
    (hF : ∀ a, F a ↔ ∃ x ∈ [a], p x) (h : P (∃ a ∈ l, p a)) : P (∃ a ∈ l, F a) := by
  simp only [hF]
  simp only [List.mem_singleton, exists_eq_left]
  exact h

/-! # Part W · Worked combinations -/

/-- An alarm that stays on once a reading is above 100. -/
def alarm (on : Bool) (n : ℕ) : Bool := on || decide (100 < n)

theorem alarm_iff (on : Bool) (n : ℕ) : alarm on n = true ↔ on = true ∨ 100 < n := by
  simp [alarm]

/-! ### W1. A fact about a fold, for every start value: R1, then R3, R4, `rw [alarm_iff]`, R5, R12
After `rw [or_assoc]` both sides are the same, so `rw` closes the goal by itself. -/
theorem foldl_alarm (xs : List ℕ) :
    ∀ on, xs.foldl alarm on = true ↔ on = true ∨ ∃ t ∈ xs, 100 < t := by
  induction xs with | nil => ?_ | cons n xs ih => ?_
  · intro on
    rw [List.foldl_nil]
    simp
  intro on
  rw [List.foldl_cons]
  rw [ih]
  rw [alarm_iff]
  rw [List.exists_mem_cons_iff]
  rw [or_assoc]

/-! ### W2. The same with the start value fixed to `false`: `ih` speaks about `false`, the goal about
`alarm false n`. `rw [ih]` fails here. The example finishes with W1 instead. -/
example (xs : List ℕ) : xs.foldl alarm false = true ↔ ∃ t ∈ xs, 100 < t := by
  induction xs with | nil => ?_ | cons n xs ih => ?_
  · simp
  rw [List.foldl_cons]
  rw [foldl_alarm]
  rw [alarm_iff]
  simp

/-! ### W3. One write to a price table, read at a place `b`: R6, then R7 or R8, then R9
The two cases as separate steps, then the whole proof. -/
example (price : ℕ → ℕ) (a b : ℕ) (hab : a = b) :
    0 < Function.update price a 5 b ↔ 0 < price b ∨ a = b := by
  rw [hab]
  rw [Function.update_self]
  simp

example (price : ℕ → ℕ) (a b : ℕ) (hab : ¬a = b) :
    0 < Function.update price a 5 b ↔ 0 < price b ∨ a = b := by
  rw [Function.update_of_ne (Ne.symm hab)]
  simp [hab]

example (price : ℕ → ℕ) (a b : ℕ) :
    0 < Function.update price a 5 b ↔ 0 < price b ∨ a = b := by
  by_cases hab : a = b
  · rw [hab, Function.update_self]
    simp
  · rw [Function.update_of_ne (Ne.symm hab)]
    simp [hab]

/-! ### W4. An equation between two Boolean tests: R15, R16 twice, then R17 twice -/
example {α : Type} (p : α → Bool) (xs : List α) : xs.any p = xs.any fun x => [x].any p := by
  rw [Bool.eq_iff_iff]
  rw [List.any_eq_true]
  rw [List.any_eq_true]
  simp only [List.any_eq_true]
  simp only [List.mem_singleton, exists_eq_left]

end M414Guide
