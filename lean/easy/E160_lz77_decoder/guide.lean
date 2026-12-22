/- Guide for E160 (Running the LZ77 decoder).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Some examples run a small bank account (`Op`, `act`, `balance` below), NOT the exercise's decoder.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics up to E033, in particular `inductive`, `match` and `Option`.
-/
import Mathlib

namespace E160Guide

/-- An account operation: pay `n` in, or take `n` out. -/
inductive Op where
  | put (n : ℕ)
  | take (n : ℕ)

/-- One operation on the balance `bal`; `none` if there is not enough money to take out. -/
def act (bal : ℕ) : Op → Option ℕ
  | .put n => some (bal + n)
  | .take n => if n ≤ bal then some (bal - n) else none

/-- All operations in order, from balance 0; the first `none` ends the run. -/
def balance (ops : List Op) : Option ℕ := List.foldlM act 0 ops

/-! # Part R · Reference entries -/

/-! ## Proving an equation by computing -/

/-! ### R1. `rfl` · closes `a = b` when both sides compute to the same value
The second example has a variable `b`: that is fine as long as the computation never looks at it. -/
example : balance [.put 5, .take 2] = some 3 := by
  rfl

example (b : ℕ) : act b (.put 1) = some (b + 1) := by
  rfl

/-! ### R2. `decide` · closes a true decidable statement without variables, by evaluating its test
Here the test is equality on `Option ℕ`. -/
example : balance [.put 5, .take 7] = none := by
  decide

/-! ## Running a fold by hand -/

/-! ### R3. `rw [d]` for a definition `d` · goal: `d` applied to its arguments → its body
For a definition by cases, the case that matches the argument is used. -/
example (ops : List Op) (P : Option ℕ → Prop) (h : P (List.foldlM act 0 ops)) :
    P (balance ops) := by
  rw [balance]
  exact h

example (b n : ℕ) (P : Option ℕ → Prop) (h : P (if n ≤ b then some (b - n) else none)) :
    P (act b (.take n)) := by
  rw [act]
  exact h

/-! ### R4. `List.foldlM_cons`, then `Option.bind_eq_bind` · goal: the first element leaves the list
The first lemma gives a `do` block; the second writes that block with `Option.bind`. -/
example {α β : Type} (f : β → α → Option β) (b : β) (a : α) (l : List α) (P : Option β → Prop)
    (h : P ((f b a).bind fun c => List.foldlM f c l)) : P (List.foldlM f b (a :: l)) := by
  rw [List.foldlM_cons, Option.bind_eq_bind]
  exact h

/-! ### R5. `Option.bind_some` · goal: `(some a).bind g` → `g a` (go on with the value) -/
example {α β : Type} (a : α) (g : α → Option β) (P : Option β → Prop) (h : P (g a)) :
    P ((some a).bind g) := by
  rw [Option.bind_some]
  exact h

/-! ### R6. `Option.bind_none` · goal: `none.bind g` → `none` (the rest is skipped) -/
example {α β : Type} (g : α → Option β) (P : Option β → Prop) (h : P none) :
    P (none.bind g) := by
  rw [Option.bind_none]
  exact h

/-! ### R7. `if_pos hc`, `if_neg hc` · goal: `if c then x else y` → `x`, or → `y`
`hc` proves `c` for `if_pos` and `¬c` for `if_neg`. When `c` is concrete, write `(by decide)`. -/
example {α : Type} (c : Prop) [Decidable c] (hc : c) (x y : α) (P : α → Prop) (h : P x) :
    P (if c then x else y) := by
  rw [if_pos hc]
  exact h

example {α : Type} (c : Prop) [Decidable c] (hc : ¬c) (x y : α) (P : α → Prop) (h : P y) :
    P (if c then x else y) := by
  rw [if_neg hc]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- `n` rounds; each appends twice the last element, so later rounds read what earlier ones wrote. -/
def doubling (xs : List ℕ) : ℕ → List ℕ
  | 0 => xs
  | n + 1 => doubling (xs ++ [2 * xs.getLastD 0]) n

/-! ### W1. A list that grows by reading its own end: R1 runs all the rounds -/
example : doubling [3] 3 = [3, 6, 12, 24] := by
  rfl

/-! ### W2. A run that fails half-way, step by step: R3; R4, R3, R5; R4, R3, R7; R6
The last operation is never run. -/
example : balance [.put 5, .take 7, .put 9] = none := by
  rw [balance]
  rw [List.foldlM_cons, Option.bind_eq_bind, act, Option.bind_some]
  rw [List.foldlM_cons, Option.bind_eq_bind, act]
  rw [if_neg (by decide)]
  rw [Option.bind_none]

end E160Guide
