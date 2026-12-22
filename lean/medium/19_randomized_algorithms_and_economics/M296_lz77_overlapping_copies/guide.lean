/- Guide for M296 (LZ77 back-references may overlap).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide has its own objects, NOT the exercise's: a bank account (`Op`, `act`, `balance`) for folds that
can fail, and two lists that grow by looking at themselves (`grow`, `blink`).
Part W: worked combinations on those objects.
Assumed: Lean basics up to E033, and the decoder from E160.
-/
import Mathlib

namespace M296Guide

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

/-- `n` rounds; each appends the current length of the list. -/
def grow (xs : List ℕ) : ℕ → List ℕ
  | 0 => xs
  | n + 1 => grow (xs ++ [xs.length]) n

/-- `n` rounds; each appends the negation of the last element. -/
def blink (xs : List Bool) : ℕ → List Bool
  | 0 => xs
  | n + 1 => blink (xs ++ [!xs.getD (xs.length - 1) false]) n

/-! # Part R · Reference entries -/

/-! ## Running the tokens -/

/-! ### R1. `rw [d]` for a definition `d` · goal: `d` applied to its arguments → its body
For a definition by cases, the case that matches the argument is used. -/
example (ops : List Op) (P : Option ℕ → Prop) (h : P (List.foldlM act 0 ops)) :
    P (balance ops) := by
  rw [balance]
  exact h

example (xs : List ℕ) (n : ℕ) (P : List ℕ → Prop) (h : P (grow (xs ++ [xs.length]) n)) :
    P (grow xs (n + 1)) := by
  rw [grow]
  exact h

/-! ### R2. `List.foldlM_cons`, then `Option.bind_eq_bind` · goal: the first element leaves the list -/
example {α β : Type} (f : β → α → Option β) (b : β) (a : α) (l : List α) (P : Option β → Prop)
    (h : P ((f b a).bind fun c => List.foldlM f c l)) : P (List.foldlM f b (a :: l)) := by
  rw [List.foldlM_cons, Option.bind_eq_bind]
  exact h

/-! ### R3. `Option.bind_some` · goal: `(some a).bind g` → `g a` (go on with the value) -/
example {α β : Type} (a : α) (g : α → Option β) (P : Option β → Prop) (h : P (g a)) :
    P ((some a).bind g) := by
  rw [Option.bind_some]
  exact h

/-! ### R4. `if_pos (by simp)` · goal: `if c then x else y` → `x`, when `simp` proves `c` -/
example {α : Type} (l : List ℕ) (m : ℕ) (x y : α) (P : α → Prop) (h : P x) :
    P (if 1 ≤ (l ++ [m]).length then x else y) := by
  rw [if_pos (by simp)]
  exact h

/-! ### R5. `List.foldlM_nil` · goal: a fold over no elements → `pure b`, which is `some b` in `Option` -/
example {α β : Type} (f : β → α → Option β) (b : β) (P : Option β → Prop) (h : P (pure b)) :
    P (List.foldlM f b []) := by
  rw [List.foldlM_nil]
  exact h

/-! ### R6. `exact congrArg some h` · closes `some x = some y` from `h : x = y`
`pure x` on the left is accepted too, and so are `x`, `y` that only compute to the two sides of `h`. -/
example {α : Type} (x y : α) (h : x = y) : (pure x : Option α) = some y := by
  exact congrArg some h

/-! ## Induction with a growing argument -/

/-! ### R7. `induction n` on a goal `∀ k, …` · goal list: two goals; the hypothesis holds for every `k`
Lean's own names end in `✝` and cannot be typed. `case succ n ih => …` names them for one goal;
`induction n with | zero => … | succ n ih => …` names them all at once. -/
example (Q : ℕ → ℕ → Prop) (h0 : ∀ k, Q 0 k) (hs : ∀ n, (∀ k, Q n k) → ∀ k, Q (n + 1) k) (n : ℕ) :
    ∀ k, Q n k := by
  induction n
  case zero => exact h0
  case succ n ih =>
    intro k
    exact hs n ih k

/-! ### R8. `rw [ih]` with `ih : ∀ k, …` · goal: Lean finds the `k` for which the left side occurs -/
example {α : Type} (f g : ℕ → α) (ih : ∀ k, f k = g k) (k : ℕ) (P : α → Prop) (h : P (g (k + 1))) :
    P (f (k + 1)) := by
  rw [ih]
  exact h

/-! ### R9. `have h1 : xs.getD i d = c := by simp` · context gains the value of one read
`simp` computes the length and the position in the list. -/
example {α : Type} (xs : List α) (c d : α) (G : Prop)
    (g : (xs ++ [c]).getD ((xs ++ [c]).length - 1) d = c → G) : G := by
  have h1 : (xs ++ [c]).getD ((xs ++ [c]).length - 1) d = c := by simp
  exact g h1

/-! ### R10. `← List.replicate_succ'` · goal: `n` copies of `x` and one more behind → `n + 1` copies -/
example {α : Type} (n : ℕ) (x : α) (P : List α → Prop) (h : P (List.replicate (n + 1) x)) :
    P (List.replicate n x ++ [x]) := by
  rw [← List.replicate_succ']
  exact h

/-! ### R11. `have e : m = n := by omega`, then `rw [e]` · goal: a length → an equal length -/
example (m n : ℕ) (P : ℕ → Prop) (h : P (n + (m + 1))) : P (m + n + 1) := by
  have e : m + n + 1 = n + (m + 1) := by omega
  rw [e]
  exact h

/-! ## Two rounds at a time -/

/-! ### R12. `Nat.mul_succ` · goal: `m * (k + 1)` → `m * k + m` -/
example (k : ℕ) (P : ℕ → Prop) (h : P (3 * k + 3)) : P (3 * (k + 1)) := by
  rw [Nat.mul_succ]
  exact h

/-! ### R13. `have e : … = … := by simp`, then `rw [e]` · goal: the same list, grouped differently -/
example {α : Type} (xs : List α) (x y z : α) (P : List α → Prop) (h : P (xs ++ [x, y, z])) :
    P (xs ++ [x] ++ [y] ++ [z]) := by
  have e : xs ++ [x] ++ [y] ++ [z] = xs ++ [x, y, z] := by simp
  rw [e]
  exact h

/-! ### R14. `List.replicate_succ`, then `List.flatten_cons` · goal: the first block comes out in front
`(n := k)` says which `replicate` to rewrite. -/
example {α : Type} (k : ℕ) (l : List α) (P : List α → Prop)
    (h : P (l ++ (List.replicate k l).flatten)) : P (List.replicate (k + 1) l).flatten := by
  rw [List.replicate_succ (n := k)]
  rw [List.flatten_cons]
  exact h

/-! ### R15. `List.append_assoc` · goal: `xs ++ ys ++ zs` → `xs ++ (ys ++ zs)` -/
example {α : Type} (xs ys zs : List α) (P : List α → Prop) (h : P (xs ++ (ys ++ zs))) :
    P (xs ++ ys ++ zs) := by
  rw [List.append_assoc]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A run that succeeds, with variables: R1; R2, R1, R3; R2, R1, R4, R3; R5; R6
The condition is about numbers only, so `omega` proves it in place of `simp`. -/
example (m n : ℕ) : balance [.put (m + n), .take n] = some m := by
  have h : 0 + (m + n) - n = m := by omega
  rw [balance]
  rw [List.foldlM_cons, Option.bind_eq_bind, act, Option.bind_some]
  rw [List.foldlM_cons, Option.bind_eq_bind, act, if_pos (by omega), Option.bind_some]
  rw [List.foldlM_nil]
  exact congrArg some h

/-! ### W2. A growing argument: R7; R1, R8, R11
`List.range k` is `[0, 1, …, k - 1]`. The claim is about every starting length `k`, so `ih` can be used
at `k + 1`. First the successor case on its own, then the induction that uses it. -/
theorem grow_step (n : ℕ) (ih : ∀ k, grow (List.range k) n = List.range (k + n)) (k : ℕ) :
    grow (List.range k) (n + 1) = List.range (k + (n + 1)) := by
  rw [grow, List.length_range]
  rw [← List.range_succ]
  rw [ih]
  have e : k + 1 + n = k + (n + 1) := by omega
  rw [e]

theorem grow_range (n : ℕ) : ∀ k, grow (List.range k) n = List.range (k + n) := by
  induction n with
  | zero =>
    intro k
    rfl
  | succ n ih => exact grow_step n ih

/-! The start `[]` is the case `k = 0`: `[]` and `List.range 0` compute to the same list. -/
example (n : ℕ) : grow [] n = List.range n := by
  have h := grow_range n 0
  rw [Nat.zero_add] at h
  exact h

/-! ### W3. Two rounds per induction step: R7; R9, R9; R12; R1; R8; R14
The list before the last element is arbitrary, so `ih` can be used at a longer one.
Again the successor case comes first. -/
theorem blink_step (k : ℕ) (ih : ∀ xs, blink (xs ++ [true]) (2 * k) =
    xs ++ [true] ++ (List.replicate k [false, true]).flatten) (xs : List Bool) :
    blink (xs ++ [true]) (2 * (k + 1)) =
      xs ++ [true] ++ (List.replicate (k + 1) [false, true]).flatten := by
  have h1 : (xs ++ [true]).getD ((xs ++ [true]).length - 1) false = true := by simp
  have h2 : (xs ++ [true] ++ [false]).getD ((xs ++ [true] ++ [false]).length - 1) false = false := by simp
  rw [Nat.mul_succ]
  rw [blink, h1, Bool.not_true, blink, h2, Bool.not_false]
  rw [ih]
  rw [List.replicate_succ, List.flatten_cons]
  simp

example (k : ℕ) : ∀ xs, blink (xs ++ [true]) (2 * k) =
    xs ++ [true] ++ (List.replicate k [false, true]).flatten := by
  induction k with
  | zero =>
    intro xs
    simp [blink]
  | succ k ih => exact blink_step k ih

end M296Guide
