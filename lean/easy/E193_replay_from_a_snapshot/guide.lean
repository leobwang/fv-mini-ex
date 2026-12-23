/- Guide for E193 (Simulation as a pure function: restoring a snapshot and replaying).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a bank balance, list lengths).
Assumed: Lean basics.
-/

namespace E193Guide

/-- The balance of an account that starts at `b`, after the payments `xs`. -/
def balance (b : Int) (xs : List Int) : Int := xs.foldl (fun a x => a + x) b

/-! # Part R · Reference entries -/

/-! ## Folds -/

/-! ### R1. `unfold balance` · goal: every use of the defined name → its body -/
example (b c : Int) (xs ys : List Int) (P : Int → Int → Prop)
    (h : P (xs.foldl (fun a x => a + x) b) (ys.foldl (fun a x => a + x) c)) :
    P (balance b xs) (balance c ys) := by
  unfold balance
  exact h

/-! ### R2. `List.foldl_append` · goal: a fold over `xs ++ ys` → fold `xs`, then fold `ys` from there -/
example {α β : Type} (f : β → α → β) (b : β) (xs ys : List α) (P : β → Prop)
    (h : P (List.foldl f (List.foldl f b xs) ys)) : P (List.foldl f b (xs ++ ys)) := by
  rw [List.foldl_append]
  exact h

/-! ## Using an equation backwards, and splitting a list -/

/-! ### R3. `rw [← e]` with a general equation `e` · goal: a copy of its right side → its left side
Lean finds the values of `a` and `b` by matching the right side `g a * g b` with the goal. -/
example (g : Nat → Nat) (e : ∀ a b, g (a + b) = g a * g b) (m n : Nat) (P : Nat → Prop)
    (h : P (g (m + n))) : P (g m * g n) := by
  rw [← e]
  exact h

/-! ### R4. `List.take_append_drop` · goal: the first `k` elements `++` the others → the list -/
example {α : Type} (k : Nat) (xs : List α) (P : List α → Prop) (h : P xs) :
    P (xs.take k ++ xs.drop k) := by
  rw [List.take_append_drop]
  exact h

/-! # Part W · Worked combinations -/

/-! ### W1. One more payment: unfold (R1), split the fold (R2); a fold over `[x]` computes (`rfl`) -/
example (b x : Int) (xs : List Int) : balance b (xs ++ [x]) = balance b xs + x := by
  unfold balance
  rw [List.foldl_append]
  rfl

/-! ### W2. Merge with an equation used backwards (R3), then rejoin the list (R4) -/
example {α : Type} (k : Nat) (xs : List α) :
    (xs.take k).length + (xs.drop k).length = xs.length := by
  rw [← List.length_append]
  rw [List.take_append_drop]

end E193Guide
