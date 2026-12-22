/- Guide for E131 (Full adder cell).
Part R: one reference entry per tactic the exercise needs, stated with typed placeholders. Put the
cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal". A hypothesis `h` in an entry is only there to finish the
example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a half adder, XOR from other gates).
Assumed: Lean basics (E001–E033).
-/

namespace E131Guide

/-! # Part R · Reference entries -/

/-! ### R1. `cases b` · context loses `b : Bool`; goal → one goal per value of `b`
In the first goal `b` has become `false`, in the second `true`. -/
example (P : Bool → Prop) (h0 : P false) (h1 : P true) (b : Bool) : P b := by
  cases b
  · exact h0
  · exact h1

/-! ### R2. `revert a b` · context loses `a b`; goal gains `∀ (a b : Bool), …`
The inverse of `intro a b`. Needed before R3, which refuses a goal with a variable in the context. -/
example (P : Bool → Bool → Prop) (h : ∀ a b, P a b) (a b : Bool) : P a b := by
  revert a b
  exact h

/-! ### R3. `decide` · closes `∀ (a b : Bool), …` by evaluating the statement on every combination -/
example : ∀ a b : Bool, (a && b) = (b && a) := by
  decide

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- A half adder: two input bits, no carry-in. Output: (sum bit, carry-out). -/
def ha (x y : Bool) : Bool × Bool := (x ^^ y, x && y)

/-! ### W1. The truth table, one row per goal: R1 twice, then `rfl`
On one line: `cases x <;> cases y <;> rfl`. -/
example (x y : Bool) : (ha x y).1.toNat + 2 * (ha x y).2.toNat = x.toNat + y.toNat := by
  cases x
  all_goals cases y
  all_goals rfl

/-! ### W2. An equation between two circuits (XOR built from OR, AND, NOT): R2, then R3
On one line: `decide +revert`. -/
example (x y : Bool) : ((x || y) && !(x && y)) = (x ^^ y) := by
  revert x y
  decide

end E131Guide
