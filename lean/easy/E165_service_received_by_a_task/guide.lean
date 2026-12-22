/- Guide for E165 (Service received under a schedule).
Part R: one reference entry per tactic or command the exercise needs. Put the cursor before and
after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: a worked combination on objects that are NOT the exercise's.
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E165Guide

/-! # Part R · Reference entries
`#eval` and `decide` cannot run on symbols, so the entries use a small count of their own. -/

/-- How many numbers below `n` are divisible by 3. -/
def threesBelow (n : ℕ) : ℕ := ((Finset.range n).filter (fun s => s % 3 = 0)).card

/-! ### R1. `#eval e` · no proof state: prints the value of `e`
A command, not a tactic: write it between declarations and read the result in the infoview. -/
#eval threesBelow 10

/-! ### R2. `unfold f` · goal: the name `f` applied to its arguments → its body
`{s ∈ Finset.range n | p s}` is how Lean prints `(Finset.range n).filter (fun s => p s)`. -/
example (n : ℕ) (P : ℕ → Prop) (h : P ((Finset.range n).filter (fun s => s % 3 = 0)).card) :
    P (threesBelow n) := by
  unfold threesBelow
  exact h

/-! ### R3. `decide` · goal list: a true statement about fixed values → no goals
It evaluates the statement (here both conjuncts at once) and fails if the answer is `false`. -/
example : threesBelow 10 = 4 ∧ threesBelow 0 = 0 := by
  decide

/-! # Part W · Worked combination (not the exercise's objects) -/

/-- Who is on duty on day `d`: `true` and `false` name two people, `none` is a day off. -/
def duty (d : ℕ) : Option Bool :=
  if d % 7 < 5 then some (d % 7 < 2) else none

/-! ### W1. Print an `Option`-valued function, then count its days off in two weeks: R1, R2, R3 -/
#eval (List.range 14).map duty

/-- Days off among the first `n` days. -/
def daysOff (n : ℕ) : ℕ := ((Finset.range n).filter (fun d => duty d = none)).card

example : daysOff 14 = 4 := by
  unfold daysOff
  decide

end E165Guide
