/- Guide for E189 (Ticking a behavior tree).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use the alarm rules `Rule` below, NOT the exercise's trees. They are built the same way: a
type whose constructors hold lists of itself, and an evaluator made of mutually recursive functions.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics.
-/

namespace E189Guide

/-- An alarm rule: one sensor, "all of these rules", or "any of these rules". -/
inductive Rule where
  | sensor (i : Nat)
  | all (rules : List Rule)
  | any (rules : List Rule)

mutual
/-- Does the rule hold for the readings `r` (`r i` is the reading of sensor `i`)? -/
def holds : Rule → (Nat → Bool) → Bool
  | .sensor i, r => r i
  | .all rs, r => holdsAll rs r
  | .any rs, r => holdsAny rs r
def holdsAll : List Rule → (Nat → Bool) → Bool
  | [], _ => true
  | a :: rs, r =>
    match holds a r with
    | true => holdsAll rs r
    | false => false
def holdsAny : List Rule → (Nat → Bool) → Bool
  | [], _ => false
  | a :: rs, r =>
    match holds a r with
    | false => holdsAny rs r
    | true => true
end

/-- Readings in which only sensor 2 is on. -/
def night : Nat → Bool := fun i => i == 2

/-! # Part R · Reference entries -/

/-! ## Running a function on concrete values -/

/-! ### R1. `decide` · closes a decidable goal without variables, by evaluating it -/
example : holds (.any [.sensor 0, .sensor 2]) night = true := by
  decide

/-! ### R2. `rfl` · closes `a = b` when both sides compute to the same value -/
example : holds (.all [.sensor 2, .sensor 0]) night = false := by
  rfl

/-! ## One step at a time (to see why, or when a variable is left) -/

/-! ### R3. `rw [holds]` · goal: one call of the evaluator → the right side of its equation -/
example (rs : List Rule) (r : Nat → Bool) (P : Bool → Prop) (h : P (holdsAll rs r)) :
    P (holds (.all rs) r) := by
  rw [holds]
  exact h

/-! ### R4. `simp only [holdsAll, ha]` · goal: the first list element is evaluated, the `match` decided
`ha` says what the first element evaluates to. -/
example (a : Rule) (rs : List Rule) (r : Nat → Bool) (P : Bool → Prop) (ha : holds a r = true)
    (h : P (holdsAll rs r)) : P (holdsAll (a :: rs) r) := by
  simp only [holdsAll, ha]
  exact h

/-! # Part W · Worked combinations -/

/-! ### W1. An evaluation by hand: R3, one fact per list element (each by R1), then R4 -/
example : holds (.all [.sensor 2, .any [.sensor 0, .sensor 1]]) night = false := by
  rw [holds]
  have ha : holds (.sensor 2) night = true := by decide
  have hb : holds (.any [.sensor 0, .sensor 1]) night = false := by decide
  simp only [holdsAll, ha, hb]

/-! ### W2. Check a prediction about one part: state it as an `example` of its own, then R1 -/
example : holds (.any [.sensor 0, .sensor 1]) night = false := by
  decide

end E189Guide
