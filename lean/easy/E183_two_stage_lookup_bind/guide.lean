/- Guide for E183 (Two-stage lookup with Option.bind).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `hP` in an entry is only there to finish the example; it shows what the goal became.
Part W: a worked combination on an object that is NOT the exercise's (halving a number).
Assumed: Lean basics (E001–E033).
-/

namespace E183Guide

/-! # Part R · Reference entries -/

/-- Half of an even number; `none` for an odd one. -/
def half (n : Nat) : Option Nat := if n % 2 = 0 then some (n / 2) else none

/-- Halve twice. -/
def quarter (n : Nat) : Option Nat := (half n).bind half

/-! ### R1. `unfold D` · goal: the defined name `D`, with its arguments → its body -/
example (n : Nat) (P : Option Nat → Prop) (hP : P ((half n).bind half)) : P (quarter n) := by
  unfold quarter
  exact hP

/-! ### R2. `Option.bind_eq_some_iff` · goal: "a `bind` returns `some b`" → "both steps succeed"
The lemma is an `↔`; `rw` replaces its left side by its right side, as it does with an `=`. -/
example {α β : Type} (x : Option α) (f : α → Option β) (b : β) (P : Prop → Prop)
    (hP : P (∃ a, x = some a ∧ f a = some b)) : P (x.bind f = some b) := by
  rw [Option.bind_eq_some_iff]
  exact hP

/-! ### R3. `rw [h]` with `h : t a = r` · goal: the lookup `t a` → its known result `r` -/
example {α β : Type} (t : α → Option β) (a : α) (r : Option β) (h : t a = r)
    (P : Option β → Prop) (hP : P r) : P (t a) := by
  rw [h]
  exact hP

/-! ### R4. `Option.bind_none` · goal: `none.bind f` → `none`; `f` is never called -/
example {α β : Type} (f : α → Option β) (P : Option β → Prop) (hP : P none) :
    P (Option.bind none f) := by
  rw [Option.bind_none]
  exact hP

/-! # Part W · Worked combination (not the exercise's objects) -/

/-! ### W1. When the first step succeeds: R1, R3, then `Option.bind_some : (some a).bind f = f a`
The last `rw` leaves the same thing on both sides, and `rw` closes such a goal by itself. -/
example (n m : Nat) (h : half n = some m) : quarter n = half m := by
  unfold quarter
  rw [h]
  rw [Option.bind_some]

end E183Guide
