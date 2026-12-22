/- Guide for E158 (Blocking pairs in a 2×2 marriage market).
Part R: one reference entry per tactic or command the exercise needs. Put the cursor before and
after the step to see the proof state change in the infoview. A hypothesis `h` in an entry is only
there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (envy between three people).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E158Guide

/-! # Part R · Reference entries
The guide's own example is envy, not marriage: three people each receive one of three items. An
allocation is `a : Fin 3 → Fin 3`, person → item. -/

/-- `value i x`: what item `x` is worth to person `i`, higher = better. Row = person, column = item. -/
def value : Fin 3 → Fin 3 → ℕ := ![![5, 2, 0], ![2, 3, 1], ![1, 1, 6]]

/-- Person `i` envies person `j`: `j`'s item is worth more to `i` than `i`'s own. -/
def Envies (a : Fin 3 → Fin 3) (i j : Fin 3) : Prop :=
  value i (a i) < value i (a j)

/-- Nobody envies anybody. -/
def EnvyFree (a : Fin 3 → Fin 3) : Prop :=
  ∀ i j, ¬ Envies a i j

/-! ## Reading a table -/

/-! ### R1. `#eval e` · no proof state: prints the value of `e`
A command, not a tactic: write it between declarations and read the result in the infoview.
`![r₀, r₁, r₂] i` is entry `i`, counted from 0, so `value 0 1` is row 0, column 1. -/
#eval value 0 1

/-! ## Replacing a name by its body -/

/-! ### R2. `unfold D` · goal: the defined name `D` → its body, with the arguments filled in -/
example (a : Fin 3 → Fin 3) (i j : Fin 3) (h : value i (a i) < value i (a j)) : Envies a i j := by
  unfold Envies
  exact h

/-! ### R3. `unfold D E` · goal: `D` → its body, then the `E` inside that body → its own body
The names are unfolded left to right, so the outer one comes first. Here it is split in two steps
to show the state in between; `unfold EnvyFree Envies` does both. -/
example (a : Fin 3 → Fin 3) (h : ∀ i j, ¬ value i (a i) < value i (a j)) : EnvyFree a := by
  unfold EnvyFree
  unfold Envies
  exact h

/-! ## Letting Lean compute the answer -/

/-! ### R4. `decide` · goal list: a true statement about concrete values → no goals
It evaluates the statement. `∧`, `¬`, `→`, `=`, `<` on `ℕ`, and `∀` over a finite type such as
`Fin 3` (every value is tried) are all allowed. -/
example : value 0 0 = 5 ∧ ∀ i : Fin 3, i ≠ 2 → value i 2 < value i 1 := by
  decide

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. One envious pair: R2, then R4 -/
example : Envies ![1, 0, 2] 0 1 := by
  unfold Envies
  decide

/-! ### W2. No envious pair at all, nine pairs checked at once: R3, then R4 -/
example : EnvyFree ![0, 1, 2] := by
  unfold EnvyFree Envies
  decide

end E158Guide
