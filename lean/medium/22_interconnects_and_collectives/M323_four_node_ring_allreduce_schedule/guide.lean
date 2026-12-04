/- Guide for M323 (Design the 4-node ring all-reduce schedule).
Part R: one reference entry per tactic, command or library name the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a 3-node reduce, a 3-node broadcast).
Assumed: Lean basics.
-/
import Mathlib

namespace M323Guide

/-! # Part R · Reference entries -/

/-! ## Node labels and step numbers -/

/-! ### R1. `Fin.ofNat 4 s` · a natural number `s` as the label `s % 4` in `Fin 4`
There is no coercion `ℕ → Fin 4`: writing `j + s` with `s : ℕ` and `j : Fin 4` is a type error.
`simp` evaluates `Fin.ofNat` on a numeral, except on `1`: `Fin.ofNat 4 1` becomes `↑1`, the natural
number `1` cast into `Fin 4` (R6 shows where that gets stuck). -/
example (P : Fin 4 → Prop) (h : P 2) : P (Fin.ofNat 4 6) := by
  simp
  exact h

example (P : Fin 4 → Prop) (h : P 1) : P (Fin.ofNat 4 1) := by
  simp
  exact h

/-! ### R2. `Fin 4` arithmetic wraps around mod 4 · goal: `simp` evaluates it on numerals
So `j + 3` is the node before `j` on the ring 0 → 1 → 2 → 3 → 0, and `1 - 2` is `3`. -/
example (P : Fin 4 → Prop) (h : P 3) : P ((1 : Fin 4) - 2) := by
  simp
  exact h

/-! ### R3. `#eval e` · no goal: Lean prints the value of `e` (hover over `#eval`)
`List.finRange n` lists `0, 1, …, n - 1` in `Fin n`, so a `map` over it prints a table. Use it to test a
design before proving anything about it. This one prints the addition table of `Fin 4` (R2). -/
#eval (List.finRange 4).map fun j => (List.finRange 4).map fun c => j + c

/-! ## Unfolding a schedule of steps -/

/-! ### R4. `fin_cases i <;> fin_cases c` · goal list: one goal → one per pair, 16 for `Fin 4 × Fin 4` -/
example (P : Fin 4 → Fin 4 → Prop) (h : ∀ i c, P i c) (i c : Fin 4) : P i c := by
  fin_cases i <;> fin_cases c
  all_goals exact h _ _

/-! ### R5. `Function.comp_apply` · goal: `(f ∘ g) x a` → `f (g x) a`
A run of steps `step₂ ∘ step₁ ∘ step₀` is a composition; `simp` applies this by itself once the run's
name is unfolded. -/
example {α β : Type} (f g : (α → β) → α → β) (x : α → β) (a : α) (P : β → Prop)
    (h : P (f (g x) a)) : P ((f ∘ g) x a) := by
  simp only [Function.comp_apply]
  exact h

/-! ### R6. `simp +decide` · goal: an `if` whose guard has no variables is decided
Plain `simp` may leave the guard (`0 = 2 - ↑1` below); `+decide` lets `simp` evaluate it. It evaluates
schedule functions in the guard too, so they need not be in the `simp` list. -/
example {α : Type} (a b : α) (P : α → Prop) (h : P b) :
    P (if (0 : Fin 4) = 2 - Fin.ofNat 4 1 then a else b) := by
  simp
  simp +decide
  exact h

/-! ### R7. `Fin.sum_univ_four` · goal: a sum over `Fin 4` → four terms -/
example {β : Type} [AddCommMonoid β] (f : Fin 4 → β) (P : β → Prop) (h : P (f 0 + f 1 + f 2 + f 3)) :
    P (∑ i, f i) := by
  rw [Fin.sum_univ_four]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A 3-node ring reduce: node `s` passes its partial sum to node `s + 1` at step `s`
Test with `#eval` (R3) on the input `x k = 10 ^ k`: digit `k` counts node `k`'s contributions, so node 2
must print 111. Then prove it: R6 (with R5 and R7's `Fin 3` twin) and `ring`. -/
def toyStep (s : ℕ) (b : Fin 3 → ℤ) (j : Fin 3) : ℤ :=
  if j = Fin.ofNat 3 s + 1 then b j + b (j + 2) else b j

def toyRun : (Fin 3 → ℤ) → Fin 3 → ℤ := toyStep 1 ∘ toyStep 0

#eval (List.finRange 3).map fun j => toyRun (fun k => 10 ^ (k : ℕ)) j

example (x : Fin 3 → ℤ) : toyRun x 2 = ∑ j, x j := by
  simp +decide [toyRun, toyStep, Fin.sum_univ_three]
  ring

/-! ### W2. A 3-node ring broadcast from node 0, checked at every node: R4, then R6 -/
def copyStep (s : ℕ) (b : Fin 3 → ℤ) (j : Fin 3) : ℤ :=
  if j = Fin.ofNat 3 s + 1 then b (j + 2) else b j

def bcast : (Fin 3 → ℤ) → Fin 3 → ℤ := copyStep 1 ∘ copyStep 0

example (x : Fin 3 → ℤ) (j : Fin 3) : bcast x j = x 0 := by
  fin_cases j
  all_goals simp +decide [bcast, copyStep]

end M323Guide
