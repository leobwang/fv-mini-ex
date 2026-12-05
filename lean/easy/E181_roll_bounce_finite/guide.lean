/- Guide for E181 (Bid-ask bounce on a 32-outcome model).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (two independent ±1 coins on
`Bool × Bool`, averaged over 4 outcomes).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E181Guide

/-! # Part R · Reference entries -/

/-! ## Sums over a finite type -/

/-! ### R1. `rw [Fintype.sum_prod_type]` · goal: a sum over pairs → a sum of sums
`Fintype.sum_prod_type : ∑ x, f x = ∑ x, ∑ y, f (x, y)` for `f : α × β → γ`. It splits only the
outermost `×`: a sum over `(A × B) × C` becomes a sum over `A × B` of sums over `C`. -/
example {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) (P : ℝ → Prop)
    (h : P (∑ a, ∑ b, f (a, b))) : P (∑ x, f x) := by
  rw [Fintype.sum_prod_type]
  exact h

/-! ### R2. `rw [Fintype.sum_bool]` · goal: a sum over `Bool` → two terms
`Fintype.sum_bool : ∑ b, f b = f true + f false`. It is a `simp` lemma: `simp` applies it by itself. -/
example (f : Bool → ℝ) (P : ℝ → Prop) (h : P (f true + f false)) : P (∑ b, f b) := by
  rw [Fintype.sum_bool]
  exact h

/-! ### R3. `simp [Fintype.sum_prod_type]` · goal: a sum over nested pairs of `Bool`s → all its terms
`simp` repeats R1 on every `×`, at every depth, and R2 on every `Bool`. -/
example (f : (Bool × Bool) × Bool → ℝ) (P : ℝ → Prop)
    (h : P (f ((true, true), true) + f ((true, true), false) +
      (f ((true, false), true) + f ((true, false), false)) +
      (f ((false, true), true) + f ((false, true), false) +
        (f ((false, false), true) + f ((false, false), false))))) :
    P (∑ ω, f ω) := by
  simp [Fintype.sum_prod_type]
  exact h

/-! ## Evaluating the terms -/

/-! ### R4. `simp only [avg]` · goal: a defined name → its body
`avg` is defined below as an average. Giving its name to `simp` unfolds it. -/
noncomputable def avg (f : Bool × Bool → ℝ) : ℝ := 1 / 4 * ∑ ω, f ω

example (f : Bool × Bool → ℝ) (P : ℝ → Prop) (h : P (1 / 4 * ∑ ω, f ω)) : P (avg f) := by
  simp only [avg]
  exact h

/-! ### R5. `simp [up]` on a concrete `Bool` · goal: `if true then … else …` → the `then` branch
`up` is defined below by an `if` on a `Bool`. On `true` or `false`, `simp` unfolds it and picks the
branch. -/
def up (b : Bool) : ℤ := if b then 1 else 0

example (P : ℤ → Prop) (h1 : P 1) (h0 : P 0) : P (up true) ∧ P (up false) := by
  simp [up]
  exact ⟨h1, h0⟩

/-! ### R6. Projections of a concrete tuple: `simp` · goal: `((a, b, c), (d, e)).1.2.1` → `b`
`.1` is the first component and `.2` the second; `(a, b, c)` is `(a, (b, c))`. -/
example {α : Type} (a b c d e : α) (P : α → Prop) (h : P b) : P (((a, b, c), (d, e)).1.2.1) := by
  simp
  exact h

/-! ### R7. `ring` · closes a polynomial identity in the parameters, however many terms it has -/
example (a b : ℝ) : 1 / 4 * (a + b + (a - b) + (-a + b + (-a - b))) = 0 := by
  ring

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Two independent coins, worth `±a` and `±c`: the second moment of their sum is `a² + c²`
One `simp` (R4, R3, R6, then the `if`s as in R5) leaves four explicit terms; `ring` (R7) adds them. -/
example (a c : ℝ) : avg (fun ω => ((if ω.1 then a else -a) + (if ω.2 then c else -c)) ^ 2) = a ^ 2 + c ^ 2 := by
  simp [avg, Fintype.sum_prod_type]
  ring

/-! ### W2. Without `Fintype.sum_prod_type`, `simp` stops at a sum over the pairs -/
example (a c : ℝ) : avg (fun ω => ((if ω.1 then a else -a) + (if ω.2 then c else -c)) ^ 2) = a ^ 2 + c ^ 2 := by
  simp [avg]
  simp [Fintype.sum_prod_type]
  ring

/-! ### W3. One `rw [Fintype.sum_prod_type]` splits only the outer `×`
On `(Bool × Bool) × Bool`, the inner sum over `Bool × Bool` stays; `simp` alone cannot split it. -/
example (f : (Bool × Bool) × Bool → ℝ) (P : ℝ → Prop) (h : P (∑ x, (f (x, true) + f (x, false)))) :
    P (∑ ω, f ω) := by
  rw [Fintype.sum_prod_type]
  simp
  exact h

end E181Guide
