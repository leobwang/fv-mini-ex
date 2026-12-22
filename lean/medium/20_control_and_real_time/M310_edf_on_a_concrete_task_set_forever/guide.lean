/- Guide for M310 (EDF on a full-utilization task set, forever, via the hyperperiod).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`G` stands for "the rest of your goal": the step changes only the part shown inside `G (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a water tank, a cheapest shop).
Assumed: Lean basics.
-/
import Mathlib

namespace M310Guide

/-! # Part R · Reference entries -/

/-! ## One goal per index, then numbers -/

/-! ### R1. `fin_cases i` · context loses `i : Fin 3`; goal → one goal per value of `i`
`(fun i => i) ⟨0, ⋯⟩` is how Lean prints the index `0`. -/
example (Q : Fin 3 → Prop) (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (i : Fin 3) : Q i := by
  fin_cases i
  exacts [h0, h1, h2]

/-! ### R2. `simp [K]` · goal: an entry of the vector `K` → its number -/
def K : Fin 3 → ℕ := ![4, 5, 10]
example (n : ℕ) (G : ℕ → Prop) (h : G (n / 5)) : G (n / K 1) := by
  simp [K]
  exact h

/-! A definition can hide the entry. Then its name goes into the same list. -/
def rounds (n : ℕ) (i : Fin 3) : ℕ := n / K i + 1
example (n : ℕ) (G : ℕ → Prop) (h : G (n / 5 + 1)) : G (rounds n 1) := by
  simp [rounds, K]
  exact h

/-! ### R3. `omega` · closes linear facts over `ℕ`; it knows `/` and `%` by a literal number -/
example (n : ℕ) : (n + 20) / 4 = n / 4 + 5 := by
  omega

example (n : ℕ) : (n + 20 + 3) % 5 = (n + 3) % 5 := by
  omega

/-! ## Rewriting inside a definition -/

/-! ### R4. `simp only [D, e]` · goal: `D` → its body, then `f x` → `g x` for every `x`, also inside a sum or a `fun`
`rw [e]` cannot do the second part: `i` belongs to the sum, it is not in the context. -/
def total (f : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range 5, 2 * f i
example (f g : ℕ → ℕ) (e : ∀ i, f i = g i) (G : ℕ → Prop)
    (h : G (∑ i ∈ Finset.range 5, 2 * g i)) : G (total f) := by
  simp only [total]
  simp only [e]
  exact h

/-! ### R5. `add_lt_add_iff_right` · goal: `a + c < b + c` → `a < b` -/
example (a b c : ℕ) (G : Prop → Prop) (h : G (a < b)) : G (a + c < b + c) := by
  simp only [add_lt_add_iff_right]
  exact h

/-! ### R6. `funext i` · goal: two functions are equal → they agree at `i`; context gains `i` -/
example (f g : Fin 3 → ℕ) (h : ∀ i, f i = g i) : f = g := by
  funext i
  exact h i

/-! ## Induction along a run -/

/-! ### R7. `induction n with` · goal → two goals; the second one has the hypothesis `ih`
Written with `?_`, both cases show up as goals; in a proof you put the tactics after each `=>`. -/
example (Q : ℕ → Prop) (h0 : Q 0) (h1 : ∀ n, Q n → Q (n + 1)) (n : ℕ) : Q n := by
  induction n with | zero => ?_ | succ n ih => ?_
  · exact h0
  · exact h1 n ih

/-! ### R8. `rw [Nat.add_right_comm]` · goal: `n + a + b` → `n + b + a` -/
example (n : ℕ) (Q : ℕ → Prop) (h : Q (n + 4 + 1)) : Q (n + 1 + 4) := by
  rw [Nat.add_right_comm]
  exact h

/-! ### R9. `rw [f]` for a recursive `f` · goal: `f (k + 1)` → the right side of that equation
The tank loses 2 litres an hour. At the end of every fourth hour it is filled up to 9 litres. -/
def pour (v n : ℕ) : ℕ := if (n + 1) % 4 = 0 then 9 else v - 2
def tank : ℕ → ℕ
  | 0 => 9
  | n + 1 => pour (tank n) n
example (n : ℕ) (G : ℕ → Prop) (h : G (pour (tank n) n)) : G (tank (n + 1)) := by
  rw [tank]
  exact h

/-! ### R10. `decide` · closes a statement that Lean can compute, also one about finitely many numbers -/
example : tank 4 = tank 0 := by
  decide

example : ∀ n < 4, 3 ≤ tank n := by
  decide

/-! ## Reaching every number -/

/-! ### R11. `induction n using Nat.strong_induction_on with` · context gains `ih` for all smaller numbers -/
example (Q : ℕ → Prop) (h : ∀ n, (∀ m < n, Q m) → Q n) (n : ℕ) : Q n := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  exact h n ih

/-! ### R12. `by_cases hn : n < 4` · goal → two goals; context gains `n < 4` or `¬n < 4` -/
example (n : ℕ) (A : Prop) (h1 : n < 4 → A) (h2 : ¬n < 4 → A) : A := by
  by_cases hn : n < 4
  · exact h1 hn
  · exact h2 hn

/-! ### R13. `obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩` · `n` → `m + 4` everywhere -/
example (n : ℕ) (Q : ℕ → Prop) (hn : ¬n < 4) (h : ∀ m, Q (m + 4)) : Q n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  exact h m

/-! ### R14. `rw [e]` with a proved `=` or `↔` · goal: left side → right side, also inside `¬` -/
example (A B : ℕ → Prop) (e : ∀ m, A (m + 4) ↔ B m) (m : ℕ) (h : ¬B m) : ¬A (m + 4) := by
  rw [e]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A shift lemma for a vector of numbers (R1, R2, R3)
20 is a multiple of 4, 5 and 10, so 20 steps more do not change the remainder. -/
example (n : ℕ) (i : Fin 3) : (n + 20 + 3) % K i = (n + 3) % K i := by
  fin_cases i
  all_goals simp [K]
  all_goals omega

/-! ### W2. A choice depends on comparisons only, so a common shift does not change it (R4, R5)
`cheapest d` goes through the shops 0, 1, 2 and keeps the cheapest one on day `d`. -/
def price (d i : ℕ) : ℕ := d + (i - 1) * (i - 1)
def cheapest (d : ℕ) : ℕ :=
  (List.range 3).foldl (fun b i => if price d i < price d b then i else b) 0
theorem price_shift (d i : ℕ) : price (d + 7) i = price d i + 7 := by
  simp only [price]
  omega
example (d : ℕ) : cheapest (d + 7) = cheapest d := by
  simp only [cheapest]
  simp only [price_shift]
  simp only [add_lt_add_iff_right]

/-! ### W3. A run whose steps repeat, repeats (R7, R10, R8, R9, R14)
First the step, then the run. -/
theorem pour_shift (v n : ℕ) : pour v (n + 4) = pour v n := by
  simp only [pour]
  have h : (n + 4 + 1) % 4 = (n + 1) % 4 := by omega
  rw [h]

theorem tank_repeats (n : ℕ) : tank (n + 4) = tank n := by
  induction n with | zero => ?_ | succ n ih => ?_
  · decide
  rw [Nat.add_right_comm]
  rw [tank]
  rw [ih]
  rw [pour_shift]
  rw [tank]

/-! ### W4. From one period to all time (R11, R12, R10, R13, R14) -/
example (n : ℕ) : 3 ≤ tank n := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  have hstart : ∀ m < 4, 3 ≤ tank m := by decide
  by_cases hn : n < 4
  · exact hstart n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [tank_repeats]
  exact ih m (by omega)

end M310Guide
