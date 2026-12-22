/- Guide for M312 (Response-time analysis: the iteration terminates at the least fixed point).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`G` stands for "the rest of your goal": the step changes only the part shown inside `G (…)`. A
hypothesis `h` that closes the example shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a phone bill, a water tank, a battery).
Assumed: Lean basics.
-/
import Mathlib

namespace M312Guide

/-! # Part R · Reference entries -/

/-! ## Inequalities between two expressions of the same shape -/

/-! ### R1. `intro x y h` on `Monotone f` · goal → `f x ≤ f y`; context gains `x y` and `h : x ≤ y` -/
example (f : ℕ → ℕ) (hf : ∀ x y, x ≤ y → f x ≤ f y) : Monotone f := by
  intro x y h
  exact hf x y h

/-! ### R2. `unfold D` · goal: the defined name `D` with its arguments → its body
`unfold D at h` does the same in a hypothesis `h`. `unfold D E` opens two names. -/
def fee (x : ℕ) : ℕ := 7 + x / 30
example (x : ℕ) (G : ℕ → Prop) (h : G (7 + x / 30)) : G (fee x) := by
  unfold fee
  exact h

/-! ### R3. `apply Nat.add_le_add_left` · goal: drop the same left summand on both sides -/
example (a b c : ℕ) (h : b ≤ c) : a + b ≤ a + c := by
  apply Nat.add_le_add_left
  exact h

/-! ### R4. `apply Finset.sum_le_sum`, `intro j hj` · goal: compare two sums → compare term `j` -/
example (n : ℕ) (u v : Fin n → ℕ) (h : ∀ j, u j ≤ v j) : ∑ j, u j ≤ ∑ j, v j := by
  apply Finset.sum_le_sum
  intro j hj
  exact h j

/-! ### R5. `apply Nat.mul_le_mul_right` · goal: drop the same right factor on both sides -/
example (a b c : ℕ) (h : b ≤ c) : b * a ≤ c * a := by
  apply Nat.mul_le_mul_right
  exact h

/-! ### R6. `apply Nat.div_le_div_right` · goal: drop the same divisor on both sides -/
example (a b c : ℕ) (h : b ≤ c) : b / a ≤ c / a := by
  apply Nat.div_le_div_right
  exact h

/-! ### R7. `gcongr` · goal: peels off everything the two sides share
What is left is the part that differs. If the context has it (`h : b ≤ c`), `gcongr` uses it and closes the goal. -/
example (a b c d : ℕ) (A : Prop) (hA : A) (h : A → b ≤ c) : a + b / d ≤ a + c / d := by
  gcongr
  exact h hA

/-! ## Induction and recursive definitions -/

/-! ### R8. `induction k with` · goal → one goal for `0`, one for `k + 1` with `ih` for `k`
Written with `?_`, both cases show up as goals; in a proof you put the tactics after each `=>`. -/
example (Q : ℕ → Prop) (h0 : Q 0) (hs : ∀ k, Q k → Q (k + 1)) (k : ℕ) : Q k := by
  induction k with | zero => ?_ | succ k ih => ?_
  · exact h0
  · exact hs k ih

/-! ### R9. `rw [f]` for a recursive `f` · goal: `f 0` or `f (k + 1)` → the right side of that equation
`tank k` is the water level of a tank after `k` hours: half of it drains, then 4 litres come in. -/
def tank : ℕ → ℕ
  | 0 => 3
  | k + 1 => tank k / 2 + 4
example (k : ℕ) (G : ℕ → Prop) (h : G (tank k / 2 + 4)) : G (tank (k + 1)) := by
  rw [tank]
  exact h

example (G : ℕ → Prop) (h : G 3) : G (tank 0) := by
  rw [tank]
  exact h

/-! ### R10. Use `hf : Monotone f` as a function · context gains `h' : f x ≤ f y` -/
example (f : ℕ → ℕ) (hf : Monotone f) (x y : ℕ) (h : x ≤ y) (A : Prop) (g : f x ≤ f y → A) : A := by
  have h' := hf h
  exact g h'

/-! ### R11. `h1.trans h2` · closes `a ≤ c` from `h1 : a ≤ b` and `h2 : b ≤ c` -/
example (a b c : ℕ) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  exact h1.trans h2

/-! ## Existence by contradiction -/

/-! ### R12. `by_contra hne` · goal → `False`; context gains the negated goal -/
example (A : Prop) (h : ¬A → False) : A := by
  by_contra hne
  exact h hne

/-! ### R13. `push Not at hne` · context: `¬∃ k ≤ n, f k = g k` → `∀ k ≤ n, f k ≠ g k`
`hne k hk` is then the fact for one `k`, where `hk : k ≤ n`. -/
example (f g : ℕ → ℕ) (n : ℕ) (A : Prop) (h : (∀ k ≤ n, f k ≠ g k) → A) (hne : ¬∃ k ≤ n, f k = g k) : A := by
  push Not at hne
  exact h hne

/-! ### R14. `obtain ⟨k, hk, h⟩ := hex`, then `refine ⟨k, hk, h, ?_⟩` · take an `∃` apart, build another
`∃ k ≤ n, Q k` is a triple: the number `k`, a proof of `k ≤ n`, a proof of `Q k`. -/
example (Q S : ℕ → Prop) (n : ℕ) (hS : ∀ k, S k) (hex : ∃ k ≤ n, Q k) : ∃ k ≤ n, Q k ∧ S k := by
  obtain ⟨k, hk, h⟩ := hex
  refine ⟨k, hk, h, ?_⟩
  exact hS k

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A sum of quotients is monotone: R1 → R2 → R3 → R4 → R6
`bill p x` is a phone bill after `x` seconds: 5 for the line, and contract `j` adds 1 per `p j` full seconds,
where the clock runs 2 seconds ahead. -/
def bill {n : ℕ} (p : Fin n → ℕ) (x : ℕ) : ℕ := 5 + ∑ j, (x + 2) / p j
theorem bill_mono {n : ℕ} (p : Fin n → ℕ) : Monotone (bill p) := by
  intro x y h
  unfold bill
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro j hj
  apply Nat.div_le_div_right
  omega

/-! ### W2. A bound that every step preserves: R8, R9, then R10 → R11
The step of `tank` is a monotone function that maps 8 to 8, so the level never passes 8. -/
theorem halfPlus_mono : Monotone (fun x : ℕ => x / 2 + 4) := by
  intro x y h
  dsimp only
  omega

theorem tank_le (k : ℕ) : tank k ≤ 8 := by
  induction k with | zero => ?_ | succ k ih => ?_
  · rw [tank]
    omega
  rw [tank]
  have h8 : 8 / 2 + 4 ≤ 8 := by norm_num
  have h' := halfPlus_mono ih
  exact h'.trans h8

/-! ### W3. Counting strict steps, where the strictness is known only up to a bound
A battery `b` never charges, and in each of the hours 0, …, 9 its level changes. So after `k ≤ 10` hours it
has lost at least `k`. The bound `k ≤ 10` stands inside the statement, so `ih` asks for it. -/
example (b : ℕ → ℕ) (hdown : ∀ k, b (k + 1) ≤ b k) (hne : ∀ k ≤ 9, b (k + 1) ≠ b k) :
    ∀ k, k ≤ 10 → b k + k ≤ b 0 := by
  intro k
  induction k with | zero => ?_ | succ k ih => ?_
  · intro hk
    omega
  intro hk
  have h1 := ih (by omega)
  have h2 := hdown k
  have h3 := hne k (by omega)
  omega

end M312Guide
