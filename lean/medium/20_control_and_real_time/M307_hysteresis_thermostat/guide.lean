/- Guide for M307 (A hysteresis thermostat: safety band and eventual entry).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became. (In the
exercise, `h` is a number: the heating per step.)
Part W: worked combinations on objects that are NOT the exercise's (a meter that resets, a draining tank).
Assumed: Lean basics.
-/
import Mathlib

namespace M307Guide

/-! # Part R · Reference entries -/

/-! ## Recursion on time -/

/-! ### R1. `induction k with | zero => ?_ | succ k ih => ?_` · goal list: one goal → two goals
Case `succ` gains the induction hypothesis `ih`. The entry writes `=> ?_` so that both cases show up as
goals; in the exercise you may put the tactics right after each `=>` instead. -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) (k : ℕ) : P k := by
  induction k with | zero => ?_ | succ k ih => ?_
  · exact h0
  · exact hs k ih

/-- One step of a tank that loses `d` litres while its level `x` is above 10. -/
def drain (d x : ℤ) : ℤ := if 10 < x then x - d else x

/-- The level after `k` steps, starting from `x`. -/
def level (d x : ℤ) : ℕ → ℤ
  | 0 => x
  | k + 1 => drain d (level d x k)

/-! ### R2. `rw [f]`, `rw [← f]` for a recursive `f` · goal: value at time `k + 1` ↔ one step after time `k` -/
example (d x : ℤ) (k : ℕ) (P : ℤ → Prop) (h : P (drain d (level d x k))) : P (level d x (k + 1)) := by
  rw [level]
  exact h
example (d x : ℤ) (k : ℕ) (P : ℤ → Prop) (h : P (level d x (k + 1))) : P (drain d (level d x k)) := by
  rw [← level]
  exact h

/-! ## One step of a state machine -/

/-! ### R3. `Set.mem_Icc` · `x ∈ Set.Icc a b ↔ a ≤ x ∧ x ≤ b` · goal, or context with `at` -/
example (a b x : ℤ) (h : a ≤ x ∧ x ≤ b) : x ∈ Set.Icc a b := by
  rw [Set.mem_Icc]
  exact h
example (a b x : ℤ) (Q : Prop) (hx : x ∈ Set.Icc a b) (h : a ≤ x ∧ x ≤ b → Q) : Q := by
  rw [Set.mem_Icc] at hx
  exact h hx

/-! ### R4. `obtain ⟨b, x⟩ := s` · context: a pair `s` → its two components, everywhere -/
example (P : Bool × ℤ → Prop) (h : ∀ b x, P (b, x)) (s : Bool × ℤ) : P s := by
  obtain ⟨b, x⟩ := s
  exact h b x

/-! ### R5. `cases b` for `b : Bool` · goal list: one goal for `false`, one for `true` -/
example (P : Bool → Prop) (hf : P false) (ht : P true) (b : Bool) : P b := by
  cases b
  · exact hf
  · exact ht

/-! ### R6. `simp [f]` on a step with a known flag · goal: definition unfolded, `Bool` tests removed
`next` picks its test from the flag. With the flag known, only the comparison of numbers is left. -/
def next (s : Bool × ℤ) : Bool × ℤ :=
  if (if s.1 then decide (s.2 < 5) else decide (s.2 < 0)) then (true, s.2 + 1) else (false, 0)
example (x : ℤ) (P : Bool × ℤ → Prop) (h : P (if x < 5 then (true, x + 1) else (false, 0))) :
    P (next (true, x)) := by
  simp [next]
  exact h

/-! ### R7. `split_ifs with hq` · goal list: `if q then a else b` → one goal with `q`, one with `¬q` -/
example (q : Prop) [Decidable q] (a b : ℤ) (P : ℤ → Prop) (h1 : q → P a) (h2 : ¬q → P b) :
    P (if q then a else b) := by
  split_ifs with hq
  · exact h1 hq
  · exact h2 hq

/-! ### R8. `omega` · closes linear arithmetic over `ℤ` and `ℕ`
It reads `∧`, `∨`, `¬`, `→`, a component of a written-out pair such as `(true, x + 1).2`, and `Int.toNat`. -/
example (x u : ℤ) (hx : ¬(0 ≤ x ∧ x ≤ u)) (hx' : 0 ≤ x) : u < (true, x + 1).2 := by
  omega

/-! ## Reaching a target -/

/-! ### R9. `Int.toNat` · an integer as a natural number: itself if `≥ 0`, and `0` if negative
So `(x - a).toNat` is how far `x` is above `a`, and `0` when `x ≤ a`. -/
example (x a : ℤ) (hx : x ≤ a) : (x - a).toNat = 0 := by
  omega
example (x a : ℤ) (hx : a < x) : (x - 1 - a).toNat < (x - a).toNat := by
  omega

/-! ### R10. `induction hn : m x using Nat.strong_induction_on generalizing x with | _ n ih => …`
Goal unchanged; context gains `ih`: the claim for EVERY `y` whose number `m y` is smaller than `m x`. -/
example {α : Type} (m : α → ℕ) (P : α → Prop) (h : ∀ x, (∀ y, m y < m x → P y) → P x) (x : α) : P x := by
  induction hn : m x using Nat.strong_induction_on generalizing x with | _ n ih => ?_
  exact h x fun y hy => ih (m y) (hn ▸ hy) y rfl

/-! ### R11. `by_cases hq : q` · goal list: the same goal twice, once with `q`, once with `¬q` -/
example (q Q : Prop) (h1 : q → Q) (h2 : ¬q → Q) : Q := by
  by_cases hq : q
  · exact h1 hq
  · exact h2 hq

/-! ### R12. `exact ⟨k, hk⟩`, `obtain ⟨k, hk⟩ := …` · prove `∃ k, P k`; take a `k` out of `∃ k, P k` -/
example (P : ℕ → Prop) (k : ℕ) (hk : P k) : ∃ k, P k := by
  exact ⟨k, hk⟩
example (P : ℕ → Prop) (Q : Prop) (hnext : ∃ k, P k) (h : ∀ k, P k → Q) : Q := by
  obtain ⟨k, hk⟩ := hnext
  exact h k hk

/-! ### R13. `have hnext := ih _ ?_ y rfl` · goal list: the goal with `hnext : P y`, then the goal `m y < n`
`ih` comes from R10. `?_` turns its condition "the number went down" into a goal of its own. -/
example {α : Type} (m : α → ℕ) (P : α → Prop) (Q : Prop) (n : ℕ) (y : α) (hy : m y < n)
    (ih : ∀ i < n, ∀ x : α, m x = i → P x) (h : P y → Q) : Q := by
  have hnext := ih _ ?_ y rfl
  · exact h hnext
  · exact hy

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. One step of `next` keeps the number `≥ 0`: R4 → R5 → R6 → R7 → R8
Step by step for the flag `true`, then both flags in one line. -/
example (x : ℤ) (hx : 0 ≤ x) : 0 ≤ (next (true, x)).2 := by
  simp [next]
  split_ifs with hq
  · omega
  · omega
example (s : Bool × ℤ) (hs : 0 ≤ s.2) : 0 ≤ (next s).2 := by
  obtain ⟨b, x⟩ := s
  cases b <;> simp [next] <;> split_ifs <;> omega

/-! ### W2. A run from the next state is the same run, one step ahead: R1, R2 -/
theorem level_shift (d x : ℤ) (k : ℕ) : level d (drain d x) k = level d x (k + 1) := by
  induction k with | zero => ?_ | succ k ih => ?_
  · rfl
  · rw [level, ih, ← level]
/-! The `succ` case alone, one rewrite at a time. -/
example (d x : ℤ) (k : ℕ) (ih : level d (drain d x) k = level d x (k + 1)) :
    level d (drain d x) (k + 1) = level d x (k + 1 + 1) := by
  rw [level]
  rw [ih]
  rw [← level]

/-! ### W3. The tank gets down to 10: strong induction on how far the level is above 10 -/
example (d : ℤ) (hd : 0 < d) (x : ℤ) : ∃ k, level d x k ≤ 10 := by
  induction hn : (x - 10).toNat using Nat.strong_induction_on generalizing x with | _ n ih => ?_
  by_cases hb : x ≤ 10
  · exact ⟨0, hb⟩
  have hnext := ih _ ?_ (drain d x) rfl
  · obtain ⟨k, hk⟩ := hnext
    rw [level_shift] at hk
    exact ⟨k + 1, hk⟩
  unfold drain
  split_ifs
  · omega
  · omega
/-! The first bullet on its own: `hk` is about the next state, `rw … at hk` brings it back to `x`. -/
example (d x : ℤ) (hnext : ∃ k, level d (drain d x) k ≤ 10) : ∃ k, level d x k ≤ 10 := by
  obtain ⟨k, hk⟩ := hnext
  rw [level_shift] at hk
  exact ⟨k + 1, hk⟩

end M307Guide
