/- Guide for M306 (Anti-windup: clamped integrators recover, naive ones wind up).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a price cap, a water tank, an odometer).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace M306Guide

/-! # Part R · Reference entries -/

/-! ## Bounding a `max` or a `min` (Part 1) -/

/-- The guide's own definition: a price `x` limited from above by `cap`. -/
def capped (cap x : ℝ) : ℝ := min cap x

/-! ### R1. `unfold D` · goal: the defined name `D` → its body, at every place it occurs -/
example (cap x : ℝ) (P : ℝ → Prop) (h : P (min cap x)) : P (capped cap x) := by
  unfold capped
  exact h

/-! ### R2. `rw [Set.mem_Icc]` · goal: membership in a closed interval → two inequalities -/
example (a b x : ℝ) (h : a ≤ x ∧ x ≤ b) : x ∈ Set.Icc a b := by
  rw [Set.mem_Icc]
  exact h

/-! ### R3. `exact le_max_left a b` · closes `a ≤ max a b` -/
example (a b : ℝ) : a ≤ max a b := by
  exact le_max_left a b

/-! ### R4. `apply max_le`, `exact min_le_left a b` · goal: bound a `max` by bounding both arguments -/
example (a b c : ℝ) (hac : a ≤ c) : max a (min c b) ≤ c := by
  apply max_le
  · exact hac
  · exact min_le_left c b

/-! ### R5. `rw [abs_le]` · goal: `|a| ≤ b` → `-b ≤ a ∧ a ≤ b`; with `at h`, the same in a hypothesis -/
example (a b : ℝ) (h : -b ≤ a ∧ a ≤ b) : |a| ≤ b := by
  rw [abs_le]
  exact h

example (a b : ℝ) (T : Prop) (t : -b ≤ a ∧ a ≤ b → T) (h : |a| ≤ b) : T := by
  rw [abs_le] at h
  exact t h

/-! ### R6. `cases n with` · goal → one goal for `0`, one for `n + 1`; no induction hypothesis
The entry writes `=> ?_` so that both cases show up as goals; in the exercise you may put the tactics
right after each `=>` instead. -/
example (P : ℕ → Prop) (h0 : P 0) (h1 : ∀ m, P (m + 1)) (n : ℕ) : P n := by
  cases n with | zero => ?_ | succ n => ?_
  · exact h0
  · exact h1 n

/-- The guide's own recursion: a tank that starts at level `v` and gains `u` in every step. -/
def tank (u v : ℝ) : ℕ → ℝ
  | 0 => v
  | n + 1 => tank u v n + u

/-! ### R7. `rw [f]`, `f` recursive · goal: one application of `f` → the equation for its argument -/
example (u v : ℝ) (P : ℝ → Prop) (h : P v) : P (tank u v 0) := by
  rw [tank]
  exact h

example (u v : ℝ) (n : ℕ) (P : ℝ → Prop) (h : P (tank u v n + u)) : P (tank u v (n + 1)) := by
  rw [tank]
  exact h

/-! ### R8. `linarith` · closes a linear inequality that follows from the hypotheses -/
example (a b c : ℝ) (hab : a ≤ b) (hc : 0 < c) : a + c * -1 < b := by
  linarith

/-! ### R9. `exact h _ _ (by tac)` · closes the goal with a general fact; `_` is read off the goal -/
example (Q : ℝ → ℝ → Prop) (h : ∀ a b : ℝ, a ≤ b → Q a b) (c : ℝ) (hc : 0 ≤ c) : Q (-c) c := by
  exact h _ _ (by linarith)

/-! ## Strict bounds after one step (Part 2) -/

/-! ### R10. `obtain ⟨h₁, h₂⟩ := h x` · context gains both halves of a proved `∧`; goal unchanged -/
example (A B : ℕ → Prop) (T : Prop) (h : ∀ n, A n ∧ B n) (n : ℕ) (t : A n → B n → T) : T := by
  obtain ⟨h₁, h₂⟩ := h n
  exact t h₁ h₂

/-! ### R11. `rw [if_pos hc]`, `rw [if_neg hc]` · goal: an `if` → the branch that applies -/
example (n m : ℕ) (hc : n < m) (a b : ℝ) (P : ℝ → Prop) (h : P a) : P (if n < m then a else b) := by
  rw [if_pos hc]
  exact h

example (n m : ℕ) (hc : ¬n < m) (a b : ℝ) (P : ℝ → Prop) (h : P b) : P (if n < m then a else b) := by
  rw [if_neg hc]
  exact h

/-! ### R12. `apply max_lt` · `a < c → b < c → max a b < c` · goal → one goal per argument -/
example (a b c : ℝ) (hac : a < c) (hbc : b < c) : max a b < c := by
  apply max_lt
  · exact hac
  · exact hbc

/-! ### R13. `apply min_lt_of_right_lt` · `b < c → min a b < c` · goal: only the second argument is left -/
example (a b c : ℝ) (hbc : b < c) : min a b < c := by
  apply min_lt_of_right_lt
  exact hbc

/-! ## Closed forms and large numbers (Part 3) -/

/-! ### R14. `induction n with` · goal → `P 0` and, with `ih : P n` in the context, `P (n + 1)` -/
example (P : ℕ → Prop) (h0 : P 0) (h1 : ∀ m, P m → P (m + 1)) (n : ℕ) : P n := by
  induction n with | zero => ?_ | succ n ih => ?_
  · exact h0
  · exact h1 n ih

/-! ### R15. `push_cast` · goal: a cast of a sum → the sum of the casts; casts of numerals disappear -/
example (n : ℕ) (P : ℝ → Prop) (h : P (↑n + 1)) : P ((n + 1 : ℕ) : ℝ) := by
  push_cast
  exact h

/-! ### R16. `ring` · closes an identity between polynomials -/
example (a b c : ℝ) : (a + b) * c + c = (a + (b + 1)) * c := by
  ring

/-! ### R17. `rw [Nat.add_zero]`, `rw [← Nat.add_assoc]` · goal: bring a time into the form `n` or `… + 1` -/
example (n : ℕ) (P : ℕ → Prop) (h : P n) : P (n + 0) := by
  rw [Nat.add_zero]
  exact h

example (n m : ℕ) (P : ℕ → Prop) (h : P (n + m + 1)) : P (n + (m + 1)) := by
  rw [← Nat.add_assoc]
  exact h

/-! ### R18. `obtain ⟨n, hn⟩ := exists_nat_gt x` · context gains a natural number `n` above the real `x` -/
example (x : ℝ) (T : Prop) (t : ∀ n : ℕ, x < n → T) : T := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact t n hn

/-! ### R19. `exact_mod_cast h` · closes a goal that equals `h` up to casts -/
example (n m : ℕ) (h : n ≤ m) : (n : ℝ) ≤ m := by
  exact_mod_cast h

/-! ### R20. `rw [← div_le_iff₀ hc]` · `0 < c → (a / c ≤ b ↔ a ≤ b * c)` · goal: `a ≤ b * c` → `a / c ≤ b` -/
example (a b c : ℝ) (hc : 0 < c) (h : a / c ≤ b) : a ≤ b * c := by
  rw [← div_le_iff₀ hc]
  exact h

/-! ### R21. `rw [min_eq_left hab]` · `a ≤ b → min a b = a` · goal: `min a b` → `a` -/
example (a b : ℝ) (hab : a ≤ b) (P : ℝ → Prop) (h : P a) : P (min a b) := by
  rw [min_eq_left hab]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- A tank with an overflow. It starts 1 below `cap`; step `n` adds `q n`, and all above `cap` runs off. -/
def barrel (cap : ℝ) (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => cap - 1
  | n + 1 => min cap (barrel cap q n + q n)

/-! ### W1. A bound that every step restores: R6, R7, no induction hypothesis needed -/
example (cap : ℝ) (q : ℕ → ℝ) (n : ℕ) : barrel cap q n ≤ cap := by
  cases n with | zero => ?_ | succ n => ?_
  · rw [barrel]
    linarith
  rw [barrel]
  exact min_le_left _ _

/-! ### W2. A strict bound through `max` and `min`: R12, R13, R8 -/
example (x d : ℝ) (hx : x ≤ 5) (hd : 0 < d) : max 2 (min 5 (x - d)) < 5 := by
  apply max_lt
  · norm_num
  apply min_lt_of_right_lt
  linarith

/-- Speed of a car that drives at speed 2 before step `s` and stands still from step `s` on. -/
def speed (s n : ℕ) : ℝ := if n < s then 2 else 0

/-- The odometer: the distance driven after `n` steps, starting at 7. -/
def odo (s : ℕ) : ℕ → ℝ
  | 0 => 7
  | n + 1 => odo s n + speed s n

/-! ### W3. A closed form up to the change at `s`: R14 with a condition on `n`, R11, R7, R15, R16 -/
theorem odo_before (s n : ℕ) : n ≤ s → odo s n = 7 + 2 * n := by
  induction n with | zero => ?_ | succ n ih => ?_
  · intro _
    rw [odo]
    push_cast
    ring
  intro hn
  have hv : speed s n = 2 := by
    rw [speed, if_pos (by omega)]
  rw [odo, ih (by omega), hv]
  push_cast
  ring

/-! ### W4. The same from the change on, at the times `s + r`: R14, R17, then W3 for the start -/
example (s r : ℕ) : odo s (s + r) = 7 + 2 * s := by
  induction r with | zero => ?_ | succ r ih => ?_
  · rw [Nat.add_zero, odo_before s s le_rfl]
  have hv : speed s (s + r) = 0 := by
    rw [speed, if_neg (by omega)]
  rw [← Nat.add_assoc, odo, ih, hv]
  ring

/-! ### W5. A number of steps that is large enough: R18, R20, R8 -/
example (c d : ℝ) (hc : 0 < c) : ∃ n : ℕ, d ≤ n * c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (d / c)
  refine ⟨n, ?_⟩
  rw [← div_le_iff₀ hc]
  linarith

end M306Guide
