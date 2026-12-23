/- Guide for H226 (UCB1 with two arms: logarithmic pulls of the bad arm on the good event).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. `T` is a
goal that the step leaves alone. A hypothesis `h` or `g` in an entry is often only there to finish the
example; it shows what the goal or the context became.
Part W: worked combinations on objects that are NOT the exercise's (a thermostat, a counter with reset).
Assumed: Lean basics.
-/
import Mathlib

namespace H226Guide

/-! # Part R · Reference entries -/

/-! ## Counting with `Finset.filter` and `card` -/

/-! ### R1. `unfold d` · goal: the name `d` → its body; `unfold d at h` does the same in `h` -/
def d (n : ℕ) : ℕ := n + 5
example (n : ℕ) (P : ℕ → Prop) (h : P (n + 5)) : P (d n) := by
  unfold d
  exact h

/-! ### R2. `rw [Finset.range_add_one]` · goal: `range (n + 1)` → `insert n (range n)` -/
example (n : ℕ) (P : Finset ℕ → Prop) (h : P (insert n (Finset.range n))) :
    P (Finset.range (n + 1)) := by
  rw [Finset.range_add_one]
  exact h

/-! ### R3. `rw [Finset.filter_insert]` · goal: filter of an `insert` → an `if` -/
example (q : ℕ → Prop) [DecidablePred q] (a : ℕ) (s : Finset ℕ) (P : Finset ℕ → Prop)
    (h : P (if q a then insert a (s.filter q) else s.filter q)) : P ((insert a s).filter q) := by
  rw [Finset.filter_insert]
  exact h

/-! ### R4. `split_ifs with h` · goal list: one goal per case of the `if`; context gains `h` -/
example (c : Prop) [Decidable c] (x y : ℕ) (P : ℕ → Prop) (hx : P x) (hy : P y) :
    P (if c then x else y) := by
  split_ifs with h
  · exact hx
  · exact hy

/-! ### R5. `rw [Finset.card_insert_of_notMem]` · goal: size of an `insert` → size + 1; adds a side goal -/
example (a : ℕ) (s : Finset ℕ) (P : ℕ → Prop) (h : P (s.card + 1)) (ha : a ∉ s) :
    P (insert a s).card := by
  rw [Finset.card_insert_of_notMem]
  · exact h
  · exact ha

/-! ### R6. `apply Finset.card_pos.mpr` · goal: `1 ≤ s.card` → `s.Nonempty` -/
example (s : Finset ℕ) (h : s.Nonempty) : 1 ≤ s.card := by
  apply Finset.card_pos.mpr
  exact h

/-! ### R7. `refine ⟨x, ?_⟩`, then `rw [Finset.mem_filter, Finset.mem_range]` · goal: name an element -/
example (q : ℕ → Prop) [DecidablePred q] (n x : ℕ) (h : x < n ∧ q x) :
    ((Finset.range n).filter q).Nonempty := by
  refine ⟨x, ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact h

/-! ### R8. `omega` · closes a goal of linear arithmetic over `ℕ` or `ℤ` -/
example (m n : ℕ) (h : m + 3 ≤ n) : m < n := by
  omega

/-! ## Reading the rule and the good event -/

/-! ### R9. `rw [← h.2.2 n hn]` · goal: the right side of an `↔` → its left side
`h.1`, `h.2.1`, `h.2.2` are the three parts of `h : A ∧ B ∧ C`. The third part here is a `∀`, so it
takes a number and a proof. -/
example (A B : Prop) (q r : ℕ → Prop) (P : Prop → Prop)
    (h : A ∧ B ∧ ∀ k, 2 ≤ k → (q k ↔ r k)) (n : ℕ) (hn : 2 ≤ n) (g : P (q n)) : P (r n) := by
  rw [← h.2.2 n hn]
  exact g

/-! ### R10. `rw [← not_le]` · goal: `a < b` → `¬b ≤ a` -/
example (a b : ℝ) (h : ¬b ≤ a) : a < b := by
  rw [← not_le]
  exact h

/-! ### R11. `have h' := abs_le.mp h` · context: `|a| ≤ b` → the two inequalities `-b ≤ a ∧ a ≤ b` -/
example (a b : ℝ) (T : Prop) (h : |a| ≤ b) (g : -b ≤ a ∧ a ≤ b → T) : T := by
  have h' := abs_le.mp h
  exact g h'

/-! ### R12. `linarith [e₁, e₂]` · closes an inequality that is a sum of known ones, times numbers -/
example (a b c : ℝ) (h : a < b) (h' : b ≤ c ∧ c ≤ 7) : 2 * a < 14 := by
  linarith [h'.1, h'.2]

/-! ## Clearing the square root and the fractions -/

/-! ### R13. `sub_pos.mpr`, `Nat.cast_pos.mpr`, `pow_pos` · context gains facts `0 < …` -/
example (a b : ℝ) (n : ℕ) (T : Prop) (hab : a < b) (hn : 1 ≤ n)
    (g : 0 < b - a → (0 : ℝ) < n → 0 < (b - a) ^ 2 → T) : T := by
  have h1 : 0 < b - a := sub_pos.mpr hab
  have h2 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h3 : 0 < (b - a) ^ 2 := pow_pos h1 2
  exact g h1 h2 h3

/-! ### R14. `rw [Real.lt_sqrt hx] at h` · context: `x < √y` → `x ^ 2 < y`, where `hx : 0 ≤ x` -/
example (x y : ℝ) (T : Prop) (hx : 0 ≤ x) (h : x < √y) (g : x ^ 2 < y → T) : T := by
  rw [Real.lt_sqrt hx] at h
  exact g h

/-! ### R15. `rw [lt_div_iff₀ hc]` · goal: `a < b / c` → `a * c < b`, where `hc : 0 < c` -/
example (a b c : ℝ) (hc : 0 < c) (h : a * c < b) : a < b / c := by
  rw [lt_div_iff₀ hc]
  exact h

/-! ## Induction from 2, and bounds that grow with `t` -/

/-! ### R16. `induction n, hn using Nat.le_induction with` · goal list: the start value, then the step -/
example (P : ℕ → Prop) (h2 : P 2) (hs : ∀ m, 2 ≤ m → P m → P (m + 1)) (n : ℕ) (hn : 2 ≤ n) :
    P n := by
  induction n, hn using Nat.le_induction
  · exact h2
  · rename_i m hm ih
    exact hs m hm ih

/-! ### R17. `apply Real.log_le_log` · goal: `log x ≤ log y` → `0 < x` and `x ≤ y` -/
example (x y : ℝ) (hx : 0 < x) (h : x ≤ y) : Real.log x ≤ Real.log y := by
  apply Real.log_le_log
  · exact hx
  · exact h

/-! ### R18. `gcongr` · goal: the same expression on both sides of `≤` → only the part that differs
If the fact about that part is in the context, `gcongr` uses it and no goal is left. -/
example (f : ℕ → ℝ) (m n : ℕ) (c : ℝ) (h : ∀ k, f k ≤ f (k + 1)) (hm : n = m + 1) :
    5 * f m / c ^ 2 ≤ 5 * f n / c ^ 2 := by
  gcongr
  rw [hm]
  exact h m

/-! ### R19. `positivity` · closes `0 ≤ e` or `0 < e`, from the shape of `e` and the context -/
example (n : ℕ) (c : ℝ) : 0 ≤ 3 * Real.log n / c ^ 2 := by
  positivity

/-! `0 < ↑n` needs a hypothesis about `n`: delete `hn` and `positivity` fails. -/
example (n : ℕ) (hn : 3 ≤ n) : (0 : ℝ) < n := by
  positivity

/-! A difference needs the comparison of its two terms: delete `h` and `positivity` fails. -/
example (a b : ℝ) (h : a < b) : 0 < b - a := by
  positivity

/-! ### R20. `rw [Nat.cast_add, Nat.cast_one]` · goal: `↑(m + 1)` → `↑m + 1` -/
example (m : ℕ) (P : ℝ → Prop) (h : P ((m : ℝ) + 1)) : P ((m + 1 : ℕ) : ℝ) := by
  rw [Nat.cast_add, Nat.cast_one]
  exact h

/-! `Nat.cast_le.mpr` goes the other way: from `ℕ` to `ℝ`, for an inequality. -/
example (m n : ℕ) (h : m ≤ n) : (m : ℝ) ≤ n := by
  apply Nat.cast_le.mpr
  exact h

/-! ## From the count to the regret -/

/-! ### R21. `mul_le_mul_of_nonneg_left h hc` · context gains `c * a ≤ c * b` -/
example (a b c : ℝ) (T : Prop) (h : a ≤ b) (hc : 0 < c) (g : c * a ≤ c * b → T) : T := by
  have h' := mul_le_mul_of_nonneg_left h hc.le
  exact g h'

/-! ### R22. `field_simp` · closes or simplifies an equation with fractions
It cancels `c` only if it can prove `c ≠ 0`; here `hc` in the context is enough. -/
example (a c : ℝ) (hc : 0 < c) : c * (a / c ^ 2) = a / c := by
  field_simp

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A count is positive because one element is known: R6 → R7 → R8 -/
example (n : ℕ) (hn : 4 ≤ n) : 1 ≤ ((Finset.range n).filter fun k => k * k = 9).card := by
  apply Finset.card_pos.mpr
  refine ⟨3, ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, by norm_num⟩

/-! ### W2. A switching rule read backwards: R10 → R9
A thermostat: `mode n = 0` (heater on) exactly when the temperature is at most the set point. -/
example (mode : ℕ → Fin 2) (temp set : ℕ → ℝ) (hrule : ∀ n, mode n = 0 ↔ temp n ≤ set n)
    (n : ℕ) (hoff : mode n = 1) : set n < temp n := by
  rw [← not_le]
  rw [← hrule n]
  rw [hoff]
  decide

/-! ### W3. Solve `x < √(a / n)` for `n`: R14 → R15 → R15 → R12 -/
example (a x n : ℝ) (hx : 0 < x) (hn : 0 < n) (h : x < √(a / n)) : n < a / x ^ 2 := by
  rw [Real.lt_sqrt hx.le] at h
  rw [lt_div_iff₀ hn] at h
  rw [lt_div_iff₀ (pow_pos hx 2)]
  linarith

/-! ### W4. Induction from 3 with an `if` in the step: R16, R4, R17, R19, R20
A counter that keeps its value or is set back to 0 stays below `log n + 1`. -/
example (f : ℕ → ℕ) (q : ℕ → Prop) [DecidablePred q] (h3 : f 3 = 1)
    (hf : ∀ n, f (n + 1) = if q n then 0 else f n) (n : ℕ) (hn : 3 ≤ n) :
    (f n : ℝ) ≤ Real.log n + 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [h3, Nat.cast_one]
    have hpos : 0 ≤ Real.log (3 : ℕ) := by positivity
    linarith
  | succ m hm ih =>
    have hlog : Real.log m ≤ Real.log (m + 1 : ℕ) := by
      apply Real.log_le_log
      · positivity
      · exact Nat.cast_le.mpr (Nat.le_succ m)
    rw [hf]
    split_ifs with hq
    · rw [Nat.cast_zero]
      positivity
    · linarith

end H226Guide
