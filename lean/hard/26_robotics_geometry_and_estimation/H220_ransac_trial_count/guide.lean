/- Guide for H220 (How many RANSAC iterations are enough).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became. In an
entry that changes the context, `g` plays that role and the goal is `G`.
Part W: worked combinations on objects that are NOT the exercise's (PIN codes, a cooling cup).
Assumed: Lean basics.
-/
import Mathlib

open Finset

namespace H220Guide

/-! # Part R · Reference entries -/

/-! ## Counting: from a filter to a product of sets -/

/-! ### R1. `ext x` on finsets · goal `s = t` → context gains `x`, goal is "same members" -/
example {α : Type} (s t : Finset α) (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  ext x
  exact h x

/-! ### R2. `simp only [mem_filter, mem_univ, true_and]` · goal: member of a filter → the condition -/
example {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (x : α) (P : Prop → Prop)
    (h : P (p x)) : P (x ∈ univ.filter p) := by
  simp only [mem_filter, mem_univ, true_and]
  exact h

/-! ### R3. `Fintype.mem_piFinset` · goal: `f ∈ piFinset t` → every value `f a` lies in `t a` -/
example {α : Type} (n : ℕ) (t : Fin n → Finset α) (f : Fin n → α) (P : Prop → Prop)
    (h : P (∀ a, f a ∈ t a)) : P (f ∈ Fintype.piFinset t) := by
  rw [Fintype.mem_piFinset]
  exact h

/-! ### R4. `Fintype.card_piFinset_const` · goal: number of functions with all values in `s` → a power -/
example {α : Type} (s : Finset α) (n : ℕ) (P : ℕ → Prop) (h : P (s.card ^ n)) :
    P (Fintype.piFinset fun _ : Fin n => s).card := by
  rw [Fintype.card_piFinset_const]
  exact h

/-! ## Counting the complement -/

/-! ### R5. `mem_compl` · goal: member of `sᶜ` → not a member of `s` -/
example {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) (x : α) (P : Prop → Prop)
    (h : P (x ∉ s)) : P (x ∈ sᶜ) := by
  rw [mem_compl]
  exact h

/-! ### R6. `rw [d]` · goal: the defined name `d` with its arguments → its body -/
def big (n : ℕ) : Prop := 100 < n
example (n : ℕ) (P : Prop → Prop) (h : P (100 < n)) : P (big n) := by
  rw [big]
  exact h

/-! ### R7. `not_exists` · goal: `¬` moves inside `∃`, which becomes `∀` -/
example {α : Type} (p : α → Prop) (P : Prop → Prop) (h : P (∀ x, ¬p x)) : P (¬∃ x, p x) := by
  rw [not_exists]
  exact h

/-! ### R8. `card_compl` · goal: size of a complement → size of the type minus size of the set -/
example {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) (P : ℕ → Prop)
    (h : P (Fintype.card α - s.card)) : P sᶜ.card := by
  rw [card_compl]
  exact h

/-! ### R9. `Fintype.card_pi_const` · goal: number of functions `Fin n → α` → a power -/
example {α : Type} [Fintype α] (n : ℕ) (P : ℕ → Prop) (h : P (Fintype.card α ^ n)) :
    P (Fintype.card (Fin n → α)) := by
  rw [Fintype.card_pi_const]
  exact h

/-! ### R10. `Fintype.card_fin` · goal: `Fin n` has `n` elements -/
example (n : ℕ) (P : ℕ → Prop) (h : P n) : P (Fintype.card (Fin n)) := by
  rw [Fintype.card_fin]
  exact h

/-! ## From counts in `ℕ` to an equation in `ℝ` -/

/-! ### R11. `card_filter_add_card_filter_not` · context gains "with `p` + without `p` = all" -/
example {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (G : Prop)
    (g : (univ.filter p).card + (univ.filter fun x => ¬p x).card = (univ : Finset α).card → G) :
    G := by
  have hs := card_filter_add_card_filter_not (s := univ) p
  exact g hs

/-! ### R12. `card_univ` · goal: size of `univ` → `Fintype.card` -/
example {α : Type} [Fintype α] (P : ℕ → Prop) (h : P (Fintype.card α)) :
    P (univ : Finset α).card := by
  rw [card_univ]
  exact h

/-! ### R13. `card_finset_fin_le s` · context gains `s.card ≤ n` for a set `s` of elements of `Fin n` -/
example (n : ℕ) (s : Finset (Fin n)) (G : Prop) (g : s.card ≤ n → G) : G := by
  have h := card_finset_fin_le s
  exact g h

/-! ### R14. `Nat.pow_le_pow_left h n` · context gains `a ^ n ≤ b ^ n` -/
example (a b n : ℕ) (h : a ≤ b) (G : Prop) (g : a ^ n ≤ b ^ n → G) : G := by
  have hle := Nat.pow_le_pow_left h n
  exact g hle

/-! ### R15. `congrArg (Nat.cast : ℕ → ℝ) h` · context gains the equation `h`, cast to `ℝ` -/
example (a b : ℕ) (h : a = b) (G : Prop) (g : (a : ℝ) = (b : ℝ) → G) : G := by
  have hr := congrArg (Nat.cast : ℕ → ℝ) h
  exact g hr

/-! ### R16. `push_cast [Nat.cast_sub h]` · goal: `↑` moves inside `+`, `^` and (given `h`) `-` -/
example (a b n : ℕ) (h : b ≤ a) (P : ℝ → Prop) (h' : P (((a : ℝ) - (b : ℝ)) ^ n)) :
    P (((a - b) ^ n : ℕ) : ℝ) := by
  push_cast [Nat.cast_sub h]
  exact h'

/-! ### R17. `eq_sub_of_add_eq` · context gains `a = c - b` from `a + b = c` -/
example (a b c : ℝ) (h : a + b = c) (G : Prop) (g : a = c - b → G) : G := by
  have ha := eq_sub_of_add_eq h
  exact g ha

/-! ## Fractions -/

/-! ### R18. `sub_div` · goal: one fraction → two fractions -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a / c - b / c)) : P ((a - b) / c) := by
  rw [sub_div]
  exact h

/-! ### R19. `div_self` · goal: `a / a` → `1`, plus the side goal `a ≠ 0` -/
example (a : ℝ) (ha : a ≠ 0) (P : ℝ → Prop) (h : P 1) : P (a / a) := by
  rw [div_self]
  exact h
  exact ha

/-! ### R20. `positivity` · closes `0 < e`, `0 ≤ e` and `e ≠ 0`; reads `0 < a` from the context -/
example (a : ℕ) (n : ℕ) (ha : 0 < a) : (a : ℝ) ^ n ≠ 0 := by
  positivity

/-! ### R21. `← div_pow` · goal: a quotient of powers → a power of the quotient -/
example (a b : ℝ) (n : ℕ) (P : ℝ → Prop) (h : P ((a / b) ^ n)) : P (a ^ n / b ^ n) := by
  rw [← div_pow]
  exact h

/-! ## Logarithms -/

/-! ### R22. `Real.log_neg` · context gains `Real.log x < 0`, for `x` between 0 and 1 -/
example (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (G : Prop) (g : Real.log x < 0 → G) : G := by
  have hneg := Real.log_neg h0 h1
  exact g hneg

/-! ### R23. `div_le_iff_of_neg` · hypothesis: multiply by a NEGATIVE `c`; the sides trade places -/
example (a b c : ℝ) (hc : c < 0) (G : Prop) (g : b * c ≤ a → G) (h : a / c ≤ b) : G := by
  rw [div_le_iff_of_neg hc] at h
  exact g h

/-! ### R24. `← Real.log_pow` · goal: a factor in front of a logarithm → an exponent inside it -/
example (n : ℕ) (x : ℝ) (P : ℝ → Prop) (h : P (Real.log (x ^ n))) : P (n * Real.log x) := by
  rw [← Real.log_pow]
  exact h

/-! ### R25. `Real.log_le_log_iff` · hypothesis: compare logarithms → compare the numbers -/
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (G : Prop) (g : x ≤ y → G)
    (h : Real.log x ≤ Real.log y) : G := by
  rw [Real.log_le_log_iff hx hy] at h
  exact g h

/-! ### R26. `linarith` · closes a linear (in)equality over `ℝ` that follows from the context -/
example (a b : ℝ) (h : a ≤ 1 - b) : b ≤ 1 - a := by
  linarith

/-! ## Side conditions -/

/-! ### R27. `omega` · closes a linear (in)equality or `≠` over `ℕ` that follows from the context -/
example (a b : ℕ) (h : a < b) : b ≠ 0 := by
  omega

/-! ### R28. `div_lt_one` · goal: `a / b < 1` → `a < b`, given `0 < b` -/
example (a b : ℝ) (hb : 0 < b) (h : a < b) : a / b < 1 := by
  rw [div_lt_one hb]
  exact h

/-! ### R29. `exact_mod_cast h` · closes the goal when it equals `h` up to casts -/
example (a b : ℕ) (h : a < b) : (a : ℝ) < (b : ℝ) := by
  exact_mod_cast h

/-! ### R30. `pow_pos`, `pow_lt_one₀` · context gains bounds on a power of a number between 0 and 1 -/
example (a : ℝ) (n : ℕ) (h0 : 0 < a) (h1 : a < 1) (hn : n ≠ 0) (G : Prop)
    (g : 0 < a ^ n → a ^ n < 1 → G) : G := by
  have hpos := pow_pos h0 n
  have hlt := pow_lt_one₀ h0.le h1 hn
  exact g hpos hlt

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. PIN codes of `d` digits without the digit 0: R1, R2, R3, R5, then R4, R8, R10 -/
example (d : ℕ) : (univ.filter fun c : Fin d → Fin 10 => ∀ i, c i ≠ 0).card = (10 - 1) ^ d := by
  have h : (univ.filter fun c : Fin d → Fin 10 => ∀ i, c i ≠ 0) =
      Fintype.piFinset fun _ => ({0} : Finset (Fin 10))ᶜ := by
    ext c
    simp only [mem_filter, mem_univ, true_and]
    rw [Fintype.mem_piFinset]
    simp only [mem_compl, mem_singleton]
  rw [h, Fintype.card_piFinset_const]
  rw [card_compl]
  rw [Fintype.card_fin, card_singleton]

/-! ### W2. A count with a subtraction, moved to `ℝ`: R15, R16, R17 -/
example (a b c : ℕ) (hle : b ≤ c) (hs : a + (c - b) ^ 2 = c ^ 2) :
    (a : ℝ) = (c : ℝ) ^ 2 - ((c : ℝ) - (b : ℝ)) ^ 2 := by
  have hr := congrArg (Nat.cast : ℕ → ℝ) hs
  push_cast [Nat.cast_sub hle] at hr
  exact eq_sub_of_add_eq hr

/-! ### W3. One fraction simplified: R18, R19 with R20, R21 -/
example (a b : ℝ) (ha : 0 < a) : (a ^ 3 - b ^ 3) / a ^ 3 = 1 - (b / a) ^ 3 := by
  rw [sub_div]
  rw [div_self (by positivity)]
  rw [← div_pow]

/-! ### W4. A cup keeps 9/10 of its excess heat each minute; when is 1/100 left? R22 → R25 -/
example (k : ℕ) (h : Real.log (1 / 100) / Real.log (9 / 10) ≤ k) :
    (9 / 10 : ℝ) ^ k ≤ 1 / 100 := by
  have hneg : Real.log (9 / 10) < 0 := Real.log_neg (by norm_num) (by norm_num)
  rw [div_le_iff_of_neg hneg] at h
  rw [← Real.log_pow] at h
  rw [Real.log_le_log_iff (by positivity) (by norm_num)] at h
  exact h

/-! ### W5. Subtraction in `ℕ` stops at 0, so R16 needs its hypothesis -/
example : ((3 - 5 : ℕ) : ℝ) = 0 ∧ ((3 : ℝ) - (5 : ℝ)) = -2 := by
  norm_num

end H220Guide
