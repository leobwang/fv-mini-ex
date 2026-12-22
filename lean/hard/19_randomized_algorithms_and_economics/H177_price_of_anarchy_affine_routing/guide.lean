/- Guide for H177 (Selfish routing: price of anarchy 4/3).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Entries that act on a hypothesis use a goal `G : Prop`, which does not change, and a `g` to finish.
Part W: worked combinations on objects that are NOT the exercise's (exam scores, bills, two-day trips).
Assumed: Lean basics.
-/
import Mathlib

namespace H177Guide

/-! # Part R · Reference entries -/

/-! ## A sum of 1 has a positive term -/

/-- The guide's own definition: two amounts that are fine to spend together. -/
def Budget (x y : ℝ) : Prop := 0 ≤ x ∧ x + y = 10

/-! ### R1. `obtain ⟨h1, h2⟩ := h` · context: a defined `∧` → its parts -/
example (x y : ℝ) (G : Prop) (h : Budget x y) (g : 0 ≤ x → x + y = 10 → G) : G := by
  obtain ⟨h1, h2⟩ := h
  exact g h1 h2

/-! ### R2. `by_contra h` · goal and context: assume the negation, prove `False` -/
example (A : Prop) (hA : ¬¬A) : A := by
  by_contra h
  exact hA h

/-! ### R3. `push Not at h` · context: moves `¬` inwards, `¬∃` → `∀ ¬`, `¬(x < y)` → `y ≤ x` -/
example {ι : Type} (s : ι → ℝ) (G : Prop) (h : ¬∃ k, 5 < s k) (g : (∀ k, s k ≤ 5) → G) : G := by
  push Not at h
  exact g h

/-! ### R4. `Finset.sum_nonpos` · context: if every term is `≤ 0`, the sum is `≤ 0` -/
example {ι : Type} [Fintype ι] (s : ι → ℝ) (G : Prop) (h : ∀ i, s i ≤ 0)
    (g : ∑ i, s i ≤ 0 → G) : G := by
  have hs : ∑ i, s i ≤ 0 := Finset.sum_nonpos fun i _ => h i
  exact g hs

/-! ### R5. `linarith` · closes a goal that follows from the hypotheses by linear arithmetic -/
example (x y z : ℝ) (h1 : x ≤ y + 1 / 5 * z) (h2 : z ≤ x) : x ≤ 5 / 4 * y := by
  linarith

/-! ## Comparing two sums -/

/-! ### R6. `obtain ⟨k, hk⟩ := e` · context: an `∃` → a witness and its property -/
example {ι : Type} (A : ι → Prop) (G : Prop) (e : ∃ k, A k) (g : ∀ k, A k → G) : G := by
  obtain ⟨k, hk⟩ := e
  exact g k hk

/-- The guide's own definition: the total of a list of bills. -/
def total {n : ℕ} (s : Fin n → ℝ) : ℝ := ∑ i, s i

/-! ### R7. `unfold D` · goal: the name `D` → its body -/
example {n : ℕ} (s : Fin n → ℝ) (P : ℝ → Prop) (h : P (∑ i, s i)) : P (total s) := by
  unfold total
  exact h

/-! ### R8. `apply Finset.sum_le_sum` · goal: `≤` between two sums → `≤` between their terms -/
example {ι : Type} [Fintype ι] (s t : ι → ℝ) (h : ∀ i ∈ Finset.univ, s i ≤ t i) :
    ∑ i, s i ≤ ∑ i, t i := by
  apply Finset.sum_le_sum
  exact h

/-! ### R9. `intro i _` · goal and context: names `i`; `_` skips the name of `i ∈ Finset.univ` -/
example {ι : Type} [Fintype ι] (s t : ι → ℝ) (h : ∀ i, s i ≤ t i) :
    ∀ i ∈ Finset.univ, s i ≤ t i := by
  intro i _
  exact h i

/-! ### R10. `rcases h.eq_or_lt with h0 | hpos` · goal list: `0 ≤ x` → case `0 = x`, case `0 < x` -/
example (x : ℝ) (G : Prop) (h : 0 ≤ x) (g0 : 0 = x → G) (g1 : 0 < x → G) : G := by
  rcases h.eq_or_lt with h0 | hpos
  · exact g0 h0
  · exact g1 hpos

/-! ### R11. `rw [← h0]`, `rw [zero_mul]` · goal: `x` → `0`, then `0 * y` → `0` -/
example (x y : ℝ) (P : ℝ → Prop) (h0 : 0 = x) (h : P 0) : P (x * y) := by
  rw [← h0]
  rw [zero_mul]
  exact h

/-! ### R12. `mul_le_mul_of_nonneg_left` · closes `w * x ≤ w * y` from `x ≤ y` and `0 ≤ w` -/
example (w x y : ℝ) (hxy : x ≤ y) (hw : 0 ≤ w) : w * x ≤ w * y := by
  exact mul_le_mul_of_nonneg_left hxy hw

/-! ### R13. `rw [← Finset.sum_mul] at h` · context: a common right factor moves out of the sum -/
example {ι : Type} [Fintype ι] (w : ι → ℝ) (M : ℝ) (P : ℝ → Prop) (G : Prop)
    (h : P (∑ i, w i * M)) (g : P ((∑ i, w i) * M) → G) : G := by
  rw [← Finset.sum_mul] at h
  exact g h

/-! ### R14. `rw [hs, one_mul] at h` · context: a sum known to be 1 disappears as a factor -/
example {ι : Type} [Fintype ι] (w : ι → ℝ) (M : ℝ) (P : ℝ → Prop) (G : Prop)
    (hs : ∑ i, w i = 1) (h : P ((∑ i, w i) * M)) (g : P M → G) : G := by
  rw [hs] at h
  rw [one_mul] at h
  exact g h

/-! ## Inequalities with products -/

/-! ### R15. `nlinarith [e]` · closes a goal that is linear once `e` is multiplied out -/
example (b x y : ℝ) (e : 0 ≤ b * (x - y) ^ 2) : 2 * (b * x * y) ≤ b * x ^ 2 + b * y ^ 2 := by
  nlinarith [e]

/-! ### R16. `mul_nonneg`, `sq_nonneg` · context: facts to use as hints -/
example (b x : ℝ) (G : Prop) (hb : 0 ≤ b) (g : 0 ≤ b * x ^ 2 → G) : G := by
  have e := mul_nonneg hb (sq_nonneg x)
  exact g e

/-! ## Making one sum out of several -/

/-! ### R17. `rw [Finset.mul_sum]` · goal: a constant factor moves into the sum -/
example {ι : Type} [Fintype ι] (s : ι → ℝ) (r : ℝ) (P : ℝ → Prop) (h : P (∑ i, r * s i)) :
    P (r * ∑ i, s i) := by
  rw [Finset.mul_sum]
  exact h

/-! ### R18. `rw [← Finset.sum_add_distrib]` · goal: a sum plus a sum → one sum -/
example {ι : Type} [Fintype ι] (s t : ι → ℝ) (P : ℝ → Prop) (h : P (∑ i, (s i + t i))) :
    P (∑ i, s i + ∑ i, t i) := by
  rw [← Finset.sum_add_distrib]
  exact h

/-! ## Concrete vectors with two entries -/

/-! ### R19. `refine ⟨⟨?_, ?_⟩, ?_⟩` · goal list: nested `∧`, also behind a definition -/
example (x y : ℝ) (C : Prop) (h1 : 0 ≤ x) (h2 : x + y = 10) (hC : C) : Budget x y ∧ C := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  exacts [h1, h2, hC]

/-! ### R20. `fin_cases i` · goal list: one goal per value of `i : Fin 2` -/
example (x y : ℝ) (P : ℝ → Prop) (h0 : P x) (h1 : P y) (i : Fin 2) : P (![x, y] i) := by
  fin_cases i
  exacts [h0, h1]

/-! ### R21. `rw [Fin.sum_univ_two]` · goal: a sum over `Fin 2` → two terms -/
example (s : Fin 2 → ℝ) (P : ℝ → Prop) (h : P (s 0 + s 1)) : P (∑ i, s i) := by
  rw [Fin.sum_univ_two]
  exact h

/-- The guide's own definition: distance = speed times hours, on day `i`. -/
def dist {n : ℕ} (v t : Fin n → ℝ) (i : Fin n) : ℝ := v i * t i

/-! ### R22. `norm_num [D]` · closes: unfolds `D`, reads the entries of `![x, y]`, computes -/
example : dist ![3, 4] ![1 / 3, 2] 0 < dist ![3, 4] ![1 / 3, 2] 1 := by
  norm_num [dist]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A weighted average of scores is at most `M` if every score is: R8, R9, R12, R13, R14 -/
example {n : ℕ} (w score : Fin n → ℝ) (M : ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hM : ∀ i, score i ≤ M) : ∑ i, w i * score i ≤ M := by
  have h : ∑ i, w i * score i ≤ ∑ i, w i * M := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hM i) (hw i)
  rw [← Finset.sum_mul] at h
  rw [hs, one_mul] at h
  exact h

/-! ### W2. Finding the hint for `nlinarith`: right side minus left side is `b * (3 * x - y) ^ 2` -/
example (b x y : ℝ) (hb : 0 ≤ b) : 6 * (b * x * y) ≤ 9 * (b * x ^ 2) + b * y ^ 2 := by
  have e := mul_nonneg hb (sq_nonneg (3 * x - y))
  nlinarith [e]

/-! ### W3. A termwise bound, summed: R17, R18, R8, R9 -/
example {n : ℕ} (s t u : Fin n → ℝ) (h : ∀ i, s i ≤ t i + 2 * u i) :
    ∑ i, s i ≤ ∑ i, t i + 2 * ∑ i, u i := by
  rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact h i

/-! ### W4. Checking a concrete two-day trip: R20, R21, R22 -/
example : ∀ i, 1 ≤ dist ![3, 4] ![1 / 3, 2] i := by
  intro i
  fin_cases i
  all_goals norm_num [dist]

example : ∑ i, dist ![3, 4] ![1 / 3, 2] i = 9 := by
  rw [Fin.sum_univ_two]
  norm_num [dist]

end H177Guide
