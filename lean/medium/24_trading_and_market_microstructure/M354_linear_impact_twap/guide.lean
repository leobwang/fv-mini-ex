/- Guide for M354 (Optimal execution under linear impact: TWAP minimises cost).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use `induction n with | zero => ?_ | succ n ih => ?_` so that both cases show up as
goals in the infoview; in a proof you put the tactics right after each `=>`.
The guide's own objects, which are NOT the exercise's:
  `tot`    the sum of `f t` over the first `n` steps (R3);
  `gap`    a telescoping sum of increments `f (t + 1) - f t` (Part W).
Part W: worked combinations on these objects and on constant sums.
Assumed: Lean basics (E001–E033), `ring` and `linarith`.
-/
import Mathlib

open Finset

namespace M354Guide

/-- The sum of `f t` over the steps `t = 0, …, n-1`. -/
noncomputable def tot (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ t ∈ range n, f t

/-! # Part R · Reference entries -/

/-! ## Induction on the number of steps -/

/-! ### R1. `induction n with | zero => ?_ | succ n ih => ?_` · goal list, context
One goal for `0` and one for `n + 1`; in the second, `ih` is the statement for `n`. -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ n, P n → P (n + 1)) (N : ℕ) : P N := by
  induction N with | zero => ?_ | succ n ih => ?_
  · exact h0
  · exact hs n ih

/-! ### R2. `Finset.sum_range_zero` · `∑ x ∈ range 0, f x = 0` · goal
`simp` applies it by itself; in the exercise `simp [cost]` closes the `zero` case with it. -/
example {β : Type} [AddCommMonoid β] (f : ℕ → β) (P : β → Prop) (h : P 0) :
    P (∑ x ∈ range 0, f x) := by
  rw [Finset.sum_range_zero]
  exact h

/-! ### R3. `simp only [d] at h ⊢` · a hypothesis and the goal: the name `d` → its body, in both -/
example (f : ℕ → ℝ) (n : ℕ) (P Q : ℝ → Prop) (h : P (tot f n))
    (hg : P (∑ t ∈ range n, f t) → Q (∑ t ∈ range (n + 1), f t)) : Q (tot f (n + 1)) := by
  simp only [tot] at h ⊢
  exact hg h

/-! ### R4. `Finset.sum_range_succ` · `∑ x ∈ range (n + 1), f x = ∑ x ∈ range n, f x + f n` · goal
The last term is split off. An inner sum over `range t` is left alone (`t` is not of the form
`_ + 1`), and in the split-off term it becomes a sum over `range n`. -/
example (f : ℕ → ℝ) (n : ℕ) (P : ℝ → Prop)
    (h : P (∑ t ∈ range n, ∑ s ∈ range t, f s + ∑ s ∈ range n, f s)) :
    P (∑ t ∈ range (n + 1), ∑ s ∈ range t, f s) := by
  rw [Finset.sum_range_succ]
  exact h

/-! ## Splitting off the empty case -/

/-! ### R5. `rcases Nat.eq_zero_or_pos n with rfl | hn` · goal list, context
`Nat.eq_zero_or_pos n : n = 0 ∨ 0 < n`. In the first goal `rfl` replaces `n` by `0` everywhere; in
the second, `hn : n > 0` is added (Lean prints `0 < n` as `n > 0`). -/
example (n : ℕ) (P : ℕ → Prop) (h0 : P 0) (hpos : 0 < n → P n) : P n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact h0
  · exact hpos hn

/-! ## Constant sums and casts -/

/-! ### R6. `exact_mod_cast h` · closes a goal that is `h` up to casts (`ℕ` → `ℝ` here) -/
example (n : ℕ) (hn : 0 < n) : (0 : ℝ) < n := by
  exact_mod_cast hn

/-! ### R7. `Finset.sum_const` · `∑ _x ∈ s, c = #s • c` · goal: a sum of a constant
`#s` is the number of elements of `s`, and `k • c` is `c` added `k` times. -/
example (c : ℝ) (n : ℕ) (P : ℝ → Prop) (h : P (#(range n) • c)) : P (∑ _t ∈ range n, c) := by
  rw [Finset.sum_const]
  exact h

/-! ### R8. `Finset.card_range` · `#(range n) = n` · goal -/
example (c : ℝ) (n : ℕ) (P : ℝ → Prop) (h : P (n • c)) : P (#(range n) • c) := by
  rw [Finset.card_range]
  exact h

/-! ### R9. `nsmul_eq_mul` · `k • a = ↑k * a` · goal: repeated addition → a product with a cast -/
example (c : ℝ) (n : ℕ) (P : ℝ → Prop) (h : P (↑n * c)) : P (n • c) := by
  rw [nsmul_eq_mul]
  exact h

/-! ### R10. `field_simp` · clears denominators; closes the goal when what is left is a ring identity
It needs to know the denominator is not zero: a hypothesis `hn : 0 < ↑n` (or `↑n ≠ 0`) in the context
is enough. -/
example (x : ℝ) (n : ℕ) (hn : (0 : ℝ) < n) : ↑n * (x / ↑n) ^ 3 = x ^ 3 / ↑n ^ 2 := by
  field_simp

/-! ## Cauchy-Schwarz and inequalities -/

/-! ### R11. `sq_sum_le_card_mul_sum_sq` · `(∑ i ∈ s, f i) ^ 2 ≤ ↑(#s) * ∑ i ∈ s, f i ^ 2` · context
Cauchy-Schwarz on a finite sum. `s` and `f` are implicit; pass them by name:
`sq_sum_le_card_mul_sum_sq (s := …) (f := …)`. -/
example (s : Finset ℕ) (f : ℕ → ℝ) (G : Prop)
    (hg : (∑ i ∈ s, f i) ^ 2 ≤ ↑(#s) * ∑ i ∈ s, f i ^ 2 → G) : G := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  exact hg h

/-! ### R12. `rw [l₁, l₂] at h` · context: the hypothesis `h` is rewritten, left to right, in order -/
example (f : ℕ → ℝ) (n : ℕ) (Y : ℝ) (hs : ∑ i ∈ range n, f i = Y)
    (h : (∑ i ∈ range n, f i) ^ 2 ≤ ↑(#(range n)) * ∑ i ∈ range n, f i ^ 2) (G : Prop)
    (hg : Y ^ 2 ≤ ↑n * ∑ i ∈ range n, f i ^ 2 → G) : G := by
  rw [Finset.card_range, hs] at h
  exact hg h

/-! ### R13. `div_le_iff₀` · `0 < c → (a / c ≤ b ↔ a ≤ b * c)` · goal: the division is gone
Write `rw [div_le_iff₀ hc]` with `hc : 0 < c`. -/
example (a b c : ℝ) (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  rw [div_le_iff₀ hc]
  exact h

/-! ### R14. `mul_le_mul_of_nonneg_left` · `b ≤ c → 0 ≤ a → a * b ≤ a * c` · context
`a` appears only in the conclusion, so the second argument must say which `a`: give it with a type,
`(by linarith : (0 : ℝ) ≤ k - m)`. -/
example (b c k m : ℝ) (hbc : b ≤ c) (hmk : m < k) (G : Prop)
    (hg : (k - m) * b ≤ (k - m) * c → G) : G := by
  have h := mul_le_mul_of_nonneg_left hbc (by linarith : (0 : ℝ) ≤ k - m)
  exact hg h

/-! ### R15. `rw [L, L]` with your own theorem `L : ∀ n, F n = A n` · goal: each `rw` replaces one
instance. The first `rw [L]` fixes `n` from the first match and rewrites only that; the second
`rw [L]` takes the next one. -/
example (F A : ℕ → ℝ) (L : ∀ n, F n = A n) (P : ℝ → ℝ → Prop) (h : P (A 2) (A 3)) :
    P (F 2) (F 3) := by
  rw [L]
  rw [L]
  exact h

/-! ### R16. `linarith` with products · it multiplies out products, then treats each product of
unknowns (`k * a`, `m * b`) as one atom
So `(k - m / 2) * a ≤ (k - m / 2) * b` counts as `k * a - m * a / 2 ≤ k * b - m * b / 2`. -/
example (a b k m : ℝ) (h : (k - m / 2) * a ≤ (k - m / 2) * b) :
    m * (1 - a) / 2 + k * a ≤ m * (1 - b) / 2 + k * b := by
  linarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- The increments `f (t + 1) - f t` over the steps `t = 0, …, n-1`, added up. -/
noncomputable def gap (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ t ∈ range n, (f (t + 1) - f t)

/-! ### W1. A telescoping sum by induction on the number of steps: R1, R2; then in `succ`
R3 with R4 in `ih` and the goal, `rw [ih]`, `ring`. -/
example (f : ℕ → ℝ) (n : ℕ) : gap f n = f n - f 0 := by
  induction n with | zero => ?_ | succ n ih => ?_
  · simp [gap]
  simp only [gap, Finset.sum_range_succ] at ih ⊢
  rw [ih]
  ring

/-! ### W2. A sum of equal terms: R7, R8, R9 in one `simp only`, then R10 -/
example (Y : ℝ) (n : ℕ) (hn : (0 : ℝ) < n) : ∑ _t ∈ range n, (Y / n) ^ 3 = Y ^ 3 / n ^ 2 := by
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-! ### W3. Cauchy-Schwarz with a known total: R11, R12, then R13 and `linarith` -/
example (w : ℕ → ℝ) (n : ℕ) (hn : (0 : ℝ) < n) (hs : ∑ i ∈ range n, w i = 6) :
    36 / (n : ℝ) ≤ ∑ i ∈ range n, w i ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := range n) (f := w)
  rw [Finset.card_range, hs] at h
  rw [div_le_iff₀ hn]
  linarith

end M354Guide
