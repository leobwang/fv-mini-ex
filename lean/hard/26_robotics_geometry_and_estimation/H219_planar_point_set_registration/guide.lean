/- Guide for H219 (Closed-form 2-D rigid registration).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became. An entry
that adds a fact has an arbitrary goal `G`, and `g : … → G` uses the new fact.
Part W: worked combinations on objects that are NOT the exercise's (a function `x` with sum 0, a quarter
turn, a square divided by a squared norm).
Assumed: Lean basics.
-/
import Mathlib

namespace H219Guide

/-! # Part R · Reference entries -/

/-! ## Definitions with a case split, and norms in ℂ -/

/-! ### R1. `rw [D]` · goal: the name `D` → its body
`simp only [D]` does the same for every copy, also under a `∑`. -/
noncomputable def D (z : ℂ) : ℂ := if z = 3 then 5 else z / 2
example (z : ℂ) (P : ℂ → Prop) (h : P (if z = 3 then 5 else z / 2)) : P (D z) := by
  rw [D]
  exact h

/-! ### R2. `split_ifs with h` · goal → one goal per branch; each gets its condition as `h` -/
example (z a b : ℂ) (P : ℂ → Prop) (ha : P a) (hb : P b) : P (if z = 3 then a else b) := by
  split_ifs with h
  · exact ha
  · exact hb

/-! ### R3. `norm_div`, `norm_mul` · goal: the norm of a quotient or product → norms of the parts -/
example (z w : ℂ) (P : ℝ → Prop) (h : P (‖z‖ / ‖w‖)) : P ‖z / w‖ := by
  rw [norm_div]
  exact h

example (z w : ℂ) (P : ℝ → Prop) (h : P (‖z‖ * ‖w‖)) : P ‖z * w‖ := by
  rw [norm_mul]
  exact h

/-! ### R4. `Complex.norm_conj` · `‖conj z‖ = ‖z‖` · goal
`(starRingEnd ℂ) z` is Lean's name for the complex conjugate `conj z`. -/
example (z : ℂ) (P : ℝ → Prop) (h : P ‖z‖) : P ‖(starRingEnd ℂ) z‖ := by
  rw [Complex.norm_conj]
  exact h

/-! ### R5. `Complex.norm_real`, `norm_norm` · goal: the norm of a norm that was cast into ℂ -/
example (z : ℂ) (P : ℝ → Prop) (h : P ‖z‖) : P ‖(‖z‖ : ℂ)‖ := by
  rw [Complex.norm_real]
  rw [norm_norm]
  exact h

/-! ### R6. `div_self`, `norm_ne_zero_iff` · goal: `a / a = 1` → `a ≠ 0`; `‖z‖ ≠ 0` → `z ≠ 0` -/
example (z : ℂ) (hz : ¬z = 0) : ‖z‖ / ‖z‖ = 1 := by
  apply div_self
  rw [norm_ne_zero_iff]
  exact hz

/-! ### R7. `norm_one`, `norm_zero` · goal: `‖1‖ → 1`, `‖0‖ → 0` -/
example (P : ℝ → ℝ → Prop) (h : P 1 0) : P ‖(1 : ℂ)‖ ‖(0 : ℂ)‖ := by
  rw [norm_one, norm_zero]
  exact h

/-! ## Sums with a constant part -/

/-! ### R8. `Nat.cast_ne_zero` · goal: `(n : ℂ) ≠ 0` → `n ≠ 0` in ℕ; `hn.ne'` proves that from `0 < n` -/
example (n : ℕ) (hn : 0 < n) : (n : ℂ) ≠ 0 := by
  rw [Nat.cast_ne_zero]
  exact hn.ne'

/-! ### R9. `simp only [h]` with `h : ∀ i, f i = g i` · goal: rewrites under `∑ i`, where `rw` cannot -/
example {n : ℕ} (f g : Fin n → ℂ) (hfg : ∀ i, f i = g i) (P : ℂ → Prop) (h : P (∑ i, g i)) :
    P (∑ i, f i) := by
  simp only [hfg]
  exact h

/-! ### R10. `Finset.sum_sub_distrib`, `Finset.sum_add_distrib` · goal: the sum of a difference or a sum → two sums -/
example {n : ℕ} (f g : Fin n → ℂ) (P : ℂ → Prop) (h : P (∑ i, f i - ∑ i, g i)) :
    P (∑ i, (f i - g i)) := by
  rw [Finset.sum_sub_distrib]
  exact h

example {n : ℕ} (f g : Fin n → ℝ) (P : ℝ → Prop) (h : P (∑ i, f i + ∑ i, g i)) :
    P (∑ i, (f i + g i)) := by
  rw [Finset.sum_add_distrib]
  exact h

/-! ### R11. `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`, `nsmul_eq_mul`
goal: a sum of `n` equal terms → `n * a` -/
example {n : ℕ} (a : ℂ) (P : ℂ → Prop) (h : P (n * a)) : P (∑ _i : Fin n, a) := by
  rw [Finset.sum_const]
  rw [Finset.card_univ, Fintype.card_fin]
  rw [nsmul_eq_mul]
  exact h

/-! ### R12. `mul_div_cancel₀` · `b ≠ 0 → b * (a / b) = a` · goal -/
example (a b : ℂ) (hb : b ≠ 0) (P : ℂ → Prop) (h : P a) : P (b * (a / b)) := by
  rw [mul_div_cancel₀ _ hb]
  exact h

/-! ### R13. `sub_self` · `a - a = 0` · goal (`rw` then closes `0 = 0` by itself) -/
example (a : ℂ) (P : ℂ → Prop) (h : P 0) : P (a - a) := by
  rw [sub_self]
  exact h

/-! ## Moving things out of a sum -/

/-! ### R14. `← Finset.mul_sum` · goal: a constant left factor leaves the sum (in ℝ and in ℂ) -/
example {n : ℕ} (a : ℂ) (f : Fin n → ℂ) (P : ℂ → Prop) (h : P (a * ∑ i, f i)) :
    P (∑ i, a * f i) := by
  rw [← Finset.mul_sum]
  exact h

/-! ### R15. `← Finset.sum_mul` · goal: a constant right factor leaves the sum -/
example {n : ℕ} (f : Fin n → ℂ) (w : ℂ) (P : ℂ → Prop) (h : P ((∑ i, f i) * w)) :
    P (∑ i, f i * w) := by
  rw [← Finset.sum_mul]
  exact h

/-! ### R16. `← Complex.re_sum` · goal: a sum of real parts → the real part of a sum -/
example {n : ℕ} (f : Fin n → ℂ) (P : ℝ → Prop) (h : P (∑ i, f i).re) : P (∑ i, (f i).re) := by
  rw [← Complex.re_sum]
  exact h

/-! ### R17. `zero_mul`, `Complex.zero_re`, `mul_zero`, `add_zero` · goal: a zero cross term disappears -/
example (a : ℝ) (w : ℂ) (P : ℝ → Prop) (h : P a) : P (a + 2 * (0 * w).re) := by
  rw [zero_mul]
  rw [Complex.zero_re]
  rw [mul_zero, add_zero]
  exact h
-- the zero on the right: another first lemma
example (z : ℂ) (P : ℝ → Prop) (h : P 0) : P (z * 0).re := by
  rw [mul_zero]
  rw [Complex.zero_re]
  exact h

/-! ## The square of a sum or a difference in ℂ -/

/-! ### R18. `Complex.sq_norm` · `‖z‖ ^ 2 = Complex.normSq z` · goal; `←` goes back -/
example (z : ℂ) (P : ℝ → Prop) (h : P (Complex.normSq z)) : P (‖z‖ ^ 2) := by
  rw [Complex.sq_norm]
  exact h

/-! ### R19. `Complex.normSq_add` · goal: the square of a sum → two squares and a cross term -/
example (z w : ℂ) (P : ℝ → Prop)
    (h : P (Complex.normSq z + Complex.normSq w + 2 * (z * (starRingEnd ℂ) w).re)) :
    P (Complex.normSq (z + w)) := by
  rw [Complex.normSq_add]
  exact h

/-! ### R20. `Complex.normSq_sub` · goal: the same for a difference; the cross term gets a minus -/
example (z w : ℂ) (P : ℝ → Prop)
    (h : P (Complex.normSq z + Complex.normSq w - 2 * (z * (starRingEnd ℂ) w).re)) :
    P (Complex.normSq (z - w)) := by
  rw [Complex.normSq_sub]
  exact h

/-! ### R21. `mul_assoc` · `a * b * c = a * (b * c)` · goal -/
example (a b c : ℂ) (P : ℂ → Prop) (h : P (a * (b * c))) : P (a * b * c) := by
  rw [mul_assoc]
  exact h

/-! ### R22. `rw [← S]` · goal: the body of a definition → its name -/
noncomputable def S {n : ℕ} (f : Fin n → ℂ) : ℂ := ∑ i, f i * f i
example {n : ℕ} (f : Fin n → ℂ) (P : ℂ → Prop) (h : P (S f)) : P (∑ i, f i * f i) := by
  rw [← S]
  exact h

/-! ## Conjugates, casts and fractions -/

/-! ### R23. `Complex.ofReal_ne_zero` · goal: `(r : ℂ) ≠ 0` → `r ≠ 0` in ℝ -/
example (r : ℝ) (hr : r ≠ 0) : (r : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]
  exact hr

/-! ### R24. `div_mul_eq_mul_div` · `a / b * c = a * c / b` · goal -/
example (a b c : ℂ) (P : ℂ → Prop) (h : P (a * c / b)) : P (a / b * c) := by
  rw [div_mul_eq_mul_div]
  exact h

/-! ### R25. `Complex.conj_mul'` · `conj z * z = ‖z‖ ^ 2` · goal; the norm is cast into ℂ -/
example (z : ℂ) (P : ℂ → Prop) (h : P ((‖z‖ : ℂ) ^ 2)) : P ((starRingEnd ℂ) z * z) := by
  rw [Complex.conj_mul']
  exact h

/-! ### R26. `sq`, `mul_div_cancel_left₀` · `b ≠ 0 → b * a / b = a` · goal: `b ^ 2 / b` → `b` -/
example (b : ℂ) (hb : b ≠ 0) (P : ℂ → Prop) (h : P b) : P (b ^ 2 / b) := by
  rw [sq]
  rw [mul_div_cancel_left₀ _ hb]
  exact h

/-! ### R27. `Complex.ofReal_re` · goal: the real part of a real cast → the real number -/
example (r : ℝ) (P : ℝ → Prop) (h : P r) : P (r : ℂ).re := by
  rw [Complex.ofReal_re]
  exact h

/-! ## Numbers and inequalities -/

/-! ### R28. `ring` · closes an identity of commutative rings; norms and sums are unknowns to it -/
example (a b c : ℝ) : a + 3 * 0 ^ 2 - b * c = a - c * b := by
  ring

/-! ### R29. `Complex.re_le_norm z : z.re ≤ ‖z‖` · context gains the fact -/
example (z : ℂ) (G : Prop) (g : z.re ≤ ‖z‖ → G) : G := by
  have h := Complex.re_le_norm z
  exact g h

/-! ### R30. `rw [norm_mul, hk, one_mul] at h` · context: a factor of norm 1 leaves the norm -/
example (k z : ℂ) (r : ℝ) (hk : ‖k‖ = 1) (h : r ≤ ‖k * z‖) (G : Prop) (g : r ≤ ‖z‖ → G) : G := by
  rw [norm_mul] at h
  rw [hk, one_mul] at h
  exact g h

/-! ### R31. `positivity` · closes `0 ≤ e` when every part of `e` is visibly nonnegative -/
example (n : ℕ) (z : ℂ) : 0 ≤ (n : ℝ) * ‖z‖ ^ 4 := by
  positivity

/-! ### R32. `linarith` · closes a goal that follows from linear facts in the context -/
example (a b s r : ℝ) (h1 : r ≤ b) (h2 : 0 ≤ s) : a - 3 * b ≤ a - 3 * r + s := by
  linarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A cross term that sums to zero: R10, R14, R16, R15, `rw [hx]`, R17 -/
example {n : ℕ} (s : Fin n → ℝ) (x : Fin n → ℂ) (w : ℂ) (hx : ∑ i, x i = 0) :
    ∑ i, (s i + 7 * (x i * w).re) = ∑ i, s i := by
  rw [Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  rw [← Complex.re_sum]
  rw [← Finset.sum_mul]
  rw [hx]
  rw [zero_mul, Complex.zero_re, mul_zero, add_zero]

/-! ### W2. A square of a difference with a quarter turn `I`: R18, R20, back with R18, then R3
The last step also uses `Complex.norm_I`, which says `‖Complex.I‖ = 1`.
`rw [Complex.sq_norm]` turns every copy of the first square it meets, so go back with `←` once per
square. -/
example (z w : ℂ) :
    ‖z - Complex.I * w‖ ^ 2
      = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * (starRingEnd ℂ) (Complex.I * w)).re := by
  rw [Complex.sq_norm]
  rw [Complex.normSq_sub]
  rw [← Complex.sq_norm, ← Complex.sq_norm]
  rw [norm_mul, Complex.norm_I, one_mul]

/-! ### W3. A quotient of a square by a squared norm: R25, R6, R23 -/
example (z : ℂ) (hz : ¬z = 0) : (starRingEnd ℂ) z * z / (‖z‖ : ℂ) ^ 2 = 1 := by
  rw [Complex.conj_mul']
  apply div_self
  apply pow_ne_zero
  rw [Complex.ofReal_ne_zero]
  rw [norm_ne_zero_iff]
  exact hz

end H219Guide
