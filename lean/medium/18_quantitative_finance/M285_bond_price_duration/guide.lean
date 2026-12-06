/- Guide for M285 (Bond price, yield and Macaulay duration).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
In an entry that adds a fact to the context, `G` is any goal and `k` only uses the new fact.
The guide's own objects, which are NOT the exercise's:
  `rebate x`   the function `x ↦ 3 / (2 + x) ^ 2`;
  `toll x`     the function `x ↦ 2 / x + 1 / x ^ 3`.
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), and M277 (`unfold`, `intro`, `obtain`, `refine ⟨…, ?_⟩`,
`linarith`). See also E044 (`gcongr`), E045 (`field_simp`), E105 (`HasDerivAt`).
-/
import Mathlib

namespace M285Guide

/-- The function `x ↦ 3 / (2 + x) ^ 2`. -/
noncomputable def rebate (x : ℝ) : ℝ := 3 / (2 + x) ^ 2

/-- The function `x ↦ 2 / x + 1 / x ^ 3`. -/
noncomputable def toll (x : ℝ) : ℝ := 2 / x + 1 / x ^ 3

/-! # Part R · Reference entries -/

/-! ## Building a derivative fact from pieces
`HasDerivAt f f' x` says: the function `f : ℝ → ℝ` has derivative `f'` at the point `x`. -/

/-! ### R1. `hasDerivAt_const x a` · context gains: a constant function has derivative 0 -/
example (x a : ℝ) (G : Prop) (k : HasDerivAt (fun _ : ℝ => a) 0 x → G) : G := by
  have h := hasDerivAt_const x a
  exact k h

/-! ### R2. `hasDerivAt_id' x` · context gains: `fun x => x` has derivative 1 -/
example (x : ℝ) (G : Prop) (k : HasDerivAt (fun x : ℝ => x) 1 x → G) : G := by
  have h := hasDerivAt_id' x
  exact k h

/-! ### R3. `hf.const_add a` · from `f`'s derivative, the derivative of `a + f x` (the same) -/
example (f : ℝ → ℝ) (f' x a : ℝ) (hf : HasDerivAt f f' x) (G : Prop)
    (k : HasDerivAt (fun x => a + f x) f' x → G) : G := by
  have h := hf.const_add a
  exact k h

/-! ### R4. `hf.fun_pow n` · power rule: the derivative of `f x ^ n` is `n * f x ^ (n - 1) * f'`
`n - 1` is subtraction in `ℕ`, where `0 - 1 = 0`. -/
example (f : ℝ → ℝ) (f' x : ℝ) (n : ℕ) (hf : HasDerivAt f f' x) (G : Prop)
    (k : HasDerivAt (fun x => f x ^ n) (↑n * f x ^ (n - 1) * f') x → G) : G := by
  have h := hf.fun_pow n
  exact k h

/-! ### R5. `hf.fun_div hg hgx` · quotient rule, given `hgx : g x ≠ 0` -/
example (f g : ℝ → ℝ) (f' g' x : ℝ) (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x)
    (hgx : g x ≠ 0) (G : Prop)
    (k : HasDerivAt (fun y => f y / g y) ((f' * g x - f x * g') / g x ^ 2) x → G) : G := by
  have h := hf.fun_div hg hgx
  exact k h

/-! ### R6. `pow_ne_zero n h` · from `h : a ≠ 0`, the fact `a ^ n ≠ 0` -/
example (a : ℝ) (n : ℕ) (h : a ≠ 0) : a ^ n ≠ 0 := pow_ne_zero n h

/-! ### R7. `apply h.congr_deriv` · goal `HasDerivAt f g' x` → goal `f' = g'`, when `h` gives `f'`
The functions must match (up to unfolding a definition); only the derivative is traded. -/
example (f : ℝ → ℝ) (f' g' x : ℝ) (h : HasDerivAt f f' x) (e : f' = g') :
    HasDerivAt f g' x := by
  apply h.congr_deriv
  exact e

/-! ## Natural-number exponents -/

/-! ### R8. `rcases n with _ | m` · goal list: one goal for `n = 0`, one for `n = m + 1` -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ m, P (m + 1)) (n : ℕ) : P n := by
  rcases n with _ | m
  exact h0
  exact hs m

/-! ### R9. `pow_succ` · goal: `a ^ (m + 1)` → `a ^ m * a` -/
example (a : ℝ) (m : ℕ) (P : ℝ → Prop) (h : P (a ^ m * a)) : P (a ^ (m + 1)) := by
  rw [pow_succ]
  exact h

/-! ### R10. `field_simp` · goal: clears the denominators it knows are `≠ 0` (from the context) -/
example (a b c : ℝ) (hb : b ≠ 0) (h : a = b * c) : a / b = c := by
  field_simp
  exact h

/-! ## Sums -/

/-! ### R11. `HasDerivAt.fun_sum hA` · sum rule: from each term's derivative, the sum's -/
example (s : Finset ℕ) (A : ℕ → ℝ → ℝ) (A' : ℕ → ℝ) (x : ℝ)
    (hA : ∀ i ∈ s, HasDerivAt (A i) (A' i) x) (G : Prop)
    (k : HasDerivAt (fun y => ∑ i ∈ s, A i y) (∑ i ∈ s, A' i) x → G) : G := by
  have h := HasDerivAt.fun_sum hA
  exact k h

/-! ### R12. `neg_mul` · goal: `-a * b` → `-(a * b)` -/
example (a b : ℝ) (P : ℝ → Prop) (h : P (-(a * b))) : P (-a * b) := by
  rw [neg_mul]
  exact h

/-! ### R13. `div_mul_cancel₀ a hb` · goal: `a / b * b` → `a`, given `hb : b ≠ 0` -/
example (a b : ℝ) (hb : b ≠ 0) (P : ℝ → Prop) (h : P a) : P (a / b * b) := by
  rw [div_mul_cancel₀ a hb]
  exact h

/-! ### R14. `Finset.sum_div` · `(∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a`; right to left with `←` -/
example (s : Finset ℕ) (f : ℕ → ℝ) (a : ℝ) (P : ℝ → Prop) (h : P ((∑ i ∈ s, f i) / a)) :
    P (∑ i ∈ s, f i / a) := by
  rw [← Finset.sum_div]
  exact h

/-! ### R15. `Finset.sum_neg_distrib` · goal: `∑ i ∈ s, -f i` → `-∑ i ∈ s, f i` -/
example (s : Finset ℕ) (f : ℕ → ℝ) (P : ℝ → Prop) (h : P (-∑ i ∈ s, f i)) :
    P (∑ i ∈ s, -f i) := by
  rw [Finset.sum_neg_distrib]
  exact h

/-! ## Strictly decreasing on an interval -/

/-! ### R16. `intro a ha b hb hab` · goal `StrictAntiOn f s` → `f b < f a` for `a < b` in `s` -/
example (f : ℝ → ℝ) (s : Set ℝ) (h : ∀ a ∈ s, ∀ b ∈ s, a < b → f b < f a) :
    StrictAntiOn f s := by
  intro a ha b hb hab
  exact h a ha b hb hab

/-! ### R17. `rw [Set.mem_Ioi] at ha` · context: `ha : a ∈ Set.Ioi b` → `ha : b < a`
`Set.Ioi b` is the open interval `(b, ∞)`. -/
example (a b : ℝ) (G : Prop) (ha : a ∈ Set.Ioi b) (k : b < a → G) : G := by
  rw [Set.mem_Ioi] at ha
  exact k ha

/-! ### R18. `apply Finset.sum_lt_sum` · goal `∑ f < ∑ g` → every term `≤`, and some term `<` -/
example (s : Finset ℕ) (f g : ℕ → ℝ) (hle : ∀ i ∈ s, f i ≤ g i) (hlt : ∃ i ∈ s, f i < g i) :
    ∑ i ∈ s, f i < ∑ i ∈ s, g i := by
  apply Finset.sum_lt_sum
  exact hle
  exact hlt

/-! ### R19. `gcongr` · goal: an inequality between two expressions of the same shape → the
inequalities between the parts that differ. It closes parts from hypotheses that match them
literally, and leaves the rest as goals. A `∀` hypothesis such as `hc` does not match. -/
example (n i : ℕ) (a b : ℝ) (c : ℕ → ℝ) (ha : 0 < a) (hab : a ≤ b) (hc : ∀ j, 0 ≤ c j) :
    c i / b ^ n ≤ c i / a ^ n := by
  gcongr
  exact hc i

/-! The strict version closes outright when `0 < c`, `0 < a`, `a < b` and `1 ≤ n` are all in the
context (`1 ≤ n` makes the power strictly increasing). -/
example (n : ℕ) (a b c : ℝ) (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hn : 1 ≤ n) :
    c / b ^ n < c / a ^ n := by
  gcongr

/-! ## Indices of a `Finset.range` sum -/

/-! ### R20. `Finset.mem_range` · goal: `i ∈ Finset.range n` → `i < n`
`Finset.range n` is `{0, 1, …, n - 1}`. -/
example (i n : ℕ) (h : i < n) : i ∈ Finset.range n := by
  rw [Finset.mem_range]
  exact h

/-! ### R21. `omega` · closes a linear goal over `ℕ` or `ℤ` from the hypotheses -/
example (i T : ℕ) (h : i ≤ T) : i < T + 1 := by
  omega

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A derivative from pieces: R2 → R3 → R4, R1, R5, then R7 and R10
With the fixed exponent `2`, `2 - 1` is just `1`: no case split is needed. -/
example (x : ℝ) (hx : 2 + x ≠ 0) : HasDerivAt rebate (-6 / (2 + x) ^ 3) x := by
  have h := (hasDerivAt_const x 3).fun_div (((hasDerivAt_id' x).const_add 2).fun_pow 2)
    (pow_ne_zero 2 hx)
  apply h.congr_deriv
  field_simp
  ring

/-! ### W2. Natural subtraction in an exponent: `rcases` first (R8), then R9
Without the split, `simp` makes no progress on this goal, and `ring` fails: `n - 1` is not
`n` minus one when `n = 0`. -/
example (n : ℕ) (z : ℝ) : ↑n * z ^ (n - 1) * z = ↑n * z ^ n := by
  rcases n with _ | m
  simp
  simp [pow_succ]
  ring

/-! ### W3. Pulling a `/ a` and a `-` out of a sum: R14 right to left, then R15 -/
example (s : Finset ℕ) (w : ℕ → ℝ) (a : ℝ) :
    ∑ i ∈ s, -w i / a = -(∑ i ∈ s, w i) / a := by
  rw [← Finset.sum_div]
  rw [Finset.sum_neg_distrib]

/-! ### W4. Strictly decreasing on `(0, ∞)`: R16, R17, then R19 -/
example : StrictAntiOn toll (Set.Ioi 0) := by
  intro a ha b hb hab
  rw [Set.mem_Ioi] at ha
  unfold toll
  gcongr

end M285Guide
