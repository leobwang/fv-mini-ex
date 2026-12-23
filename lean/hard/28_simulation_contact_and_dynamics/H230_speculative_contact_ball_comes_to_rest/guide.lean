/- Guide for H230 (A speculative-contact ball never penetrates, never gains energy, and comes to rest).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P (…)` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`, and a
plain `G : Prop` is a goal the step leaves alone. A hypothesis `H` in an entry is only there to finish the example;
it shows what the goal (or the context) became.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

namespace H230Guide

/-! # Part R · Reference entries -/

/-! ## `max`, fractions and inequalities -/

/-- a bill for the amount `x`: the fee `t` is `r * x`, but at least `c`; the pair is (what is left, the fee) -/
noncomputable def bill (r c x : ℝ) : ℝ × ℝ :=
  let t := max (r * x) c
  (x - t, t)

/-! ### R1. `simp only [f]` · goal: `f …` → its body, with every `let` and every `(a, b).1` computed -/
example (r c x : ℝ) (P : ℝ → Prop) (H : P (x - max (r * x) c)) : P (bill r c x).1 := by
  simp only [bill]
  exact H

/-! ### R2. `le_max_left`, `le_max_right` · context gains `a ≤ max a b` or `b ≤ max a b` -/
example (a b : ℝ) (G : Prop) (H : b ≤ max a b → G) : G := by
  have hmax : b ≤ max a b := le_max_right _ _
  exact H hmax

/-! ### R3. `mul_le_mul_of_nonneg_left` · context gains `h1` multiplied by `c` from the left, for `0 ≤ c`
`hc.le` turns `hc : 0 < c` into `0 ≤ c`. -/
example (a b c : ℝ) (h1 : a ≤ b) (hc : 0 < c) (G : Prop) (H : c * a ≤ c * b → G) : G := by
  have hmul := mul_le_mul_of_nonneg_left h1 hc.le
  exact H hmul

/-! ### R4. `field_simp` · goal: cancels `/ c`; needs `c ≠ 0`, which it finds from `0 < c` in the context -/
example (a c : ℝ) (hc : 0 < c) : c * (a / c) = a := by
  field_simp

example (a b c d : ℝ) (hc : 0 < c) (H : a * c + b = c * d) : a + b / c = d := by
  field_simp
  exact H

/-! ### R5. `linarith` · closes a linear goal from the hypotheses; a product or a `max` is one unknown -/
example (a b c m : ℝ) (h1 : c * a ≤ c * m) (h2 : c * a = -b) : 0 ≤ b + c * m := by
  linarith

/-! With `⊢ False` it looks for a contradiction between the hypotheses. -/
example (a b : ℝ) (h1 : a ≤ b) (h2 : b + 1 ≤ a) : False := by
  linarith

/-! ### R6. `max_eq_left`, `max_eq_right` · goal: `max a b` → the larger one; you prove which it is -/
example (a b : ℝ) (P : ℝ → Prop) (h1 : b ≤ a) (H : P a) : P (max a b) := by
  rw [max_eq_left h1]
  exact H

example (a b : ℝ) (P : ℝ → Prop) (h1 : a ≤ b) (H : P b) : P (max a b) := by
  rw [max_eq_right h1]
  exact H

/-! The proof can also be written on the spot, here by R5. -/
example (a : ℝ) (P : ℝ → Prop) (h1 : a ≤ 3) (H : P 5) : P (max a 5) := by
  rw [max_eq_right (by linarith)]
  exact H

/-! ### R7. `ring` · closes an equation between polynomials; it does not use hypotheses -/
example (a b : ℝ) : (a - b) ^ 2 / 2 + a * b = a ^ 2 / 2 + b ^ 2 / 2 := by
  ring

/-! ### R8. `positivity` · closes `0 ≤ e` or `0 < e`, reading the sign off the shape of `e`
For a single letter, or a part such as `p.1`, it looks for the sign in the context. -/
example (p : ℝ × ℝ) (c : ℝ) (hp : 0 ≤ p.1) (hc : 0 < c) : 0 ≤ p.2 ^ 2 / 3 + p.1 / c := by
  positivity

/-! ### R9. `generalize t = w at *` · goal and context: the term `t` → a new variable `w` -/
example (a c : ℝ) (P Q : ℝ → Prop) (h1 : Q (a / c)) (H : ∀ w, Q w → P w) : P (a / c) := by
  generalize a / c = w at *
  exact H w h1

/-! ### R10. `nlinarith [facts]` · closes a goal with products: `linarith` after multiplying facts in pairs
Useful facts: `sq_nonneg t : 0 ≤ t ^ 2`, and `mul_nonneg h1 h2` for a product of two nonnegative numbers.
`sub_nonneg.mpr h` turns `h : a ≤ b` into `0 ≤ b - a`. -/
example (a b c : ℝ) (ha : 0 ≤ a) (h1 : a ≤ b) : a ^ 2 ≤ a * b + c ^ 2 := by
  nlinarith [mul_nonneg ha (sub_nonneg.mpr h1), sq_nonneg c]

/-! Often the useful square is the one of a difference or of a sum. -/
example (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

/-! Without a list it multiplies the hypotheses with each other. -/
example (a b : ℝ) (hb : 0 ≤ b) (h1 : a ≤ -b) : b ^ 2 ≤ a ^ 2 := by
  nlinarith

/-! ### R11. `zero_div`, `neg_zero`, `mul_zero`, `add_zero` · goal: an expression with `0` gets shorter -/
example (a c : ℝ) (P : ℝ → Prop) (h1 : a = 0) (H : P 0) : P (-(a / c)) := by
  rw [h1]
  rw [zero_div]
  rw [neg_zero]
  exact H

/-! ## Runs: functions defined by recursion on a number -/

/-- the savings after `n` months: start with `x`, then double and add 1 every month -/
noncomputable def save (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => 2 * save x n + 1

/-! ### R12. `induction n with` · goal → the goal at `0`, and the goal at `n + 1` with `ih` at `n`
A hypothesis about `n` moves into `ih`: there you must prove it before you can use `ih`. -/
example (Q A : ℕ → Prop) (h0 : Q 0) (hs : ∀ n, (A n → Q n) → A (n + 1) → Q (n + 1)) (n : ℕ) (hA : A n) :
    Q n := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    exact hs n ih hA

/-! The two goals side by side. The word `induction'` belongs to the same tactic. -/
example (Q A : ℕ → Prop) (h0 : Q 0) (hs : ∀ n, (A n → Q n) → A (n + 1) → Q (n + 1)) (n : ℕ) (hA : A n) :
    Q n := by
  induction' n with n ih
  · exact h0
  · exact hs n ih hA

/-! ### R13. `rw [f]` for a recursive `f` · goal: one step of the recursion -/
example (x : ℝ) (n : ℕ) (P : ℝ → Prop) (H : P (2 * save x n + 1)) : P (save x (n + 1)) := by
  rw [save]
  exact H

/-! ### R14. `fun j hj => hA j (by omega)` · proves `∀ j < n, …` from a fact about all `j < n + 1`
`omega` proves the bound on `ℕ`. -/
example (Q : ℕ → Prop) (n : ℕ) (hA : ∀ j < n + 1, Q j) : ∀ j < n, Q j := by
  exact fun j hj => hA j (by omega)

example (Q : ℕ → Prop) (n : ℕ) (hA : ∀ j < n + 1, Q j) : Q n := by
  exact hA n (by omega)

/-! ### R15. `T _ h1` · a theorem `T` with its hypotheses filled in; Lean finds the `_` from the goal or from `h1`
`(T _ h1).1` and `(T _ h1).2` are the two halves when `T` proves an `∧`. -/
theorem bill_min {r c : ℝ} (x : ℝ) (h1 : r * x ≤ c) : bill r c x = (x - c, c) ∧ (bill r c x).2 = c := by
  simp only [bill]
  rw [max_eq_right h1]
  exact ⟨rfl, rfl⟩

example (r c x : ℝ) (P : ℝ × ℝ → Prop) (h1 : r * x ≤ c) (H : P (x - c, c)) : P (bill r c x) := by
  rw [(bill_min _ h1).1]
  exact H

theorem double_nonneg {x : ℝ} (n : ℕ) (hx : 0 ≤ save x n) : 0 ≤ 2 * save x n + 1 := by
  positivity

/-! `exact` also accepts a goal that only differs by unfolding: `save x (n + 1)` is `2 * save x n + 1`. -/
example (x : ℝ) (n : ℕ) (hx : 0 ≤ save x n) : 0 ≤ save x (n + 1) := by
  exact double_nonneg _ hx

/-! ### R16. `push_cast` · goal: the cast `↑(n + 1)` from `ℕ` to `ℝ` → `↑n + 1`; also `push_cast at h1` -/
example (n : ℕ) (a : ℝ) (P : ℝ → Prop) (H : P (((n : ℝ) + 1) * a)) : P (((n + 1 : ℕ) : ℝ) * a) := by
  push_cast
  exact H

/-! ### R17. `cases k with` · goal → the goal at `0` and the goal at `k + 1`; there is no `ih` -/
example (Q : ℕ → Prop) (h0 : Q 0) (hs : ∀ k, Q (k + 1)) (k : ℕ) : Q k := by
  cases k with
  | zero => exact h0
  | succ k => exact hs k

example (Q : ℕ → Prop) (h0 : Q 0) (hs : ∀ k, Q (k + 1)) (k : ℕ) : Q k := by
  rcases k with _ | k
  · exact h0
  · exact hs k

/-! ## Two cases -/

/-! ### R18. `rcases le_total a b with h1 | h1` · goal → two copies, one with `a ≤ b`, one with `b ≤ a` -/
example (a b : ℝ) (G : Prop) (H1 : a ≤ b → G) (H2 : b ≤ a → G) : G := by
  rcases le_total a b with h1 | h1
  · exact H1 h1
  · exact H2 h1

/-! ## A bound on the number of steps -/

/-! ### R19. `generalize hM : t = M` · goal: `t` → a new variable `M`; context keeps `hM : t = M` -/
example (a : ℝ) (P : ℕ → Prop) (H : ∀ M, ⌈a⌉₊ = M → P M) : P ⌈a⌉₊ := by
  generalize hM : ⌈a⌉₊ = M
  exact H M hM

/-! ### R20. `by_contra! hno` · goal → `False`; context gains the negated goal, with `¬` pushed inside -/
example (a b : ℕ → ℝ) (n : ℕ) (H : ¬ ∀ j ≤ n, b j < a j) : ∃ j ≤ n, a j ≤ b j := by
  by_contra! hno
  exact H hno

/-! ### R21. `Nat.le_ceil a` · context gains `a ≤ ⌈a⌉₊`, where `⌈a⌉₊ : ℕ` is `a` rounded up -/
example (a : ℝ) (G : Prop) (H : a ≤ ⌈a⌉₊ → G) : G := by
  have hceil := Nat.le_ceil a
  exact H hceil

/-! ### R22. `div_le_iff₀ hc` · `a / c ≤ b` → `a ≤ b * c`, for `hc : 0 < c`; also `rw [… ] at h1` -/
example (a b c : ℝ) (hc : 0 < c) (H : a ≤ b * c) : a / c ≤ b := by
  rw [div_le_iff₀ hc]
  exact H

/-! ### R23. `obtain ⟨j, hj, h1⟩ := h` · context: `∃ j ≤ n, Q j` → the number `j` and its two properties -/
example (Q : ℕ → Prop) (n : ℕ) (G : Prop) (h : ∃ j ≤ n, Q j) (H : ∀ j ≤ n, Q j → G) : G := by
  obtain ⟨j, hj, h1⟩ := h
  exact H j hj h1

/-! ### R24. `refine ⟨w, by omega, ?_⟩` · goal: `∃ m ≤ n, Q m` → `Q w` for the `w` you give -/
example (Q : ℕ → Prop) (n i : ℕ) (hi : i ≤ n) (H : Q (i + 1)) : ∃ m ≤ n + 1, Q m := by
  refine ⟨i + 1, by omega, ?_⟩
  exact H

/-! ### R25. `induction k, hk using Nat.le_induction with` · as R12, but starting at `m` instead of `0`
`hk` must be `m ≤ k` (or `k ≥ m`, which is the same). The cases are called `base` and `succ`. -/
example (Q : ℕ → Prop) (m : ℕ) (h0 : Q m) (hs : ∀ k, m ≤ k → Q k → Q (k + 1)) (k : ℕ) (hk : k ≥ m) :
    Q k := by
  induction k, hk using Nat.le_induction with
  | base => exact h0
  | succ k hk ih =>
    exact hs k hk ih

/-! The two goals side by side. -/
example (Q : ℕ → Prop) (m : ℕ) (h0 : Q m) (hs : ∀ k, m ≤ k → Q k → Q (k + 1)) (k : ℕ) (hk : k ≥ m) :
    Q k := by
  induction' k, hk using Nat.le_induction with k hk ih
  · exact h0
  · exact hs k hk ih

/-! ### R26. `rfl`, `le_rfl`, `neg_nonpos.mpr h1` · close a small goal; also as arguments of a theorem (R15)
`rfl : a = a`, `le_rfl : a ≤ a`, and `neg_nonpos.mpr h1 : -a ≤ 0` for `h1 : 0 ≤ a`.
All three compute `(a, b).1` and `(a, b).2` by themselves. -/
example (a : ℝ) : (3, a).1 = 3 := by
  exact rfl

example (a : ℝ) : (a, 3).2 ≤ 3 := by
  exact le_rfl

example (a b : ℝ) (h1 : 0 ≤ a) : (b, -a).2 ≤ 0 := by
  exact neg_nonpos.mpr h1

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A `max` inside a definition: R1, R6 -/
example (r c x : ℝ) (h1 : c ≤ r * x) : (bill r c x).1 = (1 - r) * x := by
  simp only [bill]
  rw [max_eq_left h1]
  ring

/-! ### W2. Two cases with two different reasons: R2, R18, R5, R10 -/
example (x : ℝ) : x ≤ max (x ^ 2) 1 := by
  have h2 : x ^ 2 ≤ max (x ^ 2) 1 := le_max_left _ _
  have h3 : 1 ≤ max (x ^ 2) 1 := le_max_right _ _
  rcases le_total x 1 with h1 | h1
  · linarith
  · nlinarith

/-! ### W3. How many payments of `c` cover the debt `a`? Rounding up `a / c`: R21, R22 -/
example (a c : ℝ) (hc : 0 < c) : ∃ n : ℕ, a ≤ n * c := by
  refine ⟨⌈a / c⌉₊, ?_⟩
  have hceil := Nat.le_ceil (a / c)
  rw [div_le_iff₀ hc] at hceil
  exact hceil

/-! ### W4. If three numbers add up to at most 6, one of them is at most 2: R20, R14, R5 -/
example (a : ℕ → ℝ) (h1 : a 0 + a 1 + a 2 ≤ 6) : ∃ j ≤ 2, a j ≤ 2 := by
  by_contra! hno
  have h2 := hno 0 (by omega)
  have h3 := hno 1 (by omega)
  have h4 := hno 2 (by omega)
  linarith

end H230Guide
