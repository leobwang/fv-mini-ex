/- Guide for H165 (Early exercise never improves an American call).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `share a b`       the weight `a / (a + b)`: the part of a pot that `a` paid when `b` paid the rest;
  `walk p c n x`    a game valued backward from the end: `n` rounds to go at position `x`; a round
                    moves to `x + 1` with weight `p` or to `x - c` with weight `1 - p`; when no
                    round is left it pays `max x 0`;
  `quit p c n x`    the same game, except that before each round you may also walk away with 0;
  `grow g n x`      a one-branch backward recursion: one round turns `x` into `g * x` and divides
                    the result by `g`; at the end it pays `max (x - 1) 0`.
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), E155 (`field_simp` with a nonzero denominator) and M282
(`field_simp`, `linear_combination`, the binomial conventions of topic 18).
-/
import Mathlib

namespace H165Guide

/-- The part of a pot that `a` paid when `b` paid the rest. -/
noncomputable def share (a b : ℝ) : ℝ := a / (a + b)

/-- A game valued backward: `n` rounds to go at position `x`. A round moves to `x + 1` with
weight `p` and to `x - c` with weight `1 - p`. With no round left it pays `max x 0`. -/
noncomputable def walk (p c : ℝ) : ℕ → ℝ → ℝ
  | 0, x => max x 0
  | n + 1, x => p * walk p c n (x + 1) + (1 - p) * walk p c n (x - c)

/-- The same game, but before each round you may walk away with 0. -/
noncomputable def quit (p c : ℝ) : ℕ → ℝ → ℝ
  | 0, x => max x 0
  | n + 1, x => max 0 (p * quit p c n (x + 1) + (1 - p) * quit p c n (x - c))

/-- One branch: a round turns `x` into `g * x` and divides the result by `g`. -/
noncomputable def grow (g : ℝ) : ℕ → ℝ → ℝ
  | 0, x => max (x - 1) 0
  | n + 1, x => grow g n (g * x) / g

/-! # Part R · Reference entries -/

/-! ## A weight strictly between 0 and 1 -/

/-! ### R1. `unfold f` · goal: the name `f` → the body of its definition -/
example (a b : ℝ) (P : ℝ → Prop) (h : P (a / (a + b))) : P (share a b) := by
  unfold share
  exact h

/-! ### R2. `apply div_pos` · goal `0 < a / b` → two goals `0 < a` and `0 < b` -/
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  apply div_pos
  · exact ha
  · exact hb

/-! ### R3. `div_lt_one` · `0 < b → (a / b < 1 ↔ a < b)` · goal: `a / b < 1` → `a < b` -/
example (a b : ℝ) (hb : 0 < b) (h : a < b) : a / b < 1 := by
  rw [div_lt_one hb]
  exact h

/-! ### R4. `linarith` · closes a goal that follows from the hypotheses by adding them up
It first multiplies out every product of sums, so `(x + y) * z` and `x * z + y * z` are the same
to it. Each remaining product of unknowns, such as `x * z`, then counts as one unknown. It never
fills in a `∀`: pass the instance you need in brackets. -/
example (x y z : ℝ) (h1 : x < y) (h2 : y ≤ z + 1) : x - 1 < z := by
  linarith

example (x y z w : ℝ) (h : x * z + y * z ≤ w) : (x + y) * z ≤ w := by
  linarith

example (f : ℝ → ℝ) (h : ∀ t, f t ≤ t) : f 2 < 3 := by
  linarith [h 2]

/-! ## Clearing a denominator -/

/-! ### R5. `h.ne'` and `sub_ne_zero.2` · `b < a` gives `a ≠ b`, and `a ≠ b` gives `a - b ≠ 0` -/
example (a b : ℝ) (h : b < a) : a - b ≠ 0 := by
  have h' : a ≠ b := h.ne'
  exact sub_ne_zero.2 h'

/-! ### R6. `field_simp` · goal: multiplies out every denominator it knows is nonzero
It reads `b ≠ 0` or `0 < b` from the context. -/
example (a b x : ℝ) (hb : b ≠ 0) (h : a = b * x) : a / b = x := by
  field_simp
  exact h

example (a b x : ℝ) (hb : 0 < b) (h : a = b * x) : a / b = x := by
  field_simp
  exact h

/-! ## Induction on the number of rounds -/

/-! ### R7. `obtain ⟨h1, h2⟩ := h` · context: `h : A ∧ B` → `h1 : A` and `h2 : B` -/
example (A B G : Prop) (h : A ∧ B) (g : A → B → G) : G := by
  obtain ⟨h1, h2⟩ := h
  exact g h1 h2

/-! ### R8. `induction n generalizing x with` · goal list: the case `0` and the case `n + 1`
`generalizing x` makes the hypothesis `ih` hold for every `x`, so you can use it at `x + 1`. -/
example (P : ℕ → ℝ → Prop) (h0 : ∀ x, P 0 x) (hs : ∀ n, (∀ x, P n x) → ∀ x, P (n + 1) x)
    (n : ℕ) (x : ℝ) : P n x := by
  induction n generalizing x with
  | zero => ?_
  | succ n ih => ?_
  · exact h0 x
  · exact hs n ih x

/-! Without `generalizing x`, `ih` is about this one `x` only. -/
example (P : ℕ → ℝ → Prop) (h0 : ∀ x, P 0 x) (hs : ∀ n x, P n x → P (n + 1) x)
    (n : ℕ) (x : ℝ) : P n x := by
  induction n with
  | zero => ?_
  | succ n ih => ?_
  · exact h0 x
  · exact hs n x ih

/-! ### R9. `rw [f]` on a recursive definition · goal: one step of the recursion
`rw [walk]` rewrites `walk p c (n + 1) x` with the `n + 1` line of the definition, and
`walk p c 0 x` with the `0` line. `rw [walk] at h ⊢` does it in `h` and in the goal. -/
example (p c : ℝ) (n : ℕ) (x : ℝ) (P : ℝ → Prop)
    (h : P (p * walk p c n (x + 1) + (1 - p) * walk p c n (x - c))) :
    P (walk p c (n + 1) x) := by
  rw [walk]
  exact h

example (p c x : ℝ) (P : ℝ → Prop) (h : P (max x 0)) : P (walk p c 0 x) := by
  rw [walk]
  exact h

example (p c : ℝ) (n : ℕ) (x y : ℝ) (h : y ≤ walk p c (n + 1) x) :
    y ≤ walk p c (n + 1) x := by
  rw [walk] at h ⊢
  exact h

/-! ### R10. `le_max_left`, `le_max_right` · `a ≤ max a b` and `b ≤ max a b`
`exact` sees through definitions: `walk p c 0 x` is `max x 0` by its first line. -/
example (p c x : ℝ) : 0 ≤ walk p c 0 x := by
  exact le_max_right _ _

example (a b : ℝ) : a ≤ max a b := by
  exact le_max_left _ _

/-! ## Signs of sums and products -/

/-! ### R11. `apply div_nonneg _ hb` · goal: `0 ≤ a / b` → `0 ≤ a` (`hb : 0 ≤ b`) -/
example (a b : ℝ) (hb : 0 < b) (ha : 0 ≤ a) : 0 ≤ a / b := by
  apply div_nonneg _ hb.le
  exact ha

/-! ### R12. `apply add_nonneg` · goal `0 ≤ a + b` → two goals `0 ≤ a` and `0 ≤ b` -/
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  apply add_nonneg
  · exact ha
  · exact hb

/-! ### R13. `mul_nonneg` · `0 ≤ a → 0 ≤ b → 0 ≤ a * b` -/
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  apply mul_nonneg
  · exact ha
  · exact hb

/-! ### R14. `h.le` and `sub_nonneg` · `a < b` gives `a ≤ b`; `0 ≤ b - a ↔ a ≤ b`
`sub_nonneg.2 h` turns `h : a ≤ b` into `0 ≤ b - a`. -/
example (p : ℝ) (hp : p < 1) : 0 ≤ 1 - p := by
  rw [sub_nonneg]
  exact hp.le

/-! ## Inequalities with a denominator -/

/-! ### R15. `pow_zero`, `div_one` · `g ^ 0 = 1` and `a / 1 = a` -/
example (g x K : ℝ) (P : ℝ → Prop) (h : P (x - K)) : P (x - K / g ^ 0) := by
  rw [pow_zero]
  rw [div_one]
  exact h

/-! ### R16. `le_div_iff₀` · `0 < c → (a ≤ b / c ↔ a * c ≤ b)` · goal: the denominator moves left -/
example (a b c : ℝ) (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  rw [le_div_iff₀ hc]
  exact h

/-! ### R17. `mul_le_mul_of_nonneg_left` · `a ≤ b → 0 ≤ w → w * a ≤ w * b` · context gains it -/
example (a b w : ℝ) (hab : a ≤ b) (hw : 0 ≤ w) (G : Prop) (g : w * a ≤ w * b → G) : G := by
  have h := mul_le_mul_of_nonneg_left hab hw
  exact g h

/-! ### R18. `linear_combination e * h` · closes an equation that is `e` times `h` plus algebra -/
example (a b s w : ℝ) (h : w * a + (1 - w) * b = 1) :
    w * (a * s) + (1 - w) * (b * s) = s := by
  linear_combination s * h

/-! ## Using a milestone; the last bounds -/

/-- A fact whose `p` and `c` do not appear in the explicit arguments. -/
theorem walk_zero_nonneg {p c : ℝ} (x : ℝ) : 0 ≤ walk p c 0 x := le_max_right _ _

/-! ### R19. `f (a := e)` · fill an implicit argument `{a}` that Lean cannot guess -/
example (x : ℝ) (G : Prop) (g : 0 ≤ walk (1 / 2) 1 0 x → G) : G := by
  have h := walk_zero_nonneg (p := 1 / 2) (c := 1) x
  exact g h

/-! ### R20. `apply one_le_pow₀` · goal `1 ≤ g ^ n` → `1 ≤ g` -/
example (g : ℝ) (n : ℕ) (hg : 1 ≤ g) : 1 ≤ g ^ n := by
  apply one_le_pow₀
  exact hg

/-! ### R21. `div_le_self` · `0 ≤ a → 1 ≤ b → a / b ≤ a` -/
example (a b : ℝ) (ha : 0 ≤ a) (hb : 1 ≤ b) : a / b ≤ a := by
  apply div_le_self
  · exact ha
  · exact hb

/-! ### R22. `apply max_le` · goal `max a b ≤ c` → two goals `a ≤ c` and `b ≤ c` -/
example (a b c : ℝ) (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  apply max_le
  · exact ha
  · exact hb

/-! ### R23. `max_eq_right` · `a ≤ b → max a b = b` -/
example (a b : ℝ) (P : ℝ → Prop) (hab : a ≤ b) (h : P b) : P (max a b) := by
  rw [max_eq_right hab]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A weight strictly between 0 and 1: R1, R2, R3, R4 -/
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < share a b ∧ share a b < 1 := by
  have hab : 0 < a + b := by linarith
  unfold share
  constructor
  · apply div_pos
    · exact ha
    · exact hab
  rw [div_lt_one hab]
  linarith

/-! ### W2. An identity with the weight: R5-style nonzero fact, R1, R6, then `ring` -/
example (a b x y : ℝ) (hab : a + b ≠ 0) :
    share a b * x + (1 - share a b) * y = (a * x + b * y) / (a + b) := by
  unfold share
  field_simp
  ring

/-! ### W3. A backward value is never negative: R8, R10, R9, R12, R13, R14 -/
theorem walk_nonneg {p c : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (x : ℝ) :
    0 ≤ walk p c n x := by
  induction n generalizing x with
  | zero => exact le_max_right _ _
  | succ n ih => ?_
  rw [walk]
  apply add_nonneg
  · exact mul_nonneg hp0 (ih _)
  exact mul_nonneg (sub_nonneg.2 hp1) (ih _)

/-! ### W4. A lower bound with a growing denominator: R8, R15, R10, R9, R16, R6, R4 -/
example (g : ℝ) (hg : 0 < g) (n : ℕ) (x : ℝ) : x - 1 / g ^ n ≤ grow g n x := by
  induction n generalizing x with
  | zero => ?_
  | succ n ih => ?_
  · rw [pow_zero, div_one]
    exact le_max_left _ _
  rw [grow, le_div_iff₀ hg]
  have h := ih (g * x)
  have hk : 1 / g ^ (n + 1) * g = 1 / g ^ n := by
    field_simp
    ring
  linarith

/-! ### W5. Walking away early is never better: R8, R9 (`rw [ih, ih]`), R23 -/
example (p c : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) (x : ℝ) : quit p c n x = walk p c n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => ?_
  rw [quit, ih, ih]
  have h := walk_nonneg (c := c) hp0 hp1 (n + 1) x
  rw [walk] at h ⊢
  exact max_eq_right h

end H165Guide
