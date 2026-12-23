/- Guide for M402 (Velocity-level constraints drift: the pendulum rod keeps growing).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became. `G` is any
goal: the step changes a hypothesis.
`E` is any real inner product space (a vector space with a dot product); the plane is one.
Part W: worked combinations on objects that are NOT the exercise's (other vectors, a bank account).
Assumed: Lean basics.
-/
import Mathlib

open scoped InnerProductSpace

namespace M402Guide

/-! # Part R · Reference entries -/

/-! ## The inner product with a projected vector -/

/-! ### R1. `rw [f]` for a defined `f` · goal: `f x y` → the body of `f` at `x`, `y` -/
def f (x y : ℝ) : ℝ := x + 2 * y
example (x y : ℝ) (P : ℝ → Prop) (h : P (x + 2 * y)) : P (f x y) := by
  rw [f]
  exact h

/-! ### R2. `inner_sub_right` · `⟪a, b - c⟫ = ⟪a, b⟫ - ⟪a, c⟫` · goal -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c : E) (P : ℝ → Prop)
    (h : P (⟪a, b⟫_ℝ - ⟪a, c⟫_ℝ)) : P ⟪a, b - c⟫_ℝ := by
  rw [inner_sub_right]
  exact h

/-! ### R3. `inner_smul_right` · `⟪a, r • b⟫ = r * ⟪a, b⟫` · goal: `•` becomes `*` -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) (r : ℝ) (P : ℝ → Prop)
    (h : P (r * ⟪a, b⟫_ℝ)) : P ⟪a, r • b⟫_ℝ := by
  rw [inner_smul_right]
  exact h

/-! ### R4. `real_inner_self_eq_norm_sq` · `⟪a, a⟫ = ‖a‖ ^ 2` · goal -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : E) (P : ℝ → Prop)
    (h : P (‖a‖ ^ 2)) : P ⟪a, a⟫_ℝ := by
  rw [real_inner_self_eq_norm_sq]
  exact h

/-! ### R5. `positivity` · closes `‖a‖ ^ 2 ≠ 0` and `0 < ‖a‖ ^ 2` when `a ≠ 0` is in the context -/
example {E : Type} [NormedAddCommGroup E] (a : E) (ha : a ≠ 0) : ‖a‖ ^ 2 ≠ 0 := by
  positivity
example {E : Type} [NormedAddCommGroup E] (a : E) (ha : a ≠ 0) : 0 < ‖a‖ ^ 2 := by
  positivity

/-! ### R6. `div_mul_cancel₀ r hs` · `r / s * s = r` when `hs : s ≠ 0` · goal
Write `_` for `r`: Lean finds it. -/
example (r s : ℝ) (hs : s ≠ 0) (P : ℝ → Prop) (h : P r) : P (r / s * s) := by
  rw [div_mul_cancel₀ _ hs]
  exact h

/-! ### R7. `sub_self` · `r - r = 0` · goal; `rw` then closes `0 = 0` by itself -/
example (r : ℝ) (P : ℝ → Prop) (h : P 0) : P (r - r) := by
  rw [sub_self]
  exact h

/-! ## The squared norm of a sum -/

/-! ### R8. `norm_add_sq_real` · `‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫ + ‖b‖ ^ 2` · goal -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) (P : ℝ → Prop)
    (h : P (‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2)) : P (‖a + b‖ ^ 2) := by
  rw [norm_add_sq_real]
  exact h

/-! ### R9. `norm_smul` · `‖r • a‖ = ‖r‖ * ‖a‖` · goal; `‖r‖` is the norm of a real number -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : E) (r : ℝ) (P : ℝ → Prop)
    (h : P (‖r‖ * ‖a‖)) : P ‖r • a‖ := by
  rw [norm_smul]
  exact h

/-! ### R10. `mul_pow` · `(r * s) ^ n = r ^ n * s ^ n` · goal -/
example (r s : ℝ) (P : ℝ → Prop) (h : P (r ^ 2 * s ^ 2)) : P ((r * s) ^ 2) := by
  rw [mul_pow]
  exact h

/-! ### R11. `Real.norm_eq_abs`, then `sq_abs` · `‖r‖ = |r|`, `|r| ^ 2 = r ^ 2` · goal -/
example (r : ℝ) (P : ℝ → Prop) (h : P (r ^ 2)) : P (‖r‖ ^ 2) := by
  rw [Real.norm_eq_abs]
  rw [sq_abs]
  exact h

/-! ### R12. `ring` · closes an identity of real numbers; a norm or a sum counts as an unknown number -/
example {E : Type} [NormedAddCommGroup E] (a : E) (r s : ℝ) :
    s + r * ‖a‖ + r * 0 = r * (‖a‖ + 0) + s := by
  ring

/-! ## A claim about every step -/

/-! ### R13. `induction k with` · goal list: the claim at `0`, and at `k + 1` with `ih` for `k`
Usually you write each proof after its `=>` (W3). Here `?_` postpones both, so that you see two goals. -/
example (Q : ℕ → Prop) (h0 : Q 0) (hs : ∀ k, Q k → Q (k + 1)) (k : ℕ) : Q k := by
  induction k with
    | zero => ?_
    | succ k ih => ?_
  · exact h0
  · exact hs k ih

/-- `(balance, last deposit)` of an account opened with `b`, after `k` deposits `d 0, d 1, …`. -/
def account (b : ℝ) (d : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (b, 0)
  | k + 1 => ((account b d k).1 + d k, d k)

/-! ### R14. `simp [u]` for a recursive `u` · closes a claim at step 0
`simp` also knows that a sum over `Finset.range 0` is 0. -/
example (b : ℝ) (d : ℕ → ℝ) : (account b d 0).1 = b + ∑ j ∈ Finset.range 0, d j := by
  simp [account]

/-! ### R15. `Finset.sum_range_succ` · goal: a sum over `range (k + 1)` → the sum over `range k`, plus term `k` -/
example (t : ℕ → ℝ) (k : ℕ) (P : ℝ → Prop) (h : P (∑ j ∈ Finset.range k, t j + t k)) :
    P (∑ j ∈ Finset.range (k + 1), t j) := by
  rw [Finset.sum_range_succ]
  exact h

/-! ### R16. `rw [u]` for a recursive `u` · goal: `u (k + 1)` → its defining line, in terms of `u k` -/
example (b : ℝ) (d : ℕ → ℝ) (k : ℕ) (P : ℝ × ℝ → Prop)
    (h : P ((account b d k).1 + d k, d k)) : P (account b d (k + 1)) := by
  rw [account]
  exact h

/-! ### R17. `dsimp only` · goal: `(p, q).1` → `p` and `(p, q).2` → `q` -/
example (p q : ℝ) (P : ℝ → ℝ → Prop) (h : P p q) : P (p, q).1 (p, q).2 := by
  dsimp only
  exact h

/-! ## A vector that cannot be 0 -/

/-! ### R18. `intro h0` on `a ≠ 0` · context gains `h0 : a = 0`; goal becomes `False` -/
example {E : Type} [NormedAddCommGroup E] (a : E) (h : a = 0 → False) : a ≠ 0 := by
  intro h0
  exact h h0

/-! ### R19. `rw [h0, norm_zero] at hr` · context: `‖a‖` → `‖0‖` → `0` in `hr` -/
example {E : Type} [NormedAddCommGroup E] (a : E) (r : ℝ) (G : Prop) (g : 0 ^ 2 = r → G)
    (h0 : a = 0) (hr : ‖a‖ ^ 2 = r) : G := by
  rw [h0] at hr
  rw [norm_zero] at hr
  exact g hr

/-! ### R20. `mul_nonneg`, `Finset.sum_nonneg`, `sq_nonneg` · goal list: `0 ≤` a product or a sum → `0 ≤` each part -/
example (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) : 0 ≤ r * s := by
  apply mul_nonneg
  exact hr
  exact hs
example (t : ℕ → ℝ) (k : ℕ) : 0 ≤ ∑ j ∈ Finset.range k, t j ^ 2 := by
  apply Finset.sum_nonneg
  intro j hj
  exact sq_nonneg (t j)

/-! ### R21. `linarith` · closes `False` when the hypotheses contradict each other by linear arithmetic -/
example (r s : ℝ) (hr : 0 < r) (hs : 0 ≤ s) (h : 0 ^ 2 = r + s) : False := by
  linarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Expand an inner product with a difference: R2, R3, R4 -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) :
    ⟪a, b - (3 : ℝ) • a⟫_ℝ = ⟪a, b⟫_ℝ - 3 * ‖a‖ ^ 2 := by
  rw [inner_sub_right]
  rw [inner_smul_right]
  rw [real_inner_self_eq_norm_sq]

/-! ### W2. The squared norm of a sum when the inner product is known: R8, `rw [hab]`, R12 -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) (hab : ⟪a, b⟫_ℝ = 5) :
    ‖a + b‖ ^ 2 = ‖b‖ ^ 2 + ‖a‖ ^ 2 + 10 := by
  rw [norm_add_sq_real]
  rw [hab]
  ring

/-! ### W3. A running total equals the sum of its increments: R13–R17, then `rw [ih]` and R12 -/
example (b : ℝ) (d : ℕ → ℝ) (k : ℕ) :
    (account b d k).1 = b + ∑ j ∈ Finset.range k, d j := by
  induction k with
  | zero => simp [account]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    rw [account]
    dsimp only
    rw [ih]
    ring

end M402Guide
