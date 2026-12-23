/- Guide for M403 (Baumgarte stabilization shrinks the constraint error geometrically).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. When a
step changes a hypothesis instead, the goal is a bare `G`. A hypothesis `h` in an entry is only there
to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a shifted vector, a pair that is
swapped again and again, powers of -1/3).
Assumed: Lean basics.
-/
import Mathlib

open scoped InnerProductSpace Topology
open Filter

namespace M403Guide

/-! # Part R · Reference entries -/

/-! ## One step -/

/-! ### R1. `simp only [f]` · goal: the name `f` → its body; the `let` and `.1`, `.2` are computed too -/
def f (p : ℝ × ℝ) : ℝ × ℝ :=
  let w := p.1 * p.2
  (p.1 + 2 * w, w)
example (p : ℝ × ℝ) (P : ℝ → Prop) (h : P (p.1 * p.2)) : P (f p).2 := by
  simp only [f]
  exact h

/-! ### R2. `inner_sub_right` · goal: inner product of a difference → difference of inner products -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c : E) (P : ℝ → Prop)
    (h : P (⟪a, b⟫_ℝ - ⟪a, c⟫_ℝ)) : P ⟪a, b - c⟫_ℝ := by
  rw [inner_sub_right]
  exact h

/-! ### R3. `inner_smul_right` · goal: a scalar on the right side moves out of the inner product -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) (r : ℝ) (P : ℝ → Prop)
    (h : P (r * ⟪a, b⟫_ℝ)) : P ⟪a, r • b⟫_ℝ := by
  rw [inner_smul_right]
  exact h

/-! ### R4. `real_inner_self_eq_norm_sq` · goal: `⟪a, a⟫_ℝ` → `‖a‖ ^ 2` -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : E) (P : ℝ → Prop)
    (h : P (‖a‖ ^ 2)) : P ⟪a, a⟫_ℝ := by
  rw [real_inner_self_eq_norm_sq]
  exact h

/-! ### R5. `ring` · closes an identity of numbers; it treats `⟪a, b⟫_ℝ` and `x / y` pieces as unknowns
It also knows `r ^ (k + 1) = r * r ^ k`. -/
example (t x : ℝ) : t - (t + x) * 1 ^ 2 = -x := by
  ring
example (r c : ℝ) (k : ℕ) : r * (r ^ k * c) = r ^ (k + 1) * c := by
  ring

/-! ### R6. `have hx : T := rfl` · context gains an equation that is true by unfolding definitions
Here it links the two components of `f p`, and `f` stays folded in it. -/
example (p : ℝ × ℝ) (G : Prop) (g : (f p).1 = p.1 + 2 * (f p).2 → G) : G := by
  have hx : (f p).1 = p.1 + 2 * (f p).2 := rfl
  exact g hx

/-! ### R7. `inner_add_right` · goal: inner product of a sum → sum of inner products -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c : E) (P : ℝ → Prop)
    (h : P (⟪a, b⟫_ℝ + ⟪a, c⟫_ℝ)) : P ⟪a, b + c⟫_ℝ := by
  rw [inner_add_right]
  exact h

/-! ### R8. `field_simp` · goal: cancels a denominator that is known to be nonzero (`hy`) -/
example (x y z : ℝ) (hy : y ≠ 0) (h : x = z) : y * (x / y) = z := by
  field_simp
  exact h

/-! ## Many steps -/

/-! ### R9. `induction k with …` · goal list: `P k` → `P 0`, and `P (k + 1)` with `ih : P k`
Here `?_` leaves both goals open. In a proof, write the tactics in place of `?_`, as in W2. -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) (k : ℕ) : P k := by
  induction k with
    | zero => ?_
    | succ k ih => ?_
  · exact h0
  · exact hs k ih

/-! ### R10. `rw [u]` for a recursive `u` · goal: `u q (k + 1)` → the right side of its `| k + 1` line -/
def u (q : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => q
  | k + 1 => f (u q k)
example (q : ℝ × ℝ) (k : ℕ) (P : ℝ × ℝ → Prop) (h : P (f (u q k))) : P (u q (k + 1)) := by
  rw [u]
  exact h

/-! ### R11. `rw [(H _ ha).1]` · goal: rewrite with the first half of a proved `… ∧ …`
`H` needs an argument and a hypothesis. Give the hypothesis; `rw` finds the argument written `_`. -/
example (F : ℝ → ℝ) (a x : ℝ) (B : ℝ → Prop) (H : ∀ y, 0 < a → F y = a * y ∧ B y) (ha : 0 < a)
    (P : ℝ → Prop) (h : P (a * x)) : P (F x) := by
  rw [(H _ ha).1]
  exact h

/-! ## The limit -/

/-! ### R12. `abs_lt` · goal: `|a| < b` → two inequalities; `linarith` proves linear ones -/
example (a b : ℝ) (h : -b < a ∧ a < b) : |a| < b := by
  rw [abs_lt]
  exact h
example (x y : ℝ) (h1 : x < y) (h2 : y < 3) : -3 < -y ∧ x < 3 := by
  constructor
  · linarith
  · linarith

/-! ### R13. `tendsto_pow_atTop_nhds_zero_of_abs_lt_one` · context gains the limit of the powers -/
example (r : ℝ) (hr : |r| < 1) (G : Prop) (g : Tendsto (fun k : ℕ => r ^ k) atTop (𝓝 0) → G) : G := by
  have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr
  exact g hp

/-! ### R14. `Tendsto.mul_const c` · context gains the limit of `a k * c` from the limit of `a k` -/
example (a : ℕ → ℝ) (L c : ℝ) (ha : Tendsto a atTop (𝓝 L)) (G : Prop)
    (g : Tendsto (fun k => a k * c) atTop (𝓝 (L * c)) → G) : G := by
  have hc := ha.mul_const c
  exact g hc

/-! ### R15. `rw [zero_mul] at hq` · context: rewrites the hypothesis `hq`, not the goal -/
example (c : ℝ) (Q : ℝ → Prop) (hq : Q (0 * c)) (G : Prop) (g : Q 0 → G) : G := by
  rw [zero_mul] at hq
  exact g hq

/-! ### R16. `simp only [H]` · goal: rewrites with `H : ∀ k, a k = b k` under `fun k => …` -/
example (a b : ℕ → ℝ) (H : ∀ k, a k = b k) (P : (ℕ → ℝ) → Prop) (h : P (fun k => b k + 1)) :
    P (fun k => a k + 1) := by
  simp only [H]
  exact h

/-! ## Special factors -/

/-! ### R17. `zero_pow` · goal: `0 ^ k` → `0`; it needs a proof of `k ≠ 0`, here `(by omega)` -/
example (k : ℕ) (hk : 3 ≤ k) (P : ℝ → Prop) (h : P 0) : P (0 ^ k) := by
  rw [zero_pow (by omega)]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. An inner product as a number: R7, R3, R4, the unit length, R5 -/
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) (t : ℝ) (ha : ‖a‖ = 1) :
    ⟪a, b + (2 * t) • a⟫_ℝ - t = ⟪a, b⟫_ℝ + t := by
  rw [inner_add_right]
  rw [inner_smul_right]
  rw [real_inner_self_eq_norm_sq]
  rw [ha]
  ring

/-! ### W2. A fact about one step, then the same fact about every run: R9, R10, R11 -/
def swap (p : ℝ × ℝ) : ℝ × ℝ := (p.2, p.1)
def swaps (q : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => q
  | k + 1 => swap (swaps q k)
theorem swap_sum (p : ℝ × ℝ) : (swap p).1 + (swap p).2 = p.1 + p.2 ∧ (swap p).1 = p.2 := by
  constructor
  · simp only [swap]
    ring
  · rfl
/-! The `k + 1` case on its own, then the whole induction. -/
example (q : ℝ × ℝ) (k : ℕ) (ih : (swaps q k).1 + (swaps q k).2 = q.1 + q.2) :
    (swaps q (k + 1)).1 + (swaps q (k + 1)).2 = q.1 + q.2 := by
  rw [swaps]
  rw [(swap_sum _).1]
  exact ih
example (q : ℝ × ℝ) (k : ℕ) : (swaps q k).1 + (swaps q k).2 = q.1 + q.2 := by
  induction k with
  | zero => simp [swaps]
  | succ k ih =>
    rw [swaps, (swap_sum _).1]
    exact ih

/-! ### W3. A sequence that changes sign and still tends to 0: R12, R13 -/
theorem third_lt_one : |(-1 / 3 : ℝ)| < 1 := by
  rw [abs_lt]
  constructor
  · norm_num
  · norm_num
example : Tendsto (fun k : ℕ => (-1 / 3 : ℝ) ^ k) atTop (𝓝 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one third_lt_one

end M403Guide
