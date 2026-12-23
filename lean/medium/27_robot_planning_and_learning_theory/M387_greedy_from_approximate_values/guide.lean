/- Guide for M387 (Acting greedily on an approximate value function).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became. In an
entry that changes the context, the goal is an arbitrary `G`, and `g` finishes the example.
Part W: worked combinations on objects that are NOT the exercise's (plain weights, arbitrary maps).
Assumed: Lean basics.
-/
import Mathlib

namespace M387Guide

/-! # Part R · Reference entries -/

/-! ## The sup norm on `ι → ℝ` -/

/-! ### R1. `pi_norm_le_iff_of_nonneg`, then `intro i` · goal: a bound on `‖f‖` → a bound per coordinate -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, ‖f i‖ ≤ c) : ‖f‖ ≤ c := by
  rw [pi_norm_le_iff_of_nonneg hc]
  intro i
  exact h i

/- The side condition `hc`, when the bound is a product: `mul_nonneg` and `norm_nonneg`. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) : 0 ≤ c * ‖f‖ := by
  refine mul_nonneg hc ?_
  exact norm_nonneg f

/-! ## The difference at one state -/

/-! ### R2. `simp only [score]` · goal: a defined function applied to its arguments → its body -/
def score (r c x : ℝ) : ℝ := r + c * x
example (r c x : ℝ) (P : ℝ → Prop) (h : P (r + c * x)) : P (score r c x) := by
  simp only [score]
  exact h

/-! ### R3. `Pi.sub_apply` · goal: a coordinate of `f - g` → the difference of the coordinates -/
example {ι : Type} (f g : ι → ℝ) (i : ι) (P : ℝ → Prop) (h : P (f i - g i)) : P ((f - g) i) := by
  rw [Pi.sub_apply]
  exact h

/-! ### R4. `mul_sub`, `Finset.sum_sub_distrib` · goal: split a weighted sum of differences -/
example {ι : Type} [Fintype ι] (w f g : ι → ℝ) (P : ℝ → Prop)
    (h : P (∑ i, w i * f i - ∑ i, w i * g i)) : P (∑ i, w i * (f i - g i)) := by
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib]
  exact h

/-! ## Taking a factor out -/

/-! ### R5. `Real.norm_eq_abs` · goal: `‖x‖` → `|x|` for a real number `x` -/
example (x : ℝ) (P : ℝ → Prop) (h : P |x|) : P ‖x‖ := by
  rw [Real.norm_eq_abs]
  exact h

/-! ### R6. `abs_mul`, then `abs_of_nonneg` · goal: pull a nonnegative factor out of `|…|` -/
example (c x : ℝ) (hc : 0 ≤ c) (P : ℝ → Prop) (h : P (c * |x|)) : P |c * x| := by
  rw [abs_mul]
  rw [abs_of_nonneg hc]
  exact h

/-! ### R7. `mul_le_mul_of_nonneg_left` · goal: cancel a common factor; or context: multiply a fact by it -/
example (a b c : ℝ) (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact h

example (a b c : ℝ) (hc : 0 ≤ c) (hab : a ≤ b) (G : Prop) (g : c * a ≤ c * b → G) : G := by
  have h := mul_le_mul_of_nonneg_left hab hc
  exact g h

/-! ## Equations between functions -/

/-! ### R8. `funext` · context gains: two functions that agree at every point are equal -/
example {ι : Type} (f k : ι → ℝ) (hfk : ∀ i, f i = k i) (G : Prop) (g : f = k → G) : G := by
  have h := funext hfk
  exact g h

/-! ### R9. `abel` · closes an identity that needs only `+` and `-`, also between functions -/
example {ι : Type} (f g k : ι → ℝ) : f - g = f - k + (k - g) := by abel

/-! ## Norms of sums and differences -/

/-! ### R10. `norm_add₃_le` · goal: the norm of a sum of three is replaced by the larger sum of norms -/
example {ι : Type} [Fintype ι] (f g k : ι → ℝ) (c : ℝ) (h : ‖f‖ + ‖g‖ + ‖k‖ ≤ c) :
    ‖f + g + k‖ ≤ c := by
  refine norm_add₃_le.trans ?_
  exact h

/-! ### R11. `norm_sub_rev f g` · goal: `‖f - g‖` → `‖g - f‖`, for this `f` and `g` only -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (P : ℝ → Prop) (h : P ‖g - f‖) : P ‖f - g‖ := by
  rw [norm_sub_rev f g]
  exact h

/-! ## Solving the inequality -/

/-! ### R12. `le_div_iff₀` · goal: `a ≤ b / c` → `a * c ≤ b`, given `0 < c` -/
example (a b c : ℝ) (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  rw [le_div_iff₀ hc]
  exact h

/-! ### R13. `sub_pos` · goal: `0 < a - b` → `b < a` -/
example (a b : ℝ) (h : b < a) : 0 < a - b := by
  rw [sub_pos]
  exact h

/-! ### R14. `linarith` · closes a linear inequality that follows from the context
Products such as `c * x` count as unknowns, after both sides are multiplied out. -/
example (c x b : ℝ) (h : x ≤ c * x + b) : x * (1 - c) ≤ b := by linarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A difference at one point, where the constant cancels: R2, R3, R4, `ring` -/
example {ι : Type} [Fintype ι] (r c : ℝ) (w f g : ι → ℝ) :
    score r c (∑ i, w i * f i) - score r c (∑ i, w i * g i) = c * ∑ i, w i * (f - g) i := by
  simp only [score, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-! ### W2. Two maps `F`, `H` that agree at `x`; `p` is fixed by `F` and `q` by `H`: `rw`, R9
The split of `p - q` changes from `F` to `H` at `x`, so each piece uses one map. -/
example {ι : Type} (F H : (ι → ℝ) → ι → ℝ) (p q x : ι → ℝ) (hp : F p = p) (hq : H q = q)
    (hx : F x = H x) : p - q = (F p - F x) + (H x - H q) := by
  rw [hx, hp, hq]
  abel

/-! ### W3. The split of W2 bounds the distance: the triangle inequality for two terms, then R14 -/
example {ι : Type} [Fintype ι] (F H : (ι → ℝ) → ι → ℝ) (p q x : ι → ℝ) (hp : F p = p) (hq : H q = q)
    (hx : F x = H x) (hF : ∀ f g, ‖F f - F g‖ ≤ 1 / 2 * ‖f - g‖)
    (hH : ∀ f g, ‖H f - H g‖ ≤ 1 / 3 * ‖f - g‖) :
    ‖p - q‖ ≤ 1 / 2 * ‖p - x‖ + 1 / 3 * ‖x - q‖ := by
  have hsum : p - q = (F p - F x) + (H x - H q) := by
    rw [hx, hp, hq]
    abel
  have ht : ‖p - q‖ ≤ ‖F p - F x‖ + ‖H x - H q‖ := by
    rw [hsum]
    exact norm_add_le _ _
  have hFp := hF p x
  have hHq := hH x q
  linarith

/-! ### W4. Solving for an `x` that is on both sides, with an error `e ≤ d`: R12, R14 -/
example (x e d : ℝ) (he : e ≤ d) (h : x ≤ 1 / 4 * e + 1 / 3 * x) : x ≤ 1 / 4 * d / (1 - 1 / 3) := by
  rw [le_div_iff₀ (by norm_num)]
  linarith

end M387Guide
