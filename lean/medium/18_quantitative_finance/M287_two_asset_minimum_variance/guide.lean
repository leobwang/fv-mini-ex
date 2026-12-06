/- Guide for M287 (The two-asset minimum-variance portfolio).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `score c f`        a judge's score: criterion `i` gets weight `c i` and mark `f i`, and the
                     score is `∑ i, c i * f i`;
  `sqSubSelf`        the identity `t ^ 2 - t = t * (t - 1)`, a theorem to `rw` with.
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), and M277 (sums `∑ x, …` over a finite type, `simp [f]` to
unfold a definition, `linarith`).
-/
import Mathlib

namespace M287Guide

/-- A judge's score: criterion `i` has weight `c i` and mark `f i`. -/
def score {n : ℕ} (c f : Fin n → ℝ) : ℝ := ∑ i, c i * f i

/-- An identity to rewrite with: `t ^ 2 - t = t * (t - 1)` for every `t`. -/
theorem sqSubSelf (t : ℝ) : t ^ 2 - t = t * (t - 1) := by ring

/-! # Part R · Reference entries -/

/-! ## Linearity of a weighted sum -/

/-! ### R1. `simp only [f]` · goal: the name `f` → its body, with `(fun i => …) i` reduced
`unfold f` also replaces the name, but leaves `(fun i => …) i` standing (second example). -/
example {n : ℕ} (c f : Fin n → ℝ) (P : ℝ → Prop) (h : P (∑ i, c i * (f i + 1))) :
    P (score c (fun i => f i + 1)) := by
  simp only [score]
  exact h

example {n : ℕ} (c f : Fin n → ℝ) (P : ℝ → Prop) (h : P (∑ i, c i * (f i + 1))) :
    P (score c (fun i => f i + 1)) := by
  unfold score
  exact h

/-! ### R2. `Finset.mul_sum` · goal: `a * ∑ i, f i` → `∑ i, a * f i` (a constant moves inside) -/
example {ι : Type} [Fintype ι] (a : ℝ) (f : ι → ℝ) (P : ℝ → Prop) (h : P (∑ i, a * f i)) :
    P (a * ∑ i, f i) := by
  rw [Finset.mul_sum]
  exact h

/-! ### R3. `← Finset.sum_add_distrib` · goal: `∑ i, f i + ∑ i, g i` → `∑ i, (f i + g i)`
The lemma is `∑ i, (f i + g i) = ∑ i, f i + ∑ i, g i`; `←` merges two sums into one. -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (P : ℝ → Prop) (h : P (∑ i, (f i + g i))) :
    P (∑ i, f i + ∑ i, g i) := by
  rw [← Finset.sum_add_distrib]
  exact h

/-! ### R4. `refine Finset.sum_congr rfl (fun x _ => ?_)` · goal: two sums equal → their terms equal
Context gains `x` and `x ∈ Finset.univ` (unnamed, shown as `x✝`). -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (h : ∀ x, f x = g x) : ∑ x, f x = ∑ x, g x := by
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact h x

/-! ## Rewriting inside `fun` and naming constants -/

/-! ### R5. `rw [h]` inside `fun x => …` · goal: works when the rewritten term does not mention `x`
Here `m` does not depend on `x`, so `rw [hm]` reaches it under the `fun`. -/
example {ι : Type} (m e : ℝ) (f : ι → ℝ) (Q : (ι → ℝ) → Prop) (hm : m = e)
    (h : Q (fun x => f x - e)) : Q (fun x => f x - m) := by
  rw [hm]
  exact h

/-! ### R6. `generalize e = a` · goal: every copy of the term `e` → a new variable `a`
Context gains `a : ℝ`, which knows nothing about `e`: later steps can no longer unfold it. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (P : ℝ → Prop) (h : ∀ a, P a) : P (∑ i, f i) := by
  generalize ∑ i, f i = a
  exact h a

/-! ## Using a proved theorem, cancelling, and squares -/

/-! ### R7. `rw [thm, thm]` with a theorem `thm (t : ℝ) : L t = R t` · goal: `L u` → `R u`, then `L v` → `R v`
The first `rw` fixes `t` at the first match it finds (`u`); the second takes the next (`v`). -/
example (u v : ℝ) (h : u * (u - 1) ≤ v * (v - 1)) : u ^ 2 - u ≤ v ^ 2 - v := by
  rw [sqSubSelf]
  rw [sqSubSelf]
  exact h

/-! ### R8. `mul_div_cancel₀` · `b ≠ 0 → b * (a / b) = a` · goal: `b * (a / b)` → `a` -/
example (a b : ℝ) (hb : b ≠ 0) (P : ℝ → Prop) (h : P a) : P (b * (a / b)) := by
  rw [mul_div_cancel₀ _ hb]
  exact h

/-! ### R9. `h.ne'` and `h.le` · from `h : 0 < x`, the terms `x ≠ 0` and `0 ≤ x` -/
example (x : ℝ) (h : 0 < x) : x ≠ 0 := h.ne'

example (x : ℝ) (h : 0 < x) : 0 ≤ x := h.le

/-! ### R10. `have hs := mul_nonneg hk (sq_nonneg t)` · context gains `hs : 0 ≤ k * t ^ 2`
`sq_nonneg t : 0 ≤ t ^ 2`, and `mul_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a * b`. -/
example (k t : ℝ) (hk : 0 ≤ k) (G : Prop) (g : 0 ≤ k * t ^ 2 → G) : G := by
  have hs := mul_nonneg hk (sq_nonneg t)
  exact g hs

/-! ### R11. `linear_combination e₁ + c * e₂` · closes `lhs ≤ rhs` (or `=`) from the facts named
It checks with `ring` that `lhs - rhs` is the same combination of the facts' `left - right`:
here `a * t - (b * t + t ^ 2) = 1 * (0 - t ^ 2) + t * (a - b)`. An inequality fact needs a
coefficient that `positivity` can show is `≥ 0` (`2` or `t ^ 2`, not `-1` or a bare `t`); an
equation may take any coefficient, even `t`. -/
example (a b t : ℝ) (hs : 0 ≤ t ^ 2) (h : a = b) : a * t ≤ b * t + t ^ 2 := by
  linear_combination hs + t * h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A score is linear in the marks: R1 → R2 → R3 → R4, then `ring` -/
example {n : ℕ} (c f g : Fin n → ℝ) :
    score c (fun i => 3 * f i + 2 * g i) = 3 * score c f + 2 * score c g := by
  simp only [score]
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

/-! ### W2. Name the inner score first (R6), so that R1 unfolds only the outer one -/
example {n : ℕ} (c f : Fin n → ℝ) :
    score c (fun i => 2 * (f i - score c f)) = 2 * score c (fun i => f i - score c f) := by
  generalize score c f = m
  simp only [score]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

/-! ### W3. Completing the square: if `k * v = m` and `0 < k`, then `v` minimises `k t² - 2 m t`
`k u² - 2 m u - (k v² - 2 m v) = k (u - v)² + 2 (u - v) (k v - m)`: the square `hs` (R9, R10)
and the equation `hv` with coefficient `-2 (u - v)` (R11). -/
example (k m u v : ℝ) (hk : 0 < k) (hv : k * v = m) :
    k * v ^ 2 - 2 * m * v ≤ k * u ^ 2 - 2 * m * u := by
  have hs := mul_nonneg hk.le (sq_nonneg (u - v))
  linear_combination hs - 2 * (u - v) * hv

end M287Guide
