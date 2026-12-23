/- Guide for M405 (The parallel axis theorem for the inertia tensor of point masses).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

namespace M405Guide

/-! # Part R · Reference entries -/

/-! ## Finite sums of real numbers -/

/-! ### R1. `simp only [mul_sub]` · goal: `w * (x - y)` → `w * x - w * y`, also under `∑` -/
example {ι : Type} [Fintype ι] (w y : ι → ℝ) (c : ℝ) (P : ℝ → Prop)
    (h : P (∑ i, (w i * y i - w i * c))) : P (∑ i, w i * (y i - c)) := by
  simp only [mul_sub]
  exact h

/-! ### R2. `rw [Finset.sum_sub_distrib]` · goal: the sum of a difference → a difference of sums -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (P : ℝ → Prop) (h : P (∑ i, f i - ∑ i, g i)) :
    P (∑ i, (f i - g i)) := by
  rw [Finset.sum_sub_distrib]
  exact h

/-! ### R3. `rw [← Finset.sum_mul]` · goal: a constant right factor moves out of the sum -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (P : ℝ → Prop) (h : P ((∑ i, f i) * c)) :
    P (∑ i, f i * c) := by
  rw [← Finset.sum_mul]
  exact h

/-! ## Definitions, vectors and one coordinate -/

/-! ### R4. `simp only [f]` · goal: the name `f` → its body -/
def twice (v : Fin 3 → ℝ) : Fin 3 → ℝ := v + v
example (v : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop) (h : P (v + v)) : P (twice v) := by
  simp only [twice]
  exact h

/-! ### R5. `Pi.smul_apply`, `smul_eq_mul` · goal: coordinate `k` of `c • v` → `c * v k`
A vector `Fin 3 → ℝ` is a function (a "Pi type"), so its coordinate lemmas are called `Pi.…`. -/
example (c : ℝ) (v : Fin 3 → ℝ) (k : Fin 3) (P : ℝ → Prop) (h : P (c * v k)) : P ((c • v) k) := by
  rw [Pi.smul_apply]
  rw [smul_eq_mul]
  exact h

/-! ### R6. `Pi.sub_apply`, `Finset.sum_apply` · goal: coordinate of a difference, of a sum -/
example (u v : Fin 3 → ℝ) (k : Fin 3) (P : ℝ → Prop) (h : P (u k - v k)) : P ((u - v) k) := by
  rw [Pi.sub_apply]
  exact h
example {ι : Type} [Fintype ι] (f : ι → Fin 3 → ℝ) (k : Fin 3) (P : ℝ → Prop)
    (h : P (∑ i, f i k)) : P ((∑ i, f i) k) := by
  rw [Finset.sum_apply]
  exact h

/-! ### R7. `rw [mul_inv_cancel_left₀ h0]` · goal: `s * (s⁻¹ * y)` → `y`, given `h0 : s ≠ 0`
From `hs : 0 < s`, the proof of `s ≠ 0` is `hs.ne'`. -/
example (s y : ℝ) (hs : 0 < s) (P : ℝ → Prop) (h : P y) : P (s * (s⁻¹ * y)) := by
  rw [mul_inv_cancel_left₀ hs.ne']
  exact h

/-! ### R8. `simp only [dotProduct]`, then `Fin.sum_univ_three` · goal: `u ⬝ᵥ v` → three terms -/
example (u v : Fin 3 → ℝ) (P : ℝ → Prop) (h : P (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)) :
    P (u ⬝ᵥ v) := by
  simp only [dotProduct]
  simp only [Fin.sum_univ_three]
  exact h

/-! ## Matrix equation → numbers -/

/-! ### R9. `ext p q` · goal `M = N` → context gains `p q`, goal is one entry -/
example (M N : Matrix (Fin 3) (Fin 3) ℝ) (h : ∀ p q, M p q = N p q) : M = N := by
  ext p q
  exact h p q

/-! ### R10. `Matrix.sum_apply` · goal: entry of a sum of matrices → a sum of entries -/
example {ι : Type} [Fintype ι] (F : ι → Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 3) (P : ℝ → Prop)
    (h : P (∑ i, F i p q)) : P ((∑ i, F i) p q) := by
  rw [Matrix.sum_apply]
  exact h

/-! ### R11. `Matrix.add_apply`, `Matrix.sub_apply`, `Matrix.smul_apply` · goal: entry by entry
After `Matrix.smul_apply`, `smul_eq_mul` (R5) turns `•` between numbers into `*`. -/
example (M N : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 3) (P : ℝ → Prop) (h : P (M p q + N p q)) :
    P ((M + N) p q) := by
  rw [Matrix.add_apply]
  exact h
example (M N : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 3) (P : ℝ → Prop) (h : P (M p q - N p q)) :
    P ((M - N) p q) := by
  rw [Matrix.sub_apply]
  exact h
example (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 3) (P : ℝ → Prop) (h : P (c * M p q)) :
    P ((c • M) p q) := by
  rw [Matrix.smul_apply]
  rw [smul_eq_mul]
  exact h
/- The identity matrix: the infoview prints its entry as `1 p q`. To type it, give the type of `1`. -/
example (c : ℝ) (p q : Fin 3) (P : ℝ → Prop) (h : P (c * (1 : Matrix (Fin 3) (Fin 3) ℝ) p q)) :
    P ((c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) p q) := by
  rw [Matrix.smul_apply]
  rw [smul_eq_mul]
  exact h

/-! ### R12. `Matrix.vecMulVec_apply` · goal: entry of the matrix `u vᵀ` → a product of coordinates -/
example (u v : Fin 3 → ℝ) (p q : Fin 3) (P : ℝ → Prop) (h : P (u p * v q)) :
    P (Matrix.vecMulVec u v p q) := by
  rw [Matrix.vecMulVec_apply]
  exact h

/-! ## Rewriting and splitting a long sum -/

/-! ### R13. `rw [Finset.sum_congr rfl fun i _ => e i]` · goal: every term of one sum is rewritten
`e i : f i = g i + y i` is an equation for one term, usually a lemma applied to arguments that contain `i`.
`_` works for an argument that Lean can read off the goal. -/
example {ι : Type} [Fintype ι] (f g y : ι → ℝ) (e : ∀ i, f i = g i + y i) (P : ℝ → Prop)
    (h : P (∑ i, (g i + y i))) : P (∑ i, f i) := by
  rw [Finset.sum_congr rfl fun i _ => e i]
  exact h

/-! ### R14. `simp only [Finset.sum_add_distrib, …, ← Finset.mul_sum, …]` · goal: one sum → many
`simp only` repeats the rewrites until none applies, so one call handles any number of terms. -/
example {ι : Type} [Fintype ι] (f g y : ι → ℝ) (c : ℝ) (P : ℝ → Prop)
    (h : P (∑ i, f i + ∑ i, g i - c * ∑ i, y i)) : P (∑ i, (f i + g i - c * y i)) := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  exact h

/-! ### R15. `simp only [e]` with `e : ∀ k, S k = 0` · goal: every `S k`, for any `k`, → `0`
A lemma works the same way. If it has a hypothesis, apply it up to that hypothesis first. -/
example (S : Fin 3 → ℝ) (e : ∀ k, S k = 0) (b c : ℝ) (p q : Fin 3) (P : ℝ → Prop)
    (h : P (b * 0 + c * 0)) : P (b * S p + c * S q) := by
  simp only [e]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A matrix equation by entries: R9, R11, R12, R5, then `ring` -/
example (c : ℝ) (u v w : Fin 3 → ℝ) :
    c • Matrix.vecMulVec u v + c • Matrix.vecMulVec u w = c • Matrix.vecMulVec u (v + w) := by
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.add_apply, smul_eq_mul]
  ring

/-! ### W2. An equation for one term, used under `∑`: R13, R14
`one_term` puts the constant `c` in front, because R14 can only pull out a factor that stands in front. -/
theorem one_term (c x y : ℝ) : (x + c) * y = x * y + c * y := by ring
example {ι : Type} [Fintype ι] (x y : ι → ℝ) (c : ℝ) :
    ∑ i, (x i + c) * y i = ∑ i, x i * y i + c * ∑ i, y i := by
  rw [Finset.sum_congr rfl fun i _ => one_term c (x i) (y i)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-! ### W3. Coordinates of an unfolded definition: R4, R5, R6 -/
noncomputable def pull {ι : Type} [Fintype ι] (s : ℝ) (f : ι → Fin 3 → ℝ) : Fin 3 → ℝ :=
  s⁻¹ • ∑ i, f i
example {ι : Type} [Fintype ι] (s : ℝ) (hs : 0 < s) (f : ι → Fin 3 → ℝ) (k : Fin 3) :
    s * pull s f k = ∑ i, f i k := by
  simp only [pull, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [mul_inv_cancel_left₀ hs.ne']

end M405Guide
