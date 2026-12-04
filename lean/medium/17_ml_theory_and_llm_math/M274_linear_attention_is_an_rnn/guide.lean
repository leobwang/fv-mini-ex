/- Guide for M274 (Causal linear attention is a recurrent network).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a running product instead of a
running sum, a sum over `range 3`, a scalar prefix sum).
Assumed: Lean basics (E001–E033), induction on ℕ (E014), `unfold` (E151).
-/
import Mathlib

open Finset Matrix

namespace M274Guide

/-! # Part R · Reference entries -/

/-! ## A state updated once per step is a prefix sum: induction -/

/-- `cum a n` is the running product `a 0 * a 1 * … * a (n - 1)`, built one factor per step. -/
def cum (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => cum a n * a n

/-! ### R1. `induction n with | zero => ?_ | succ n ih => ?_` · goal list: one goal → two goals
Case `zero`: `n` is replaced by `0`. Case `succ`: `n` is replaced by `n + 1`, and the context gains
the induction hypothesis `ih : P n`, the goal for `n`. In the exercise write the tactics directly
after each `=>`. -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ n, P n → P (n + 1)) (n : ℕ) : P n := by
  induction n with | zero => ?_ | succ n ih => ?_
  · exact h0
  · exact hs n ih

/-! ### R2. `rw [cum]` · goal: one equation of a recursive definition, chosen by the argument
`cum a 0` becomes `1` and `cum a (n + 1)` becomes `cum a n * a n`. `cum a n` with an unknown `n`
matches neither equation: `rw` leaves it alone when another occurrence matches (third example),
and fails with "Failed to rewrite using equation theorems" when nothing else does. -/
example (a : ℕ → ℝ) (n : ℕ) (P : ℝ → Prop) (h : P (cum a n * a n)) : P (cum a (n + 1)) := by
  rw [cum]
  exact h

example (a : ℕ → ℝ) (P : ℝ → Prop) (h : P 1) : P (cum a 0) := by
  rw [cum]
  exact h

example (a : ℕ → ℝ) (n : ℕ) (P : ℝ → ℝ → Prop) (h : P (cum a n) (cum a n * a n)) :
    P (cum a n) (cum a (n + 1)) := by
  rw [cum]
  exact h

/-! ### R3. `rw [Finset.sum_range_zero]` · goal: `∑ j ∈ range 0, f j` → `0`
`Finset.sum_range_zero f : ∑ k ∈ range 0, f k = 0`. It holds in any `AddCommMonoid` (reals,
vectors `Fin d → ℝ`, matrices). When the goal becomes `0 = 0`, `rw` closes it. -/
example {M : Type} [AddCommMonoid M] (f : ℕ → M) (P : M → Prop) (h : P 0) :
    P (∑ j ∈ range 0, f j) := by
  rw [Finset.sum_range_zero]
  exact h

/-! ### R4. `rw [Finset.sum_range_succ]` · goal: split off the last term of `∑ j ∈ range (n + 1)`
`Finset.sum_range_succ f n : ∑ x ∈ range (n + 1), f x = ∑ x ∈ range n, f x + f n`. It needs the
bound written `n + 1`: a `range n` with unknown `n` is not touched. -/
example {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) (P : M → Prop)
    (h : P (∑ x ∈ range n, f x + f n)) : P (∑ j ∈ range (n + 1), f j) := by
  rw [Finset.sum_range_succ]
  exact h

/-! ### R5. `rw [hF]` with `hF : ∀ n, F n = G n` · goal: `F t'` → `G t'` for the `t'` in the goal
A fact for every `n` rewrites the first instance it finds; Lean picks `n := t + 1` itself. -/
example (F G : ℕ → ℝ) (hF : ∀ n, F n = G n) (t : ℕ) (P : ℝ → Prop) (h : P (G (t + 1))) :
    P (F (t + 1)) := by
  rw [hF]
  exact h

/-! ## Reading a sum of states with a query vector -/

/-- `pre f t` is the prefix sum `f 0 + f 1 + … + f t` (the bound `t` included). -/
def pre (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ j ∈ range (t + 1), f j

/-! ### R6. `unfold pre` · goal: the name → its body -/
example (f : ℕ → ℝ) (t : ℕ) (P : ℝ → Prop) (h : P (∑ j ∈ range (t + 1), f j)) : P (pre f t) := by
  unfold pre
  exact h

/-! ### R7. `rw [Matrix.vecMul_sum]` · goal: `r ᵥ* ∑ i ∈ s, A i` → `∑ i ∈ s, r ᵥ* A i`
`Matrix.vecMul_sum r s A : r ᵥ* ∑ i ∈ s, A i = ∑ i ∈ s, r ᵥ* A i`: a row vector times a sum of
matrices is the sum of the products. -/
example {m n : ℕ} (r : Fin m → ℝ) (s : Finset ℕ) (A : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (P : (Fin n → ℝ) → Prop) (h : P (∑ i ∈ s, r ᵥ* A i)) : P (r ᵥ* ∑ i ∈ s, A i) := by
  rw [Matrix.vecMul_sum]
  exact h

/-! ### R8. `rw [dotProduct_sum]` · goal: `u ⬝ᵥ ∑ i ∈ s, w i` → `∑ i ∈ s, u ⬝ᵥ w i`
`dotProduct_sum u s w : u ⬝ᵥ ∑ i ∈ s, w i = ∑ i ∈ s, u ⬝ᵥ w i`. -/
example {m : ℕ} (u : Fin m → ℝ) (s : Finset ℕ) (w : ℕ → Fin m → ℝ) (P : ℝ → Prop)
    (h : P (∑ i ∈ s, u ⬝ᵥ w i)) : P (u ⬝ᵥ ∑ i ∈ s, w i) := by
  rw [dotProduct_sum]
  exact h

/-! ### R9. `simp only [Matrix.vecMul_vecMulVec]` · goal: `r ᵥ* vecMulVec u w` → `(r ⬝ᵥ u) • w`,
under `∑` too
`Matrix.vecMul_vecMulVec r u w : r ᵥ* vecMulVec u w = (r ⬝ᵥ u) • w`: a row vector times the outer
product `u wᵀ` is the vector `w` scaled by the number `r ⬝ᵥ u`. `rw` cannot rewrite under the binder
`∑ j`; `simp only` can. -/
example {m n : ℕ} (r : Fin m → ℝ) (s : Finset ℕ) (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ)
    (P : (Fin n → ℝ) → Prop) (h : P (∑ j ∈ s, (r ⬝ᵥ u j) • w j)) :
    P (∑ j ∈ s, r ᵥ* vecMulVec (u j) (w j)) := by
  simp only [Matrix.vecMul_vecMulVec]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A running product is a product over `range n`: R1, R2 with `Finset.prod_range_zero`
(the `∏` mirror of R3), then R2, `rw [ih]` and `Finset.prod_range_succ` (the `∏` mirror of R4) -/
example (a : ℕ → ℝ) : ∀ n, cum a n = ∏ j ∈ range n, a j := by
  intro n
  induction n with | zero => ?_ | succ n ih => ?_
  · rw [cum, Finset.prod_range_zero]
  · rw [cum, ih, Finset.prod_range_succ]

/-! ### W2. A row vector times a sum of three outer products: R7, then R9 closes the goal -/
example {m n : ℕ} (r : Fin m → ℝ) (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) :
    r ᵥ* ∑ j ∈ range 3, vecMulVec (u j) (w j) = ∑ j ∈ range 3, (r ⬝ᵥ u j) • w j := by
  rw [Matrix.vecMul_sum]
  simp only [Matrix.vecMul_vecMulVec]

/-! ### W3. A prefix sum of dot products is one dot product with a prefix sum: R6, then R8
closes the goal (the leftover `(fun j => …) j` from R6 is not in the way of `rw`'s final `rfl`) -/
example {m : ℕ} (u : Fin m → ℝ) (w : ℕ → Fin m → ℝ) (t : ℕ) :
    pre (fun j => u ⬝ᵥ w j) t = u ⬝ᵥ ∑ j ∈ range (t + 1), w j := by
  unfold pre
  rw [dotProduct_sum]

end M274Guide
