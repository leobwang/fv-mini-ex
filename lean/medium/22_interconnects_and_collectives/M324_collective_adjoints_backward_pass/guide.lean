/- Guide for M324 (Backward pass of collectives: reduce-scatter is the adjoint of all-gather).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a node-local sum and fill, a
matrix and its transpose, a table of products).
Assumed: Lean basics.
-/
import Mathlib

namespace M324Guide

/-! # Part R · Reference entries -/

/-! ## Unfolding under a sum -/

/-! ### R1. `simp only [D]` · goal: the name `D` → its body where it has all its arguments,
also under `∑`. `rw [D]` only unfolds `D` where it has all its arguments outside any binder; under
`∑ i, …` the argument is the bound `i`, and `rw` fails. Bound variables may be renamed (`i` → `x`). -/
def double (y : Fin 3 → ℝ) (i : Fin 3) : ℝ := 2 * y i

example (y : Fin 3 → ℝ) (P : ℝ → Prop) (h : P (∑ i, 2 * y i)) : P (∑ i, double y i) := by
  simp only [double]
  exact h

/-! A name that lacks arguments is not unfolded: in `total (double y)` the `i` of `double y i` is
missing, and `simp only [double]` alone fails with "`simp` made no progress". List the name around
it too: unfolding `total` gives `double y` its argument. -/
def total (f : Fin 3 → ℝ) : ℝ := ∑ i, f i

example (y : Fin 3 → ℝ) (P : ℝ → Prop) (h : P (∑ i, 2 * y i)) : P (total (double y)) := by
  simp only [total, double]
  exact h

/-! ## Moving a factor into or out of a sum -/

/-! ### R2. `Finset.sum_mul` · `(∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a` · goal: factor moves in
Under a binder (the factor `g k` depends on the outer `k`) only `simp only` reaches it. -/
example {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) (g : κ → ℝ) (P : ℝ → Prop)
    (h : P (∑ k, ∑ i, f i k * g k)) : P (∑ k, (∑ i, f i k) * g k) := by
  simp only [Finset.sum_mul]
  exact h

/-! ### R3. `Finset.mul_sum` · `a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i` · goal: factor moves in -/
example {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) (g : κ → ℝ) (P : ℝ → Prop)
    (h : P (∑ k, ∑ i, g k * f i k)) : P (∑ k, g k * ∑ i, f i k) := by
  simp only [Finset.mul_sum]
  exact h

/-! ## Swapping two sums -/

/-! ### R4. `rw [Finset.sum_comm]` · `∑ x ∈ s, ∑ y ∈ t, f x y = ∑ y ∈ t, ∑ x ∈ s, f x y`
`rw` swaps the first double sum it finds, reading the goal from the left. When the two sides then
agree up to the names of bound variables, `rw` closes the goal by itself. -/
example {ι κ β : Type} [Fintype ι] [Fintype κ] [AddCommMonoid β] (f : ι → κ → β) (P : β → Prop)
    (h : P (∑ k, ∑ i, f i k)) : P (∑ i, ∑ k, f i k) := by
  rw [Finset.sum_comm]
  exact h

example {ι κ β : Type} [Fintype ι] [Fintype κ] [AddCommMonoid β] (f : ι → κ → β) :
    ∑ i, ∑ k, f i k = ∑ k, ∑ i, f i k := by
  rw [Finset.sum_comm]

/-! ### R5. `conv_rhs => rw [h]` · goal: rewrite inside the right side only
Use it when the left side also matches and a plain `rw` would rewrite the left side first. -/
example {ι κ β : Type} [Fintype ι] [Fintype κ] [AddCommMonoid β] (f g : ι → κ → β)
    (h : ∑ i, ∑ k, f i k = ∑ k, ∑ i, g i k) : ∑ i, ∑ k, f i k = ∑ i, ∑ k, g i k := by
  conv_rhs => rw [Finset.sum_comm]
  exact h

/-! ## Factoring a constant out of a sum -/

/-! ### R6. `simp only [← Finset.mul_sum, ← Finset.sum_mul]` · goal: a factor that does not depend
on the summation index moves out of the sum (R3 and R2 used right to left) -/
example {ι κ : Type} [Fintype ι] [Fintype κ] (a : κ → ℝ) (f : ι → κ → ℝ) (P : ℝ → Prop)
    (h : P (∑ k, a k * ∑ i, f i k)) : P (∑ k, ∑ i, a k * f i k) := by
  simp only [← Finset.mul_sum]
  exact h

example {ι κ : Type} [Fintype ι] [Fintype κ] (a : κ → ℝ) (f : ι → κ → ℝ) (P : ℝ → Prop)
    (h : P (∑ k, (∑ i, f i k) * a k)) : P (∑ k, ∑ i, f i k * a k) := by
  simp only [← Finset.sum_mul]
  exact h

/-! ## Dot products -/

/-! ### R7. `simp only [dotProduct]` · goal: `v ⬝ᵥ u` → `∑ i, v i * u i` -/
example {ι : Type} [Fintype ι] (v u : ι → ℝ) (P : ℝ → Prop) (h : P (∑ i, v i * u i)) :
    P (v ⬝ᵥ u) := by
  simp only [dotProduct]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A node-local pair needs no swap: summing a node's own chunks is the adjoint of filling
all of a node's chunks with one value. R1, then R2 closes it (both sides are the same double sum). -/
def nodeTotal (x : Fin 3 → Fin 3 → ℝ) (i : Fin 3) : ℝ := ∑ c, x i c

def fill (y : Fin 3 → ℝ) (i _c : Fin 3) : ℝ := y i

example (x : Fin 3 → Fin 3 → ℝ) (y : Fin 3 → ℝ) :
    ∑ i, nodeTotal x i * y i = ∑ i, ∑ c, x i c * fill y i c := by
  simp only [nodeTotal, fill]
  simp only [Finset.sum_mul]

/-! ### W2. The transpose is the adjoint: `y ⬝ (A u) = (yᵀ A) ⬝ u` for a 3 × 3 matrix `A`
R3 and R2 move every factor inside, `mul_assoc` makes the products the same shape, R4 swaps. -/
example (A : Fin 3 → Fin 3 → ℝ) (u y : Fin 3 → ℝ) :
    ∑ i, y i * ∑ j, A i j * u j = ∑ j, (∑ i, y i * A i j) * u j := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-! ### W3. Swap, then factor: a table of products `a i * b j`, summed column by column. R4, R6. -/
example (a b : Fin 3 → ℝ) : ∑ i, ∑ j, a i * b j = ∑ j, (∑ i, a i) * b j := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]

end M324Guide
