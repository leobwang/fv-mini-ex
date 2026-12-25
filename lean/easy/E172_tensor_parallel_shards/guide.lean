/- Guide for E172 (Tensor-parallel shards: a column split gathers, a row split reduces).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a column permutation, a split dot
product, the two-block form).
Assumed: Lean basics (E001–E033). `Matrix.of` and `Matrix.mul_apply` are explained here; E174 has more practice.
-/
import Mathlib

open Matrix

namespace E172Guide

/-- A column reindexing that is not a shard: column `(q, p)` of the result is column `(p, q)` of `A`. -/
def swapCols {d m k : ℕ} (A : Matrix (Fin d) (Fin m × Fin k) ℝ) : Matrix (Fin d) (Fin k × Fin m) ℝ :=
  Matrix.of fun i p => A i (p.2, p.1)

/-! # Part R · Reference entries -/

/-! ## Closing by unfolding -/

/-! ### R1. `rfl` · closes an equation whose two sides unfold to the same term
Lean unfolds definitions to check it: a product's entry is by definition the sum over the inner index,
and an entry of a reindexing is by definition the entry it points to. -/
example {α : Type} [Mul α] [AddCommMonoid α] {m l n : ℕ} (M : Matrix (Fin m) (Fin l) α)
    (N : Matrix (Fin l) (Fin n) α) (i : Fin m) (k : Fin n) :
    (M * N) i k = ∑ j, M i j * N j k := by
  rfl

example {d m k : ℕ} (A : Matrix (Fin d) (Fin m × Fin k) ℝ) (i : Fin d) (q : Fin k) (p : Fin m) :
    swapCols A i (q, p) = A i (p, q) := by
  rfl

/-! ## Matrix equation → one entry -/

/-! ### R2. `ext i j` (lemma `Matrix.ext`) · goal `M = N` → context gains `i j`, goal is entry (i, j) -/
example {α : Type} {m n : ℕ} (M N : Matrix (Fin m) (Fin n) α) (h : ∀ i j, M i j = N i j) :
    M = N := by
  ext i j
  exact h i j

/-! ## Entries → sums -/

/-! ### R3. `rw [Matrix.mul_apply]` · goal: entry of `M * N` → a sum over the inner index
The inner index may be a pair: here it runs over `Fin k × Fin l`. -/
example {α : Type} [Mul α] [AddCommMonoid α] {m k l n : ℕ} (M : Matrix (Fin m) (Fin k × Fin l) α)
    (N : Matrix (Fin k × Fin l) (Fin n) α) (i : Fin m) (c : Fin n) (P : α → Prop)
    (h : P (∑ p, M i p * N p c)) : P ((M * N) i c) := by
  rw [Matrix.mul_apply]
  exact h

/-! ### R4. `rw [Matrix.sum_apply]` · goal: entry of a sum of matrices → the sum of the entries
`Matrix.sum_apply : (∑ c ∈ s, g c) i j = ∑ c ∈ s, g c i j`; `∑ c, …` is the case `s = univ`. -/
example {α : Type} [AddCommMonoid α] {m n r : ℕ} (g : Fin r → Matrix (Fin m) (Fin n) α) (i : Fin m)
    (j : Fin n) (P : α → Prop) (h : P (∑ c, g c i j)) : P ((∑ c, g c) i j) := by
  rw [Matrix.sum_apply]
  exact h

/-! ### R5. `rw [Fintype.sum_prod_type]` · goal: a sum over pairs → a double sum
`Fintype.sum_prod_type : ∑ x, f x = ∑ x, ∑ y, f (x, y)` for `f` on a product type `α₁ × α₂`. -/
example {β : Type} [AddCommMonoid β] {k l : ℕ} (f : Fin k × Fin l → β) (P : β → Prop)
    (h : P (∑ x, ∑ y, f (x, y))) : P (∑ p, f p) := by
  rw [Fintype.sum_prod_type]
  exact h

/-! ## Rewriting under `∑` -/

/-! ### R6. `simp only [Matrix.mul_apply]` · goal: product entries under a binder `∑ s, …` → sums
`rw` cannot rewrite a term that mentions the bound variable `s`; `simp only` can. -/
example {α : Type} [Mul α] [AddCommMonoid α] {r m l n : ℕ} (M : Fin r → Matrix (Fin m) (Fin l) α)
    (N : Fin r → Matrix (Fin l) (Fin n) α) (i : Fin m) (c : Fin n) (P : α → Prop)
    (h : P (∑ s, ∑ q, M s i q * N s q c)) : P (∑ s, (M s * N s) i c) := by
  simp only [Matrix.mul_apply]
  exact h

/-! ### R7. `simp only [D, Matrix.of_apply]` · goal: entries of a defined reindexing `D`, under
binders → the entries they point to. `D` unfolds to `Matrix.of …`, and `Matrix.of_apply` reads it. -/
example {d m k : ℕ} (A : Matrix (Fin d) (Fin m × Fin k) ℝ) (i : Fin d) (q : Fin k) (P : ℝ → Prop)
    (h : P (∑ p, A i (p, q))) : P (∑ p, swapCols A i (q, p)) := by
  simp only [swapCols, Matrix.of_apply]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A column permutation of the weight commutes with the layer: R1 on the whole matrix. -/
example {b d m k : ℕ} (X : Matrix (Fin b) (Fin d) ℝ) (A : Matrix (Fin d) (Fin m × Fin k) ℝ) :
    X * swapCols A = swapCols (X * A) := by
  rfl

/-! ### W2. A dot product over a split index, as a sum of per-shard dot products: unfold `⬝ᵥ`, then
R5, then R7 for the two vectors' shards (here `fun s j => v (s, j)` is shard `s` of `v`). -/
example {k l : ℕ} (v w : Fin k × Fin l → ℝ) :
    v ⬝ᵥ w = ∑ s, (fun j => v (s, j)) ⬝ᵥ (fun j => w (s, j)) := by
  rw [dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [dotProduct]

/-! ### W3. The k = 2 block form: `Matrix.fromCols_mul_fromRows`
`fromCols A₁ A₂` puts `A₁` and `A₂` side by side, `fromRows B₁ B₂` stacks `B₁` on `B₂`. -/
example {b m e : ℕ} (A₁ A₂ : Matrix (Fin b) (Fin m) ℝ) (B₁ B₂ : Matrix (Fin m) (Fin e) ℝ) :
    Matrix.fromCols A₁ A₂ * Matrix.fromRows B₁ B₂ = A₁ * B₁ + A₂ * B₂ := by
  rw [Matrix.fromCols_mul_fromRows]

end E172Guide
