/- Guide for M335 (Tiled GEMM on a CTA grid (divisible sizes)).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a tiled vector sum, a tiled dot
product, a decoded flat index).
Assumed: Lean basics (E001–E033) and E174 (`Matrix`, `Matrix.of`, `ext i j`, `Matrix.mul_apply`).
-/
import Mathlib

namespace M335Guide

/-! # Part R · Reference entries -/

/-! ## Unfolding and matrix products -/

/-! ### R1. `simp only [d]` · goal: a defined name `d x` → its body
`rw [d]` also works when `d` is applied to all its arguments and no bound variable is involved. -/
def sq (x : ℤ) : ℤ := x * x
example (x : ℤ) (P : ℤ → Prop) (h : P (x * x)) : P (sq x) := by
  simp only [sq]
  exact h

/-! ### R2. `Matrix.mul_apply` · goal: entry of a product → a sum over the middle index
Index types are any finite types: `Fin BM`, `Fin (gk * BK)`, … -/
example {l m n : Type} [Fintype m] (M : Matrix l m ℤ) (N : Matrix m n ℤ) (i : l) (k : n)
    (P : ℤ → Prop) (h : P (∑ j, M i j * N j k)) : P ((M * N) i k) := by
  rw [Matrix.mul_apply]
  exact h

/-! ### R3. `simp only [Matrix.mul_apply]` · goal: the same rewrite INSIDE `∑ t, …`
The product `M t * N t` mentions the bound variable `t`, so `rw` cannot reach it: it rewrites some
other product, or fails with "did not find an occurrence of the pattern". `simp only` rewrites
under binders. -/
example {ι l m n : Type} [Fintype ι] [Fintype m] (M : ι → Matrix l m ℤ) (N : ι → Matrix m n ℤ)
    (i : l) (k : n) (P : ℤ → Prop) (h : P (∑ t, ∑ j, M t i j * N t j k)) :
    P (∑ t, (M t * N t) i k) := by
  simp only [Matrix.mul_apply]
  exact h

/-! ## Reindexing a sum -/

/-! ### R4. `Equiv.sum_comp` · `∑ i, g (e i) = ∑ k, g k`; used right to left: `rw [← Equiv.sum_comp e]`
An equivalence `e : ι ≃ κ` is a bijection with inverse `e.symm`; summing over `κ` is summing over `ι`
through `e`. -/
example {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (g : κ → ℤ) (P : ℤ → Prop)
    (h : P (∑ i, g (e i))) : P (∑ k, g k) := by
  rw [← Equiv.sum_comp e]
  exact h

/-! ### R5. `finProdFinEquiv` · `Fin m × Fin n ≃ Fin (m * n)`, value `(a, b) ↦ b + n * a`
With R4 it turns a sum over the flat index `Fin (m * n)` into a sum over pairs (tile, offset). -/
example {m n : ℕ} (g : Fin (m * n) → ℤ) (P : ℤ → Prop)
    (h : P (∑ i, g (finProdFinEquiv i))) : P (∑ p, g p) := by
  rw [← Equiv.sum_comp finProdFinEquiv]
  exact h

/-! ### R6. `Fintype.sum_prod_type` · goal: a sum over pairs → a double sum, outer index first -/
example {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℤ) (P : ℤ → Prop)
    (h : P (∑ a, ∑ b, f (a, b))) : P (∑ x, f x) := by
  rw [Fintype.sum_prod_type]
  exact h

/-! ## Entries of `Matrix.of` -/

/-! ### R7. `simp only [Matrix.of_apply]` · goal: `Matrix.of f i j` → `f i j`, also under `∑`
When `f` is a `fun`, the indices are substituted into its body. `rw [Matrix.of_apply]` does the same
outside binders (E174). -/
example {m n : Type} [Fintype n] (g : m → n → ℤ) (i : m) (P : ℤ → Prop)
    (h : P (∑ j, g i j * 2)) : P (∑ j, Matrix.of (fun r c => g r c * 2) i j) := by
  simp only [Matrix.of_apply]
  exact h

/-! ## Round trips through an equivalence -/

/-! ### R8. `Prod.mk.eta` · goal: `(p.1, p.2)` → `p` -/
example {α β : Type} (p : α × β) (P : α × β → Prop) (h : P p) : P (p.1, p.2) := by
  rw [Prod.mk.eta]
  exact h

/-! ### R9. `Equiv.apply_symm_apply` · goal: `e (e.symm x)` → `x` (encode after decode) -/
example {α β : Type} (e : α ≃ β) (x : β) (P : β → Prop) (h : P x) : P (e (e.symm x)) := by
  rw [Equiv.apply_symm_apply]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. What `finProdFinEquiv` computes: tile 2, offset 1, tile width 4 ↦ 1 + 4 · 2 = 9 -/
example : (finProdFinEquiv ((2 : Fin 3), (1 : Fin 4)) : ℕ) = 9 := by
  rw [finProdFinEquiv_apply_val]
  rfl

example : finProdFinEquiv.symm (9 : Fin (3 * 4)) = (2, 1) := by decide

/-! ### W2. A tiled vector sum is the flat sum: R5 then R6 (`rw` closes the last goal with `rfl`) -/
example {g B : ℕ} (v : Fin (g * B) → ℤ) :
    ∑ t : Fin g, ∑ k : Fin B, v (finProdFinEquiv (t, k)) = ∑ p, v p := by
  rw [← Equiv.sum_comp finProdFinEquiv]
  rw [Fintype.sum_prod_type]

/-! ### W3. A tiled dot product: unfold (R1), reindex (R5, R6); the last `rw` closes the goal with `rfl` -/
def tiledDot {g B : ℕ} (x y : Fin (g * B) → ℤ) : ℤ :=
  ∑ t : Fin g, ∑ k : Fin B, x (finProdFinEquiv (t, k)) * y (finProdFinEquiv (t, k))

example {g B : ℕ} (x y : Fin (g * B) → ℤ) : tiledDot x y = ∑ p, x p * y p := by
  simp only [tiledDot]
  rw [← Equiv.sum_comp finProdFinEquiv]
  rw [Fintype.sum_prod_type]

/-! ### W4. Decode, then re-encode, a flat index: R8 then R9 -/
example {g B : ℕ} (v : Fin (g * B) → ℤ) (p : Fin (g * B)) :
    v (finProdFinEquiv ((finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2)) = v p := by
  simp only [Prod.mk.eta]
  rw [Equiv.apply_symm_apply]

end M335Guide
