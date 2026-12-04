/- Guide for M325 (Megatron MLP: column-then-row split needs one all-reduce, and the other split is wrong).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a strided shard, `f` on a sum
of two 1 × 1 matrices, `|·|`).
Assumed: Lean basics (E001–E033), `push Not` (E041), `by_contra` (E065) and E172 (`colShard`,
`rowShard`, the row-split proof).
-/
import Mathlib

open Matrix

namespace M325Guide

/-- A strided shard, not the exercise's: rank `t` keeps the columns `(0, t), (1, t), …`, every
k-th column of `A`. A reindexing like the shards of E172, on the other component of the pair. -/
def strideShard {d m k : ℕ} (A : Matrix (Fin d) (Fin m × Fin k) ℝ) (t : Fin k) :
    Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun i j => A i (j, t)

/-- A clipped value, not the exercise's activation: `x` if `x ≤ 1`, else `1`. -/
def clip (x : ℝ) : ℝ := min x 1

/-! # Part R · Reference entries -/

/-! ## The row split, entry by entry (as in E172) -/

/-! ### R1. `rw [Matrix.mul_apply]` · goal: entry of `M * N` → a sum over the inner index -/
example {α : Type} [Mul α] [AddCommMonoid α] {m k l n : ℕ} (M : Matrix (Fin m) (Fin k × Fin l) α)
    (N : Matrix (Fin k × Fin l) (Fin n) α) (i : Fin m) (c : Fin n) (P : α → Prop)
    (h : P (∑ p, M i p * N p c)) : P ((M * N) i c) := by
  rw [Matrix.mul_apply]
  exact h

/-! ### R2. `rw [Matrix.sum_apply]` · goal: entry of a sum of matrices → the sum of the entries -/
example {α : Type} [AddCommMonoid α] {m n r : ℕ} (g : Fin r → Matrix (Fin m) (Fin n) α) (i : Fin m)
    (j : Fin n) (P : α → Prop) (h : P (∑ c, g c i j)) : P ((∑ c, g c) i j) := by
  rw [Matrix.sum_apply]
  exact h

/-! ### R3. `rw [Fintype.sum_prod_type]` · goal: a sum over pairs → a double sum -/
example {β : Type} [AddCommMonoid β] {k l : ℕ} (f : Fin k × Fin l → β) (P : β → Prop)
    (h : P (∑ x, ∑ y, f (x, y))) : P (∑ p, f p) := by
  rw [Fintype.sum_prod_type]
  exact h

/-! ### R4. `simp only [Matrix.mul_apply, Matrix.map_apply]` · goal: under `∑ s`, product entries →
sums, and entries of `M.map f` → `f` of the entry -/
example {r m l n : ℕ} (f : ℝ → ℝ) (M : Fin r → Matrix (Fin m) (Fin l) ℝ)
    (N : Fin r → Matrix (Fin l) (Fin n) ℝ) (i : Fin m) (c : Fin n) (P : ℝ → Prop)
    (h : P (∑ s, f (∑ q, M s i q * N s q c))) : P (∑ s, (M s * N s).map f i c) := by
  simp only [Matrix.mul_apply, Matrix.map_apply]
  exact h

/-! ### R5. `simp only [D, Matrix.of_apply]` · goal: entries of a defined reindexing `D` → the
entries they point to, under binders too -/
example {d m k : ℕ} (A : Matrix (Fin d) (Fin m × Fin k) ℝ) (i : Fin d) (q : Fin m) (P : ℝ → Prop)
    (h : P (∑ t, A i (q, t))) : P (∑ t, strideShard A t i q) := by
  simp only [strideShard, Matrix.of_apply]
  exact h

/-! ### R6. `rfl` · closes an equation whose two sides unfold to the same term
`M.map f` applies `f` to every entry and a shard only picks entries, so applying `f` and then
picking columns, or picking and then applying `f`, gives the same entries by definition. -/
example {d m k : ℕ} (f : ℝ → ℝ) (A : Matrix (Fin d) (Fin m × Fin k) ℝ) (t : Fin k) :
    (strideShard A t).map f = strideShard (A.map f) t := by
  rfl

/-! ## Instantiating a hypothesis about every matrix -/

/-! ### R7. `have hM := h (Matrix.of fun p _ => e)` · context gains `h` at that matrix
`h : ∀ M, P M` is a function: apply it to the matrix you choose. A theorem applies the same way,
`have h := thm a b c`. `!![…]` only builds matrices indexed by `Fin r` and `Fin c`. With a pair
index, give the entries as a function of the index: `p.1` and `p.2` are its two components. -/
example (P : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ → Prop) (h : ∀ M, P M) (G : Prop)
    (g : P (Matrix.of fun p _ => if p.2 = 1 then 3 else 0) → G) : G := by
  have hM := h (Matrix.of fun p _ => if p.2 = 1 then 3 else 0)
  exact g hM

/-! ### R8. `congrFun (congrFun h i) j` · from `h : M = N` (matrices), the equation of entry (i, j)
A matrix is a function of the row, whose values are functions of the column: `congrFun h i : M i = N i`,
then once more for `j`. -/
example {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) (h : M = N) (i : Fin m) (j : Fin n) (G : Prop)
    (g : M i j = N i j → G) : G := by
  have hij := congrFun (congrFun h i) j
  exact g hij

/-! ### R9. `simp [l₁, …] at h` · context: `h` simplified; when `h` becomes `False`, the goal closes -/
example (x : ℝ) (G : Prop) (g : x = 3 → G) (h : x + 0 = 3) : G := by
  simp at h
  exact g h

example (h : (2 : ℝ) = 2 + 1) : False := by
  simp at h

/-! ### R10. `Fin.sum_univ_two` · goal: a sum over `Fin 2` → two terms -/
example {β : Type} [AddCommMonoid β] (f : Fin 2 → β) (P : β → Prop) (h : P (f 0 + f 1)) :
    P (∑ i, f i) := by
  rw [Fin.sum_univ_two]
  exact h

/-! ## A proof by contradiction -/

/-! ### R11. `by_contra hne` · goal `Q` → `False`; context gains `hne : ¬Q` -/
example (Q : Prop) (g : ¬Q → False) : Q := by
  by_contra hne
  exact g hne

/-! ### R12. `push Not at hne` · context: `¬∃ a b, F a b ≠ G a b` → `∀ a b, F a b = G a b` -/
example {α β γ : Type} (F G : α → β → γ) (a : α) (b : β) (hne : ¬∃ a b, F a b ≠ G a b)
    (g : F a b = G a b → False) : False := by
  push Not at hne
  exact g (hne a b)

/-! ### R13. `norm_num [d] at h` · context: unfolds `d`, evaluates `min`/`max` on numerals; a false
`h` closes the goal -/
example (h : clip (1 + 1) = clip 1 + clip 1) : False := by
  norm_num [clip] at h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. An entry of a strided shard's activation: R4 under `∑ t`, then R5. -/
example {b d m k : ℕ} (f : ℝ → ℝ) (X : Matrix (Fin b) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin m × Fin k) ℝ) (i : Fin b) (q : Fin m) :
    ∑ t, (X * strideShard A t).map f i q = ∑ t, f (∑ p, X i p * A p (q, t)) := by
  simp only [Matrix.mul_apply, Matrix.map_apply]
  simp only [strideShard, Matrix.of_apply]

/-! ### W2. If `f` commutes with every sum of two 1 × 1 matrices, `f` is additive: R7, R8, R9. -/
theorem sum_split_additive (f : ℝ → ℝ)
    (h : ∀ M N : Matrix (Fin 1) (Fin 1) ℝ, (M + N).map f = M.map f + N.map f) (x y : ℝ) :
    f (x + y) = f x + f y := by
  have hxy := h (Matrix.of fun _ _ => x) (Matrix.of fun _ _ => y)
  have h00 := congrFun (congrFun hxy 0) 0
  simp at h00
  exact h00

/-! ### W3. `|·|` does not commute with sums: R11, R12, then W2 at `1` and `-1` (R7), then R13. -/
example : ∃ M N : Matrix (Fin 1) (Fin 1) ℝ, (M + N).map abs ≠ M.map abs + N.map abs := by
  by_contra hne
  push Not at hne
  have h := sum_split_additive abs hne 1 (-1)
  norm_num at h

end M325Guide
