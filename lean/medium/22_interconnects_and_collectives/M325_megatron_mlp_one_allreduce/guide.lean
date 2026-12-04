/- Guide for M325 (Megatron MLP: one all-reduce suffices for the column-then-row split; a row-split first layer must reduce before σ).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a strided shard, `|·|` on a sum
of two 1 × 1 matrices).
Assumed: Lean basics (E001–E033) and E172 (`colShard`, `rowShard`, the row-split proof).
-/
import Mathlib

open Matrix

namespace M325Guide

/-- A strided shard, not the exercise's: rank `t` keeps the columns `(0, t), (1, t), …`, every
k-th column of `A`. A reindexing like the shards of E172, on the other component of the pair. -/
def strideShard {d m k : ℕ} (A : Matrix (Fin d) (Fin m × Fin k) ℝ) (t : Fin k) :
    Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun i j => A i (j, t)

/-! # Part R · Reference entries -/

/-! ## An entrywise function and a reindexing commute -/

/-! ### R1. `rfl` · closes an equation whose two sides unfold to the same term
`M.map f` applies `f` to every entry (R15). Applying `f` and then picking columns, or picking the
columns and then applying `f`, gives the same entries by definition. -/
example {d m k : ℕ} (f : ℝ → ℝ) (A : Matrix (Fin d) (Fin m × Fin k) ℝ) (t : Fin k) :
    (strideShard A t).map f = strideShard (A.map f) t := by
  rfl

/-! ### R2. `have h : ∀ t, L t = R t := fun t => rfl` · context gains an equation for every `t`
`fun t => rfl` proves the `∀`: for each `t`, `rfl` proves that instance. -/
example {d m k : ℕ} (f : ℝ → ℝ) (A : Matrix (Fin d) (Fin m × Fin k) ℝ) (G : Prop)
    (g : (∀ t, (strideShard A t).map f = strideShard (A.map f) t) → G) : G := by
  have h : ∀ t, (strideShard A t).map f = strideShard (A.map f) t := fun t => rfl
  exact g h

/-! ### R3. `simp only [hFG]` with `hFG : ∀ s, F s = G s` · goal: every `F s` under `∑ s` → `G s`
`rw [hFG]` cannot do this: `s` is bound by the `∑`. -/
example {ι α : Type} [Fintype ι] [AddCommMonoid α] (F G : ι → α) (hFG : ∀ s, F s = G s)
    (P : α → Prop) (h : P (∑ s, G s)) : P (∑ s, F s) := by
  simp only [hFG]
  exact h

/-! ### R4. `generalize e = Y` · goal: every copy of the term `e` → a new variable `Y`
The context gains `Y`, and nothing is known about it: the goal must hold for every `Y`. -/
example {m n : ℕ} (f : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin m) (Fin n) ℝ → Prop)
    (h : ∀ Y, P Y) : P (A.map f) := by
  generalize A.map f = Y
  exact h Y

/-! ## The row split, entry by entry (as in E172) -/

/-! ### R5. `rw [Matrix.mul_apply]` · goal: entry of `M * N` → a sum over the inner index -/
example {α : Type} [Mul α] [AddCommMonoid α] {m k l n : ℕ} (M : Matrix (Fin m) (Fin k × Fin l) α)
    (N : Matrix (Fin k × Fin l) (Fin n) α) (i : Fin m) (c : Fin n) (P : α → Prop)
    (h : P (∑ p, M i p * N p c)) : P ((M * N) i c) := by
  rw [Matrix.mul_apply]
  exact h

/-! ### R6. `rw [Matrix.sum_apply]` · goal: entry of a sum of matrices → the sum of the entries -/
example {α : Type} [AddCommMonoid α] {m n r : ℕ} (g : Fin r → Matrix (Fin m) (Fin n) α) (i : Fin m)
    (j : Fin n) (P : α → Prop) (h : P (∑ c, g c i j)) : P ((∑ c, g c) i j) := by
  rw [Matrix.sum_apply]
  exact h

/-! ### R7. `rw [Fintype.sum_prod_type]` · goal: a sum over pairs → a double sum -/
example {β : Type} [AddCommMonoid β] {k l : ℕ} (f : Fin k × Fin l → β) (P : β → Prop)
    (h : P (∑ x, ∑ y, f (x, y))) : P (∑ p, f p) := by
  rw [Fintype.sum_prod_type]
  exact h

/-! ### R8. `simp only [Matrix.mul_apply]` · goal: product entries under `∑ s` → sums -/
example {α : Type} [Mul α] [AddCommMonoid α] {r m l n : ℕ} (M : Fin r → Matrix (Fin m) (Fin l) α)
    (N : Fin r → Matrix (Fin l) (Fin n) α) (i : Fin m) (c : Fin n) (P : α → Prop)
    (h : P (∑ s, ∑ q, M s i q * N s q c)) : P (∑ s, (M s * N s) i c) := by
  simp only [Matrix.mul_apply]
  exact h

/-! ### R9. `simp only [D, Matrix.of_apply]` · goal: entries of a defined reindexing `D` → the
entries they point to, under binders too -/
example {d m k : ℕ} (A : Matrix (Fin d) (Fin m × Fin k) ℝ) (i : Fin d) (q : Fin m) (P : ℝ → Prop)
    (h : P (∑ t, A i (q, t))) : P (∑ t, strideShard A t i q) := by
  simp only [strideShard, Matrix.of_apply]
  exact h

/-! ## A counterexample -/

/-! ### R10. `refine ⟨Matrix.of fun p _ => e, ?_⟩` · goal `∃ M, P M` → `P` of that matrix
`!![…]` only builds matrices indexed by `Fin r` and `Fin c`. With a pair index, give the entries as
a function of the index: `p.1` and `p.2` are its two components. -/
example (P : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ → Prop)
    (h : P (Matrix.of fun p _ => if p.2 = 1 then 3 else 0)) :
    ∃ M : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ, P M := by
  refine ⟨Matrix.of fun p _ => if p.2 = 1 then 3 else 0, ?_⟩
  exact h

/-! ### R11. `intro h` on `a ≠ b` · goal `a ≠ b` → `False`; context gains `h : a = b`
`a ≠ b` means `a = b → False`. -/
example {α : Type} (a b : α) (hne : a = b → False) : a ≠ b := by
  intro h
  exact hne h

/-! ### R12. `congrFun (congrFun h i) j` · from `h : M = N` (matrices), the equation of entry (i, j)
A matrix is a function of the row, whose values are functions of the column: `congrFun h i : M i = N i`,
then once more for `j`. -/
example {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) (h : M = N) (i : Fin m) (j : Fin n) (G : Prop)
    (g : M i j = N i j → G) : G := by
  have hij := congrFun (congrFun h i) j
  exact g hij

/-! ### R13. `simp [l₁, …] at h` · context: `h` simplified; when `h` becomes `False`, the goal closes -/
example (x : ℝ) (G : Prop) (g : x = 3 → G) (h : x + 0 = 3) : G := by
  simp at h
  exact g h

example (h : (2 : ℝ) = 2 + 1) : False := by
  simp at h

/-! ### R14. `Fin.sum_univ_two` · goal: a sum over `Fin 2` → two terms -/
example {β : Type} [AddCommMonoid β] (f : Fin 2 → β) (P : β → Prop) (h : P (f 0 + f 1)) :
    P (∑ i, f i) := by
  rw [Fin.sum_univ_two]
  exact h

/-! ### R15. `Matrix.map_apply` · goal: entry of `M.map f` → `f` of the entry (`simp` uses it by itself) -/
example {m n : ℕ} (f : ℝ → ℝ) (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) (P : ℝ → Prop)
    (h : P (f (M i j))) : P (M.map f i j) := by
  rw [Matrix.map_apply]
  exact h

/-! ### R16. `simp` evaluates `max` on numerals · goal: `max 2 0` → `2`, `max (-2) 0` → `0` -/
example (P : ℝ → Prop) (h : P 2) : P (max 2 0 + max (-2) 0) := by
  simp
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. An activation commutes with a strided shard of the layer's output: R2, then R3 under `∑ t`. -/
example {b d m k e : ℕ} (f : ℝ → ℝ) (X : Matrix (Fin b) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin m × Fin k) ℝ) (C : Fin k → Matrix (Fin m) (Fin e) ℝ) :
    ∑ t, (X * strideShard A t).map f * C t = ∑ t, strideShard ((X * A).map f) t * C t := by
  have h : ∀ t, (X * strideShard A t).map f = strideShard ((X * A).map f) t := fun t => rfl
  simp only [h]

/-! ### W2. `|·|` is not additive on matrices: R10, R11, R12, R13. -/
example : ∃ (M N : Matrix (Fin 1) (Fin 1) ℝ), (M + N).map abs ≠ M.map abs + N.map abs := by
  refine ⟨Matrix.of fun _ _ => 1, Matrix.of fun _ _ => -1, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00
  norm_num at h00

end M325Guide
