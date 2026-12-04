/- Guide for E174 (The naive GEMM kernel is matrix multiplication).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (an elementwise-add kernel, a
product with inner dimension 2).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

open Matrix

namespace E174Guide

/-! # Part R · Reference entries -/

/-! ## Matrix equation → one entry -/

/-! ### R1. `ext i j` (lemma `Matrix.ext`) · goal `M = N` → context gains `i j`, goal is entry (i, j)
Works for any sizes: `i : Fin m` indexes rows, `j : Fin n` columns. -/
example {α : Type} {m n : ℕ} (M N : Matrix (Fin m) (Fin n) α) (h : ∀ i j, M i j = N i j) :
    M = N := by
  ext i j
  exact h i j

/-! ## Unfolding a kernel and reading its entries -/

/-- A doubling kernel: thread (i, j) stores `2 * A i j`. -/
def dbl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => 2 * A i j

/-- The work of one thread of a squaring kernel. -/
def sqThread {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) : ℤ :=
  A i j * A i j

/-! ### R2. `rw [D]` · goal: the defined name `D`, applied to all its arguments → its body
Works on a matrix-valued definition and on a number-valued one alike. -/
example {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (P : Matrix (Fin m) (Fin n) ℤ → Prop)
    (h : P (Matrix.of fun i j => 2 * A i j)) : P (dbl A) := by
  rw [dbl]
  exact h

example {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) (P : ℤ → Prop)
    (h : P (A i j * A i j)) : P (sqThread A i j) := by
  rw [sqThread]
  exact h

/-! ### R3. `rw [Matrix.of_apply]` · goal: entry (i, j) of `Matrix.of f` → `f i j`
`Matrix.of_apply : of f i j = f i j`. When `f` is a `fun`, `rw` also substitutes `i j` into it. -/
example {α : Type} {m n : ℕ} (g : Fin n → Fin m → α) (i : Fin m) (j : Fin n) (P : α → Prop)
    (h : P (g j i)) : P (Matrix.of (fun r c => g c r) i j) := by
  rw [Matrix.of_apply]
  exact h

/-! ## Entries of a product -/

/-! ### R4. `rw [Matrix.mul_apply]` · goal: entry (i, k) of `M * N` → a sum over the inner index
`Matrix.mul_apply : (M * N) i k = ∑ j, M i j * N j k`. -/
example {α : Type} [Mul α] [AddCommMonoid α] {m l n : ℕ} (M : Matrix (Fin m) (Fin l) α)
    (N : Matrix (Fin l) (Fin n) α) (i : Fin m) (k : Fin n) (P : α → Prop)
    (h : P (∑ j, M i j * N j k)) : P ((M * N) i k) := by
  rw [Matrix.mul_apply]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- Elementwise add, `C[i * N + j] = A[i * N + j] + B[i * N + j]`: one thread. -/
def addThread {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) : ℤ :=
  A i j + B i j

/-- Elementwise add: the launch, one thread per entry. -/
def addK {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => addThread A B i j

/-! ### W1. The elementwise-add kernel computes `A + B`: R1, R2, R3, R2, then `Matrix.add_apply`
(`(A + B) i j = A i j + B i j`). The last `rw` leaves `a = a`, which it closes by itself. -/
example {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) : addK A B = A + B := by
  ext i j
  rw [addK]
  rw [Matrix.of_apply]
  rw [addThread]
  rw [Matrix.add_apply]

/-! ### W2. A product with inner dimension 2, entry by entry: R4, then `Fin.sum_univ_two`
(`∑ j : Fin 2, f j = f 0 + f 1`). -/
example {m n : ℕ} (M : Matrix (Fin m) (Fin 2) ℤ) (N : Matrix (Fin 2) (Fin n) ℤ) (i : Fin m)
    (k : Fin n) : (M * N) i k = M i 0 * N 0 k + M i 1 * N 1 k := by
  rw [Matrix.mul_apply]
  rw [Fin.sum_univ_two]

end E174Guide
