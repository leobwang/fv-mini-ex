/- E174 | The naive GEMM kernel is matrix multiplication | 2 min | GEMM, CUDA kernel model, Matrix, Matrix.of, ext, Matrix.mul_apply, mathlib
GOAL
  `Matrix (Fin m) (Fin k) ℤ` is an m × k integer matrix (`A i p` = row i, column p, from 0), and
  `A * B` is Mathlib's matrix product. The naive CUDA GEMM launches one thread per output entry:
  thread (row, col) runs the whole K loop, `kernel A B row col = ∑ p : Fin k, A row p * B p col`
  (sum over p = 0, …, k - 1). `naive A B = Matrix.of fun row col => kernel A B row col` is the
  m × n matrix those threads store (`Matrix.of f` is the matrix with entries `f row col`).
  Prove `naive A B = A * B`: the kernel computes the matrix product.

GUIDE
  Entries R1–R4: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace E174

-- BEGIN SPEC
-- One CUDA thread (row, col) of the naive kernel, its K loop over ℤ:
--   int acc = 0; for (int p = 0; p < K; ++p) acc += A[row * K + p] * B[p * N + col];
def kernel {m n k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) (B : Matrix (Fin k) (Fin n) ℤ)
    (row : Fin m) (col : Fin n) : ℤ :=
  ∑ p : Fin k, A row p * B p col

-- The launch: an m × n grid of threads (the guard `row < M && col < N` is the type `Fin`),
-- thread (row, col) storing its result:   C[row * N + col] = acc;
def naive {m n k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) (B : Matrix (Fin k) (Fin n) ℤ) :
    Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun row col => kernel A B row col
-- END SPEC

/- SKELETON · naive_eq_mul
  1. Matrix equation → the entry (i, j) that thread (i, j) writes:          R1
  2. Left side: unfold the launch, read its entry (i, j), unfold the thread: R2 → R3 → R2
  3. Right side: the product's entry (i, j) → the same sum; the rewrite
     then closes the goal by itself:                                         R4
-/
-- BEGIN SPEC
theorem naive_eq_mul {m n k : ℕ} (A : Matrix (Fin m) (Fin k) ℤ) (B : Matrix (Fin k) (Fin n) ℤ) :
    naive A B = A * B :=
-- END SPEC
  by
    ext i j
    rw [naive, Matrix.of_apply, kernel, Matrix.mul_apply]

end E174

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two matrices are equal when every entry is (R1), and entry (i, j) of `naive A B` is exactly what
    thread (i, j) computed. Compare one entry at a time.
H2. Left side: `naive` → `Matrix.of …` → its entry (i, j) → `kernel A B i j` → `∑ p, A i p * B p j`
    (R2, R3, R2). Right side: `Matrix.mul_apply` turns `(A * B) i j` into the same sum (R4).
H3. `ext i j`, then `rw [naive, Matrix.of_apply, kernel, Matrix.mul_apply]`.
-/
