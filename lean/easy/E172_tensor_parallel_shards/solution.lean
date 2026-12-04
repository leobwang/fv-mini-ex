/- E172 | Tensor-parallel shards: a column split gathers, a row split reduces | 2-3 min | tensor parallelism, Megatron-LM, Matrix, Fin k × Fin m, rfl, ext, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, mathlib
GOAL
  Megatron-LM tensor parallelism, reduced to one linear layer `X * W` over ℝ on k ranks (GPUs).
  A dimension of size k·m that is split k ways is the index type `Fin k × Fin m`: index `(s, j)` is
  position `j` of shard `s`. `colShard A s i j = A i (s, j)` is the block of columns rank `s` holds,
  `rowShard B s i j = B (s, i) j` the block of rows. Prove (a) `X * colShard A s = colShard (X * A) s`:
  with the weight split by columns, rank `s` computes shard `s` of the output by itself, and an
  all-gather of the k shards is the whole output. Prove (b) `X * B = ∑ s, colShard X s * rowShard B s`:
  with the contraction dimension split, each rank holds a partial product, and the output is their
  sum (an all-reduce).

GUIDE
  Entries R1–R7: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace E172

-- BEGIN SPEC
-- Column shard s of A: the m columns (s, 0), …, (s, m - 1), the ones rank s holds.
def colShard {d k m : ℕ} (A : Matrix (Fin d) (Fin k × Fin m) ℝ) (s : Fin k) :
    Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun i j => A i (s, j)

-- Row shard s of B: the m rows (s, 0), …, (s, m - 1), the ones rank s holds.
def rowShard {k m e : ℕ} (B : Matrix (Fin k × Fin m) (Fin e) ℝ) (s : Fin k) :
    Matrix (Fin m) (Fin e) ℝ :=
  Matrix.of fun i j => B (s, i) j
-- END SPEC

/- SKELETON · col_split_gathers
  1. Both sides unfold to the same entries, `∑ p, X i p * A p (s, j)`:
     no rewriting is needed, the definitions agree                          R1
-/
-- BEGIN SPEC
theorem col_split_gathers {b d k m : ℕ} (X : Matrix (Fin b) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin k × Fin m) ℝ) (s : Fin k) :
    X * colShard A s = colShard (X * A) s :=
-- END SPEC
  by
    rfl

/- SKELETON · row_split_reduces
  1. Matrix equation → entry (i, j):                                        R2
  2. Left side: the product's entry → a sum over the split index p:         R3
  3. Right side: entry of a sum of matrices → the sum of the entries:       R4
  4. Left side: one sum over pairs p = (s, j) → a double sum:               R5
  5. Right side, under `∑ s`: each rank's product entry → a sum:            R6
  6. Read the shards' entries; both sides are then the same double sum:    R7
-/
-- BEGIN SPEC
theorem row_split_reduces {b k m e : ℕ} (X : Matrix (Fin b) (Fin k × Fin m) ℝ)
    (B : Matrix (Fin k × Fin m) (Fin e) ℝ) :
    X * B = ∑ s, colShard X s * rowShard B s :=
-- END SPEC
  by
    ext i j
    rw [Matrix.mul_apply]
    rw [Matrix.sum_apply]
    rw [Fintype.sum_prod_type]
    -- WHY: the shard products sit under `∑ s`, where `rw` cannot rewrite; `simp only` can.
    simp only [Matrix.mul_apply]
    simp only [colShard, rowShard, Matrix.of_apply]

end E172

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (a) needs no communication: entry (i, j) of each side is the same sum over the inner index,
    straight from the definitions (R1). (b) compares one entry at a time (R2), and the left side's sum
    runs over pairs `(s, j)` that you split into a sum over ranks `s` (R5).
H2. (a): `rfl`. (b): `ext i j`, then `rw` with `Matrix.mul_apply`, `Matrix.sum_apply` and
    `Fintype.sum_prod_type` (R3, R4, R5); what is left sits under `∑ s`, where `rw` cannot reach, so
    finish with `simp only` (R6, R7).
H3. (b): `ext i j; rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]`, then
    `simp only [Matrix.mul_apply, colShard, rowShard, Matrix.of_apply]`.
-/
