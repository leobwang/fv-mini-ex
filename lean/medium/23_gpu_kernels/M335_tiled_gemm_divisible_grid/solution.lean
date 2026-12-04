/- M335 | Tiled GEMM on a CTA grid (divisible sizes) | 10-15 min | GEMM, CUDA tiled kernel model, Matrix.mul_apply, simp only under ∑, finProdFinEquiv, Equiv.sum_comp, Fintype.sum_prod_type, Matrix.of_apply, Equiv.apply_symm_apply, mathlib
GOAL
  Shared-memory tiled CUDA GEMM over ℤ with sizes divisible by the tiles: `A` is M × K and `B` is K × N,
  where M = gm·BM, K = gk·BK, N = gn·BN. The CUDA comments store matrices row-major: A[r*K + c] is
  entry (r, c) of A, and likewise B[r*N + c], C[r*N + c] for B and the result C = A * B. The grid has
  gm × gn CTAs (thread blocks) of BM × BN threads. CTA `(bm, bn)` walks K in gk tiles of width BK,
  loading `tileA`, `tileB` into shared memory; its thread `(ti, tj)` computes `kernel` for output row
  ti + BM·bm = `finProdFinEquiv (bm, ti)` and column tj + BN·bn.
  Prove `kernel` is that entry of `A * B` (Mathlib's product), and the launch `tiledGemm A B = A * B`.

GUIDE
  Entries R1–R9: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M335

variable {gm gn gk BM BN BK : ℕ}

-- BEGIN SPEC
-- `As[ti][kk] = A[(bm*BM + ti)*K + t*BK + kk]`: CTA row-block `bm` loads K-tile `t` of `A` into
-- shared memory (row `ti`, column `kk` of the BM × BK tile).
def tileA (A : Matrix (Fin (gm * BM)) (Fin (gk * BK)) ℤ) (bm : Fin gm) (t : Fin gk) :
    Matrix (Fin BM) (Fin BK) ℤ :=
  Matrix.of fun ti kk => A (finProdFinEquiv (bm, ti)) (finProdFinEquiv (t, kk))

-- `Bs[kk][tj] = B[(t*BK + kk)*N + bn*BN + tj]`: CTA column-block `bn` loads K-tile `t` of `B`.
def tileB (B : Matrix (Fin (gk * BK)) (Fin (gn * BN)) ℤ) (t : Fin gk) (bn : Fin gn) :
    Matrix (Fin BK) (Fin BN) ℤ :=
  Matrix.of fun kk tj => B (finProdFinEquiv (t, kk)) (finProdFinEquiv (bn, tj))

-- `for (t = 0; t < K/BK; ++t) { load As, Bs; __syncthreads();
--    for (kk = 0; kk < BK; ++kk) acc += As[ti][kk] * Bs[kk][tj]; __syncthreads(); }`
-- Thread (ti, tj) of CTA (bm, bn): the inner loop is entry (ti, tj) of the tile product As * Bs.
def kernel (A : Matrix (Fin (gm * BM)) (Fin (gk * BK)) ℤ)
    (B : Matrix (Fin (gk * BK)) (Fin (gn * BN)) ℤ)
    (bm : Fin gm) (bn : Fin gn) (ti : Fin BM) (tj : Fin BN) : ℤ :=
  ∑ t : Fin gk, (tileA A bm t * tileB B t bn) ti tj

-- The launch, `C[(bm*BM + ti)*N + bn*BN + tj] = acc`: output (i, j) is stored by the thread that
-- `finProdFinEquiv.symm` decodes it to: i ↦ (bm, ti), j ↦ (bn, tj).
def tiledGemm (A : Matrix (Fin (gm * BM)) (Fin (gk * BK)) ℤ)
    (B : Matrix (Fin (gk * BK)) (Fin (gn * BN)) ℤ) : Matrix (Fin (gm * BM)) (Fin (gn * BN)) ℤ :=
  Matrix.of fun i j => kernel A B (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
    (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
-- END SPEC

/- SKELETON · kernel_eq_mul_entry
  1. Unfold `kernel` and expand BOTH matrix products, including the tile
     product inside `∑ t, …`, which `rw` cannot reach:                      R1, R3 (R2 is the lemma)
  2. Reindex the right-hand sum over `Fin (gk * BK)` by pairs (t, kk):        R4, R5
  3. Split the sum over pairs into `∑ t, ∑ kk` (tile first, as the loop):    R6
  4. Unfold `tileA`, `tileB` and read their `Matrix.of` entries; the two
     sides are then the same sum and the step closes the goal:              R1, R7
-/
-- BEGIN SPEC
theorem kernel_eq_mul_entry (A : Matrix (Fin (gm * BM)) (Fin (gk * BK)) ℤ)
    (B : Matrix (Fin (gk * BK)) (Fin (gn * BN)) ℤ)
    (bm : Fin gm) (bn : Fin gn) (ti : Fin BM) (tj : Fin BN) :
    kernel A B bm bn ti tj = (A * B) (finProdFinEquiv (bm, ti)) (finProdFinEquiv (bn, tj)) :=
-- END SPEC
  by
    simp only [kernel, Matrix.mul_apply]
    -- WHY: `rw [Matrix.mul_apply]` would miss the tile product, which sits under `∑ t`.
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [tileA, tileB, Matrix.of_apply]

/- SKELETON · tiledGemm_eq_mul
  1. Matrix equation → one entry (i, j):                                     ext i j
  2. Unfold the launch `tiledGemm`, read its entry (i, j), then use Part 1:  R1, R7, rw [kernel_eq_mul_entry]
  3. Re-encode the decoded indices, for i and for j:
       `((e.symm i).1, (e.symm i).2)` → `e.symm i`                          R8
       `e (e.symm i)` → `i`                                                 R9
-/
-- BEGIN SPEC
theorem tiledGemm_eq_mul (A : Matrix (Fin (gm * BM)) (Fin (gk * BK)) ℤ)
    (B : Matrix (Fin (gk * BK)) (Fin (gn * BN)) ℤ) :
    tiledGemm A B = A * B :=
-- END SPEC
  by
    ext i j
    rw [tiledGemm, Matrix.of_apply, kernel_eq_mul_entry]
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

end M335

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1: both sides are sums. After expanding the products, the left runs over tiles `t` and offsets
    `kk`, the right over the flat index `Fin (gk * BK)`. Make the right side look like the left.
H2. Part 1: `simp only [kernel, Matrix.mul_apply]`, then rewrite the right-hand sum through
    `finProdFinEquiv` (R4, R5) and split the pair sum (R6). Part 2: one entry, Part 1, then undo the decode.
H3. Part 1: `rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]`, then
    `simp only [tileA, tileB, Matrix.of_apply]`. Part 2:
    `ext i j; rw [tiledGemm, Matrix.of_apply, kernel_eq_mul_entry]`; then undo the decode of i and j (R8, R9).
-/
