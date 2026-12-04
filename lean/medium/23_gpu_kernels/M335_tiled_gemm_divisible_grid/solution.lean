/- M335 | Tiled GEMM on a CTA grid (divisible sizes) | 10-15 min | Matrix.mul_apply, simp only under ∑, finProdFinEquiv, Equiv.sum_comp, Fintype.sum_prod_type, Equiv.apply_symm_apply, GPU kernels, CUDA tiled GEMM, mathlib
GOAL
  Tiled CUDA GEMM over ℤ, sizes divisible by the tiles: `A` is (gm·BM) × (gk·BK), `B` is (gk·BK) × (gn·BN).
  CTA (thread block) `(bm, bn)` of a gm × gn grid walks K in `gk` shared-memory tiles of width BK (`tileA`,
  `tileB`); its thread `(ti, tj)` (BM × BN per CTA) computes `kernel` for output row ti + BM·bm
  (= `finProdFinEquiv (bm, ti)`), column tj + BN·bn. Prove it is that entry of `A * B` (Mathlib's product),
  and that the assembled output `tiledGemm A B = A * B`.

GUIDE
  Entries R1–R8: one per tactic or lemma, with the proof state before and after.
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
  fun ti kk => A (finProdFinEquiv (bm, ti)) (finProdFinEquiv (t, kk))

-- `Bs[kk][tj] = B[(t*BK + kk)*N + bn*BN + tj]`: CTA column-block `bn` loads K-tile `t` of `B`.
def tileB (B : Matrix (Fin (gk * BK)) (Fin (gn * BN)) ℤ) (t : Fin gk) (bn : Fin gn) :
    Matrix (Fin BK) (Fin BN) ℤ :=
  fun kk tj => B (finProdFinEquiv (t, kk)) (finProdFinEquiv (bn, tj))

-- `for (t = 0; t < K/BK; ++t) { load As, Bs; __syncthreads();
--    for (kk = 0; kk < BK; ++kk) acc += As[ti][kk] * Bs[kk][tj]; __syncthreads(); }`
-- Thread (ti, tj) of CTA (bm, bn): the inner loop is entry (ti, tj) of the tile product As * Bs.
def kernel (A : Matrix (Fin (gm * BM)) (Fin (gk * BK)) ℤ)
    (B : Matrix (Fin (gk * BK)) (Fin (gn * BN)) ℤ)
    (bm : Fin gm) (bn : Fin gn) (ti : Fin BM) (tj : Fin BN) : ℤ :=
  ∑ t : Fin gk, (tileA A bm t * tileB B t bn) ti tj

-- `C[(bm*BM + ti)*N + bn*BN + tj] = acc`: output (i, j) is written by the thread that
-- `finProdFinEquiv.symm` decodes it to: i ↦ (bm, ti), j ↦ (bn, tj).
def tiledGemm (A : Matrix (Fin (gm * BM)) (Fin (gk * BK)) ℤ)
    (B : Matrix (Fin (gk * BK)) (Fin (gn * BN)) ℤ) : Matrix (Fin (gm * BM)) (Fin (gn * BN)) ℤ :=
  fun i j => kernel A B (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
    (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
-- END SPEC

/- SKELETON · kernel_eq_mul_entry
  1. Unfold `kernel` and expand BOTH matrix products, including the tile
     product inside `∑ t, …`, which `rw` cannot reach:                      R1, R3 (R2 is the lemma)
  2. Reindex the right-hand sum over `Fin (gk * BK)` by pairs (t, kk):        R4, R5
  3. Split the sum over pairs into `∑ t, ∑ kk` (tile first, as the loop):    R6
  4. Unfold `tileA`, `tileB`; the two sides are then the same sum:           R1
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
    simp only [tileA, tileB]

/- SKELETON · tiledGemm_eq_mul
  1. Matrix equation → one entry (i, j):                                     ext i j
  2. Unfold `tiledGemm`, then rewrite with Part 1 (`kernel_eq_mul_entry`):   R1, rw [kernel_eq_mul_entry]
  3. Re-encode the decoded indices, for i and for j:
       `((e.symm i).1, (e.symm i).2)` → `e.symm i`                          R7
       `e (e.symm i)` → `i`                                                 R8
-/
-- BEGIN SPEC
theorem tiledGemm_eq_mul (A : Matrix (Fin (gm * BM)) (Fin (gk * BK)) ℤ)
    (B : Matrix (Fin (gk * BK)) (Fin (gn * BN)) ℤ) :
    tiledGemm A B = A * B :=
-- END SPEC
  by
    ext i j
    rw [tiledGemm, kernel_eq_mul_entry]
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

end M335

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1: both sides are sums. After expanding the products, the left runs over tiles `t` and offsets
    `kk`, the right over the flat index `Fin (gk * BK)`. Make the right side look like the left.
H2. Part 1: `simp only [kernel, Matrix.mul_apply]`, then rewrite the right-hand sum through
    `finProdFinEquiv` (R5) and split the pair sum (R6). Part 2: one entry, Part 1, then undo the decode.
H3. Part 1: `rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]`, then `simp only [tileA, tileB]`.
    Part 2: after `ext i j; rw [tiledGemm, kernel_eq_mul_entry]`, `simp only [Prod.mk.eta, Equiv.apply_symm_apply]`.
-/
