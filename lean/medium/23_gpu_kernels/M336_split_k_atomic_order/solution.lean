/- M336 | Split-K with atomics in any arrival order | 15-20 min | GEMM, split-K, CUDA atomicAdd model, simp only under ∑, finProdFinEquiv, Equiv.sum_comp, Fintype.sum_prod_type_right, induction generalizing, List.foldl, List.Perm.map, List.Perm.sum_eq, Fin.sum_univ_def, mathlib
GOAL
  Split-K CUDA GEMM over ℤ: `A` is M × K and `B` is K × N with M = m, N = n and K = kc·S (row-major in
  the comments: A[r*K + c] is entry (r, c)). The grid has S CTAs along K (`s = blockIdx.z`,
  S = gridDim.z), each covering the whole M × N output. Thread (i, j) of CTA `s` runs the grid-stride
  loop k = s, s + S, …, i.e. loop step kk < kc reads k = s + S·kk = `finProdFinEquiv (kk, s)` (loop step
  first, CTA second), and atomicAdds its partial sum `kernel A B s i j` into C[i*N + j], which starts
  at 0. The adds to one address land in an order the hardware picks, `order i j : List (Fin S)`;
  `List.Perm` (same entries, any order) to `List.finRange S = [0, 1, …, S−1]` says every CTA arrives
  exactly once.
  Prove: the S partial sums add up to entry (i, j) of `A * B`; atomic adds from any start value c0
  give c0 plus the sum of what arrived; and the launch `accum A B order = A * B` for every order.

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M336

variable {m n kc S : ℕ}

-- BEGIN SPEC
-- `for (k = s; k < K; k += S) acc += A[i*K + k] * B[k*N + j]`: thread (i, j) of split-K CTA
-- `s = blockIdx.z` (S = gridDim.z CTAs along K) walks the strided K slice k = s + S·kk, kk < kc.
def kernel (A : Matrix (Fin m) (Fin (kc * S)) ℤ) (B : Matrix (Fin (kc * S)) (Fin n) ℤ)
    (s : Fin S) (i : Fin m) (j : Fin n) : ℤ :=
  ∑ kk : Fin kc, A i (finProdFinEquiv (kk, s)) * B (finProdFinEquiv (kk, s)) j

-- `cudaMemset(C, 0, M*N*sizeof(int))`, then every CTA s runs `atomicAdd(&C[i*N + j], acc)`: the
-- adds to C[i*N + j] land one at a time, in the arrival order `order i j` that the hardware picks.
def accum (A : Matrix (Fin m) (Fin (kc * S)) ℤ) (B : Matrix (Fin (kc * S)) (Fin n) ℤ)
    (order : Fin m → Fin n → List (Fin S)) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => (order i j).foldl (fun c s => c + kernel A B s i j) 0
-- END SPEC

/- SKELETON · sum_kernel_eq_mul_entry
  1. Unfold `kernel` (it sits under `∑ s`, out of `rw`'s reach) and expand
     the product `(A * B) i j`:                                              R1, R2
  2. Reindex the right-hand sum over `Fin (kc * S)` by pairs (kk, s). It is
     the only sum whose index type has the shape `Fin (_ * _)`, so it is the
     one `rw` rewrites:                                                      R3, R4
  3. Split the pair sum with the SECOND component (the CTA `s`) outside, as
     on the left; the rewrite closes the goal:                               R5
-/
-- BEGIN SPEC
theorem sum_kernel_eq_mul_entry (A : Matrix (Fin m) (Fin (kc * S)) ℤ)
    (B : Matrix (Fin (kc * S)) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    ∑ s, kernel A B s i j = (A * B) i j :=
-- END SPEC
  by
    -- WHY: `kernel A B s i j` sits under `∑ s`, where `rw [kernel]` cannot reach it.
    simp only [kernel, Matrix.mul_apply]
    -- WHY: only the right-hand sum runs over a `Fin (_ * _)`, so `rw` reindexes that one. The CTA `s`
    -- is the SECOND component of `(kk, s)`, so `_right` (not `Fintype.sum_prod_type`) puts it outside.
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type_right]

/- SKELETON · foldl_atomicAdd
  1. Induction on the arrival list, with the start value `c0` generalized
     (each add changes it, so `ih` must hold for every start value):        R6
  2. Case `[]`: (automatic)                                                  simp
  3. Case `a :: l`: one add (`c0` becomes `c0 + x a`), then `ih` at that
     start value:                                                            R7, rw [ih]
  4. Peel `x a` off the right-hand sum and regroup; the rewrite closes the
     goal:                                                                   R8, R9, R10
-/
-- BEGIN SPEC
-- `atomicAdd(&C[i*N + j], x s)` for s in arrival order `l`, onto the value `c0` already there.
theorem foldl_atomicAdd (l : List (Fin S)) (x : Fin S → ℤ) (c0 : ℤ) :
    l.foldl (fun c s => c + x s) c0 = c0 + (l.map x).sum :=
-- END SPEC
  by
    -- WHY: each add changes the start value, so `ih` must be stated for every `c0`.
    induction l generalizing c0 with
    | nil => simp
    | cons a l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

/- SKELETON · accum_eq_mul
  1. Matrix equation → one entry (i, j):                                     ext i j
  2. Unfold the launch `accum` and read its entry (i, j):                    rw [accum], R11
  3. The atomic adds are the sum of what arrived (Part 2), from 0:           rw [foldl_atomicAdd], R12
  4. The arrival order is a permutation of `List.finRange S` (that is
     `h i j`): map it through the partial sums and swap the sum:            R13 → R14
  5. The sum over `List.finRange S` is `∑ s`; then Part 1 closes the goal:  R15, rw [sum_kernel_eq_mul_entry]
-/
-- BEGIN SPEC
theorem accum_eq_mul (A : Matrix (Fin m) (Fin (kc * S)) ℤ) (B : Matrix (Fin (kc * S)) (Fin n) ℤ)
    (order : Fin m → Fin n → List (Fin S)) (h : ∀ i j, (order i j).Perm (List.finRange S)) :
    accum A B order = A * B :=
-- END SPEC
  by
    ext i j
    rw [accum, Matrix.of_apply, foldl_atomicAdd, zero_add]
    rw [((h i j).map _).sum_eq, ← Fin.sum_univ_def, sum_kernel_eq_mul_entry]

end M336

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1 is M335's reindexing with one change: the CTA index `s` is the second component of
    `finProdFinEquiv (kk, s)`. Part 2 is a list induction whose hypothesis must work for every start
    value. Part 3 chains Part 2, the permutation `h i j`, and Part 1.
H2. Part 1: `simp only [kernel, Matrix.mul_apply]`, reindex the flat K sum (R3, R4), then
    `Fintype.sum_prod_type_right` (R5). Part 2: `induction l generalizing c0` (R6); the cons case is
    `List.foldl_cons`, `ih`, then `List.map_cons`, `List.sum_cons`, `add_assoc`. Part 3: one entry, then
    Part 2, the permutation (R13, R14), `Fin.sum_univ_def` backwards (R15) and Part 1.
H3. Part 1: `simp only [kernel, Matrix.mul_apply]` then
    `rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type_right]`.
    Part 2: `induction l generalizing c0 with | nil => simp | cons a l ih => …`; in the cons case
    `rw [List.foldl_cons, ih]`, then peel `x a` off the right-hand sum and regroup (R8, R9, R10).
    Part 3: `ext i j`, `rw [accum, Matrix.of_apply, foldl_atomicAdd, zero_add]`. The goal is now
    `(List.map (fun s => kernel A B s i j) (order i j)).sum = (A * B) i j`: build the permutation of
    the two mapped lists from `h i j` (R13), rewrite with its `.sum_eq` (R14), then R15 and Part 1.
-/
