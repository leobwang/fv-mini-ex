/- H198 | Tiled GEMM with ragged edges: masked loads and guarded stores | 1-1.5 h | GEMM, CUDA tiled kernel model, ragged tiles, ceil division, masked loads, guarded stores, row-major flat addresses, finProdFinEquiv, Equiv.injective, dite, ExistsUnique, Nat.div_mod_unique, Finset.sum_range_add, Finset.sum_subset, Fin.sum_univ_eq_sum_range, induction, omega, mathlib
GOAL
  Tiled CUDA GEMM (general matrix multiply, C = A·B) over ℤ with ANY sizes: `A` is M × K, `B` is K × N,
  and the tile sizes BM, BN, BK need not divide them. Matrices are row-major: A[r*K + c] is entry (r, c),
  and C[a] with a = col + N·row is entry (row, col) of C; for `i : Fin M`, `j : Fin N` that address is
  `finProdFinEquiv (i, j)`, Mathlib's bijection Fin M × Fin N ≃ Fin (M * N) with value ↑j + N·↑i.
  Shared memory is abstracted: each read of the tiles As/Bs is modeled as the masked global load it
  copies (the barriers are not modeled). `cdiv a b = ⌈a / b⌉` is ceiling division. The grid has
  cdiv M BM × cdiv N BN CTAs (thread blocks) of BM × BN threads, so edge CTAs stick out past C.
  `ldA A r c` is entry (r, c) of `A`, masked to 0 when r ≥ M or c ≥ K; likewise `ldB`. Thread (ti, tj)
  of CTA (bm, bn) has row ti + BM·bm and column tj + BN·bn; `kernel` is its accumulator after cdiv K BK
  K-tiles of width BK. `Stores … bm bn ti tj a`: that thread is in the grid, passes the store guard
  `row < M && col < N`, and writes address a of C.
  Prove: no guarded store leaves C (a < M·N); every address a < M·N is stored by exactly one thread
  (`∃!`, "there is exactly one"); the thread storing the address of (i, j) stores `(A * B) i j`
  (Mathlib's product); and the launch `tiledGemm A B … = A * B`.

GUIDE
  Entries R1–R32: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H198

variable {M N K : ℕ}

-- BEGIN SPEC
-- `#define CDIV(a, b) (((a) + (b) - 1) / (b))`: ceiling division. The launch is
-- `dim3 grid(CDIV(N, BN), CDIV(M, BM))`, and the K loop runs `CDIV(K, BK)` tiles.
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

-- `As[ti][kk] = (row < M && col < K) ? A[row*K + col] : 0`: the masked load of A (other = 0),
-- with row = bm*BM + ti and col = t*BK + kk (below: ti + BM * bm, kk + BK * t).
def ldA (A : Matrix (Fin M) (Fin K) ℤ) (r c : ℕ) : ℤ :=
  if h : r < M ∧ c < K then A ⟨r, h.1⟩ ⟨c, h.2⟩ else 0

-- `Bs[kk][tj] = (row < K && col < N) ? B[row*N + col] : 0`: the masked load of B (other = 0),
-- with row = t*BK + kk and col = bn*BN + tj (below: kk + BK * t, tj + BN * bn).
def ldB (B : Matrix (Fin K) (Fin N) ℤ) (r c : ℕ) : ℤ :=
  if h : r < K ∧ c < N then B ⟨r, h.1⟩ ⟨c, h.2⟩ else 0

-- `for (t = 0; t < CDIV(K, BK); ++t) { load As, Bs (masked); __syncthreads();
--    for (kk = 0; kk < BK; ++kk) acc += As[ti][kk] * Bs[kk][tj]; __syncthreads(); }`
-- Thread (ti, tj) of CTA (bm, bn): its accumulator `acc` after the K loop. Each read of
-- As[ti][kk] / Bs[kk][tj] is the masked global load that filled it.
def kernel (A : Matrix (Fin M) (Fin K) ℤ) (B : Matrix (Fin K) (Fin N) ℤ) (BM BN BK : ℕ)
    (bm bn ti tj : ℕ) : ℤ :=
  ∑ t ∈ Finset.range (cdiv K BK), ∑ kk ∈ Finset.range BK,
    ldA A (ti + BM * bm) (kk + BK * t) * ldB B (kk + BK * t) (tj + BN * bn)

-- `if (row < M && col < N) C[row*N + col] = acc;` with row = bm*BM + ti, col = bn*BN + tj
-- (below: ti + BM * bm, tj + BN * bn, and the address col + N * row): thread (ti, tj) of
-- CTA (bm, bn) is in the grid, passes the guard, and writes address a of C.
def Stores (M N BM BN : ℕ) (bm bn ti tj a : ℕ) : Prop :=
  (bm < cdiv M BM ∧ bn < cdiv N BN ∧ ti < BM ∧ tj < BN) ∧
    (ti + BM * bm < M ∧ tj + BN * bn < N) ∧ (tj + BN * bn) + N * (ti + BM * bm) = a

-- The launch: entry (i, j) of C is the `acc` of the thread that stores its address,
-- CTA (i / BM, j / BN), thread (i % BM, j % BN).
def tiledGemm (A : Matrix (Fin M) (Fin K) ℤ) (B : Matrix (Fin K) (Fin N) ℤ) (BM BN BK : ℕ) :
    Matrix (Fin M) (Fin N) ℤ :=
  Matrix.of fun i j => kernel A B BM BN BK (↑i / BM) (↑j / BN) (↑i % BM) (↑j % BN)
-- END SPEC

/- SKELETON · le_mul_cdiv   (milestone 1: used by div_lt_cdiv and kernel_eq_mul_entry)
  The grid covers the matrix: cdiv a b tiles of width b reach at least a.
  1. Add the division facts for (a + b - 1) / b to the context:
       quotient and remainder recombine to a + b - 1                         R1
       the remainder is < b                                                   R2
  2. Unfold `cdiv`, so the goal shows the same quotient as the context:      R3
  3. Linear arithmetic, with the product b * ((a + b - 1) / b) as one atom:  R4
-/
-- MILESTONE (optional: change or delete)
theorem le_mul_cdiv {a b : ℕ} (hb : 0 < b) : a ≤ b * cdiv a b := by
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  -- WHY: `omega` does not unfold `cdiv`; it must see the same product b * ((a + b - 1) / b) as h1.
  rw [cdiv]
  omega

/- SKELETON · div_lt_cdiv   (milestone 2: used by stored_once and tiledGemm_eq_mul)
  Prove le_mul_cdiv first. The CTA index i / b of an in-bounds row is inside the grid.
  1. Add milestone 1 for this `a` to the context:                             have h := le_mul_cdiv …
  2. Division bound → multiplication bound; it comes out as `cdiv a b * b`:   R5
  3. Turn it into `b * cdiv a b`, the order of h:                             rw [Nat.mul_comm]
  4. Close with linear arithmetic (the product is one atom, as in h):         R4
-/
-- MILESTONE (optional: change or delete)
theorem div_lt_cdiv {a b i : ℕ} (hb : 0 < b) (hi : i < a) : i / b < cdiv a b := by
  have h := le_mul_cdiv (a := a) hb
  rw [Nat.div_lt_iff_lt_mul hb]
  -- WHY: `omega` treats `cdiv a b * b` and `b * cdiv a b` as two unrelated atoms.
  rw [Nat.mul_comm]
  omega

/- SKELETON · tile_sum   (milestone 3: used by kernel_eq_mul_entry)
  g tiles of width B, offset kk in tile t at kk + B * t, cover 0, …, B * g - 1 once.
  1. Induction on the number of tiles g:                                      R6
  2. g = 0: both sides are empty sums (automatic):                            simp
  3. g + 1: peel the last tile off the LEFT outer sum (the right sum's
     bound `B * (g + 1)` is not of the form `_ + 1`, so it is not hit):       R7
       then the induction hypothesis:                                          rw [ih]
       `B * (g + 1)` → `B * g + B`:                                            R8
       split the right sum at B * g (only `range (B * g + B)` fits):           R9
  4. The last tile reads f (kk + B * g), the split reads f (B * g + x):
     commute the sum inside the binder; the sides then agree and it closes:   R10
-/
-- MILESTONE (optional: change or delete)
theorem tile_sum (f : ℕ → ℤ) (g B : ℕ) :
    ∑ t ∈ Finset.range g, ∑ kk ∈ Finset.range B, f (kk + B * t) =
      ∑ k ∈ Finset.range (B * g), f k := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]
    -- WHY: the term mentions the bound variable, so `rw [Nat.add_comm (B * g)]` cannot reach it.
    simp only [Nat.add_comm (B * g)]

/- SKELETON · pad_sum   (milestone 4: used by kernel_eq_mul_entry)
  Masked-off terms (index ≥ K) are 0, so summing past K changes nothing.
  1. Flip the equation, so the smaller sum is on the left:                    R11
  2. Smaller index set, the extra terms are 0: two goals                      R12
  3. range K ⊆ range L:                                                       R13
  4. Extra terms: introduce k, its membership facts; turn `k ∉ range K` into
     K ≤ k and apply hf:                                                      R14
-/
-- MILESTONE (optional: change or delete)
theorem pad_sum (f : ℕ → ℤ) {K L : ℕ} (hKL : K ≤ L) (hf : ∀ k, K ≤ k → f k = 0) :
    ∑ k ∈ Finset.range L, f k = ∑ k ∈ Finset.range K, f k := by
  symm
  apply Finset.sum_subset
  · exact Finset.range_subset_range.mpr hKL
  · intro k _ hk
    exact hf k (by simpa using hk)

/- SKELETON · masked_dot   (milestone 5: used by kernel_eq_mul_entry)
  In bounds, the masked loads are the entries, so the masked dot product is (A * B) i j.
  1. (Optional, for readability) expand the product into a sum over `Fin K`;
     step 3 unfolds `(A * B) i j` by itself if you skip it:                   R15
  2. Turn the left sum over `range K` into a sum over `Fin K` (only the
     left sum is a `range` sum; R16 is used right to left):                  R16
  3. Compare the two sums term by term: introduce k and its membership:       R17
  4. Unfold `ldA`, `ldB`; both masks are true (i < M, k < K, j < N);
     the sides then agree and the rewrite closes the goal:                   R3, R18
-/
-- MILESTONE (optional: change or delete)
theorem masked_dot (A : Matrix (Fin M) (Fin K) ℤ) (B : Matrix (Fin K) (Fin N) ℤ)
    (i : Fin M) (j : Fin N) :
    ∑ k ∈ Finset.range K, ldA A i k * ldB B k j = (A * B) i j := by
  rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [ldA, ldB, dif_pos ⟨i.2, k.2⟩, dif_pos ⟨k.2, j.2⟩]

/- SKELETON · store_in_bounds
  In this theorem and the three spec theorems below, `:=` ends the spec and the hole is the
  `sorry` on the line after `-- END SPEC`: replace it with `by` and indented tactics (the
  milestones already start with `:= by`). Without `by`, Lean reads the first tactic as a term:
  `obtain ⟨-, …⟩ := h` gives "unexpected token ','; expected term", `ext i j` gives
  "Unknown identifier `ext`".
  The guard keeps every store inside C: a guarded thread's (row, col) is a point of
  Fin M × Fin N, and its address is that point's `finProdFinEquiv` value.
  1. Keep the guard (row < M, col < N) and the address equation of `h`:       R19
  2. Write the goal's `a` as col + N * row (the address equation, backwards): rw [← he]
  3. Pack row, col into `Fin M`, `Fin N` with the guard; the address of that
     pair is a `Fin (M * N)`, so its value is < M * N:                        R20
-/
-- BEGIN SPEC
theorem store_in_bounds {BM BN bm bn ti tj a : ℕ} (h : Stores M N BM BN bm bn ti tj a) :
    a < M * N :=
-- END SPEC
  by
    obtain ⟨-, ⟨hr, hc⟩, he⟩ := h
    rw [← he]
    -- WHY: the guard is exactly what lets (row, col) be packed into Fin M × Fin N.
    exact (finProdFinEquiv (⟨_, hr⟩, ⟨_, hc⟩)).isLt

/- SKELETON · stored_once
  Prove div_lt_cdiv first. (Start the proof with `by` after `-- END SPEC`.)
  Address a decodes to row a / N, column a % N; the thread for them is
  CTA (a / N / BM, a % N / BN), thread (a / N % BM, a % N % BN).
  0. N is not 0, since a < M * N:                                             R21
  1. Name the witness, leaving "it stores a" and "any storer equals it":     R22
  2. Existence: beta-reduce the `fun p => …` and its pair projections,
     unfold `Stores`:                                                         R23, R3
     recombine three times: the row `a / N % BM + BM * (a / N / BM)` → a / N
     and the column → a % N (each rewrite hits one of them), then the
     address `a % N + N * (a / N)` → a, which appears only after both:        R24
     then the four grid bounds (div_lt_cdiv, R2), the guard (a / N < M by R5
     from ha; a % N < N by R2) and the address equation (rfl)
  3. Uniqueness: split the 4-tuple into ((bm, bn), (ti, tj)) and the storing
     hypothesis h; keep ti < BM, tj < BN, the column guard and the address
     equation (`dsimp only at h` first is optional, for readability):         R25, R19 (R23)
  4. Decode twice. The column guard and the address give a / N = row and
     a % N = col; feed each (`.symm`) to a second decode by BM and by BN:
     a / N / BM = bm, a / N % BM = ti (and for bn, tj):                       R26
     rewrite with the four results; the rewrite closes the goal
-/
-- BEGIN SPEC
theorem stored_once {BM BN : ℕ} (hBM : 0 < BM) (hBN : 0 < BN) (a : ℕ) (ha : a < M * N) :
    ∃! p : (ℕ × ℕ) × (ℕ × ℕ), Stores M N BM BN p.1.1 p.1.2 p.2.1 p.2.2 a :=
-- END SPEC
  by
    have hN : 0 < N := Nat.pos_of_lt_mul_left ha
    refine ⟨((a / N / BM, a % N / BN), (a / N % BM, a % N % BN)), ?_, ?_⟩
    · -- WHY: the goal is `(fun p => Stores …) (pair)`; `rw [Stores]` cannot see `Stores` until beta.
      dsimp only
      rw [Stores, Nat.mod_add_div, Nat.mod_add_div, Nat.mod_add_div]
      have hi : a / N < M := (Nat.div_lt_iff_lt_mul hN).mpr ha
      have hj : a % N < N := Nat.mod_lt a hN
      exact ⟨⟨div_lt_cdiv hBM hi, div_lt_cdiv hBN hj, Nat.mod_lt _ hBM, Nat.mod_lt _ hBN⟩,
        ⟨hi, hj⟩, rfl⟩
    · rintro ⟨⟨bm, bn⟩, ⟨ti, tj⟩⟩ h
      dsimp only at h
      obtain ⟨⟨-, -, hti, htj⟩, ⟨-, hc⟩, he⟩ := h
      -- WHY: the column guard `hc` is what makes the address decode to (row, col).
      obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hN).mpr ⟨he, hc⟩
      obtain ⟨h3, h4⟩ := (Nat.div_mod_unique hBM).mpr ⟨h1.symm, hti⟩
      obtain ⟨h5, h6⟩ := (Nat.div_mod_unique hBN).mpr ⟨h2.symm, htj⟩
      rw [h3, h4, h5, h6]

/- SKELETON · kernel_eq_mul_entry
  Prove milestones 1, 3, 4 and 5 first. (Start the proof with `by` after `-- END SPEC`.)
  1. Keep the guard (row < M, col < N) and the address equation of `h`:       R19
  2. The guard packs (row, col) into Fin M × Fin N; its address equals that of
     (i, j), and `finProdFinEquiv` is injective, so the pairs are equal:      R27
  3. Pair equation → two index equations row = ↑i, col = ↑j:                  R28, R19
  4. Unfold `kernel`; replace the row and column by i and j (no bound
     variable in them, so `rw` reaches under ∑):                              R3, rw [hrow, hcol]
  5. Merge the tile loops into one sum over range (BK * cdiv K BK) with
     milestone 3, giving its `f` explicitly (`rw [tile_sum]` alone fails):    R29
  6. Cut the sum back to range K with milestone 4 and milestone 1 for the
     bound; the zero-tail fact is left as a SECOND goal:                      R30
  7. Milestone 5; the rewrite closes the main goal:                           rw [masked_dot]
  8. The tail: introduce k and K ≤ k; unfold `ldA`; its mask is false;
     then 0 * x = 0:                                                          R3, R31, zero_mul
-/
-- BEGIN SPEC
theorem kernel_eq_mul_entry (A : Matrix (Fin M) (Fin K) ℤ) (B : Matrix (Fin K) (Fin N) ℤ)
    {BM BN BK : ℕ} (hBK : 0 < BK) {bm bn ti tj : ℕ} (i : Fin M) (j : Fin N)
    (h : Stores M N BM BN bm bn ti tj (finProdFinEquiv (i, j))) :
    kernel A B BM BN BK bm bn ti tj = (A * B) i j :=
-- END SPEC
  by
    obtain ⟨-, ⟨hr, hc⟩, he⟩ := h
    -- WHY: `Fin.ext he` is the address equation read as an equation in Fin (M * N); the guard
    -- builds the left pair. `injective` needs that pair spelled out, it cannot guess it.
    have key : ((⟨_, hr⟩, ⟨_, hc⟩) : Fin M × Fin N) = (i, j) :=
      finProdFinEquiv.injective (Fin.ext he)
    simp only [Prod.mk.injEq, Fin.ext_iff] at key
    obtain ⟨hrow, hcol⟩ := key
    -- WHY: `tile_sum`'s `f (kk + B * t)` is not a pattern `rw` can solve for `f`; give `f`.
    rw [kernel, hrow, hcol, tile_sum (fun k => ldA A i k * ldB B k j)]
    rw [pad_sum _ (le_mul_cdiv hBK), masked_dot]
    intro k hk
    rw [ldA, dif_neg (by omega), zero_mul]

/- SKELETON · tiledGemm_eq_mul
  Prove kernel_eq_mul_entry first. (Start the proof with `by` after `-- END SPEC`.)
  1. Matrix equation → one entry (i, j):                                      ext i j
  2. Reduce to "the decoded thread stores the address of (i, j)" with
     kernel_eq_mul_entry; `apply` unfolds the launch and its `Matrix.of`
     entry by itself:                                                         R32
       goal left: Stores M N BM BN (↑i / BM) (↑j / BN) (↑i % BM) (↑j % BN) ↑(finProdFinEquiv (i, j))
  3. As in the existence half of stored_once: unfold `Stores`, recombine the
     row and the column, then the bounds (`i.2 : ↑i < M`), the guard, and
     the address (`rfl`: the value of `finProdFinEquiv (i, j)` is ↑j + N * ↑i
     by definition, R20):                                                     R3, R24, div_lt_cdiv, R2
-/
-- BEGIN SPEC
theorem tiledGemm_eq_mul (A : Matrix (Fin M) (Fin K) ℤ) (B : Matrix (Fin K) (Fin N) ℤ)
    {BM BN BK : ℕ} (hBM : 0 < BM) (hBN : 0 < BN) (hBK : 0 < BK) :
    tiledGemm A B BM BN BK = A * B :=
-- END SPEC
  by
    ext i j
    apply kernel_eq_mul_entry A B hBK i j
    rw [Stores, Nat.mod_add_div, Nat.mod_add_div]
    -- WHY: the last `rfl` is `↑j + N * ↑i = ↑(finProdFinEquiv (i, j))`, true by definition.
    exact ⟨⟨div_lt_cdiv hBM i.2, div_lt_cdiv hBN j.2, Nat.mod_lt _ hBM, Nat.mod_lt _ hBN⟩,
      ⟨i.2, j.2⟩, rfl⟩

end H198

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Four facts. In bounds and coverage are div/mod arithmetic on the flat address: a = col + N·row
    with col < N decodes to row a / N, col a % N, and row decodes again to CTA row / BM, thread
    row % BM. Correctness is three sum moves after pinning the thread to (i, j): merge the tile loops
    into one flat K loop, drop the zero-padded tail past K, then the in-bounds masked loads are the
    matrix entries. The guard is what makes the address determine (row, col).
H2. Prove the milestones in order. cdiv: `Nat.div_add_mod`, `Nat.mod_lt`, then `omega` (R1–R4).
    tile_sum: induction with `Finset.sum_range_succ` and `Finset.sum_range_add` (R6–R10).
    pad_sum: `Finset.sum_subset` (R12). masked_dot: `Fin.sum_univ_eq_sum_range` and `dif_pos`.
    store_in_bounds: `(finProdFinEquiv (⟨_, hr⟩, ⟨_, hc⟩)).isLt` (R20).
    stored_once: `Nat.pos_of_lt_mul_left ha`, then
    `refine ⟨((a / N / BM, a % N / BN), (a / N % BM, a % N % BN)), ?_, ?_⟩` and `Nat.div_mod_unique`.
    kernel_eq_mul_entry: `finProdFinEquiv.injective (Fin.ext he)` (R27).
H3. store_in_bounds:
      obtain ⟨-, ⟨hr, hc⟩, he⟩ := h; rw [← he]; exact (finProdFinEquiv (⟨_, hr⟩, ⟨_, hc⟩)).isLt
    kernel_eq_mul_entry:
      obtain ⟨-, ⟨hr, hc⟩, he⟩ := h
      have key : ((⟨_, hr⟩, ⟨_, hc⟩) : Fin M × Fin N) = (i, j) :=
        finProdFinEquiv.injective (Fin.ext he)
      simp only [Prod.mk.injEq, Fin.ext_iff] at key; obtain ⟨hrow, hcol⟩ := key
      rw [kernel, hrow, hcol, tile_sum (fun k => ldA A i k * ldB B k j)]
      rw [pad_sum _ (le_mul_cdiv hBK), masked_dot]
      intro k hk; rw [ldA, dif_neg (by omega), zero_mul]
    stored_once uniqueness:
      rintro ⟨⟨bm, bn⟩, ⟨ti, tj⟩⟩ h; obtain ⟨⟨-, -, hti, htj⟩, ⟨-, hc⟩, he⟩ := h
      obtain ⟨h1, h2⟩ := (Nat.div_mod_unique hN).mpr ⟨he, hc⟩
      obtain ⟨h3, h4⟩ := (Nat.div_mod_unique hBM).mpr ⟨h1.symm, hti⟩   -- likewise h5, h6 for bn, tj
      rw [h3, h4, h5, h6]
    tiledGemm_eq_mul: `ext i j; apply kernel_eq_mul_entry A B hBK i j`, then
    `rw [Stores, Nat.mod_add_div, Nat.mod_add_div]` and the anonymous constructor, as in stored_once.
-/
