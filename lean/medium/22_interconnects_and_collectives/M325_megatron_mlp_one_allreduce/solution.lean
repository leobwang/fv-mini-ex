/- M325 | Megatron MLP: column-then-row split needs one all-reduce, and the other split is wrong | 10-15 min | Megatron-LM, tensor parallelism, MLP, Matrix.map, Fin k × Fin m, counterexample, congrFun, simp at, Fin.sum_univ_two, by_contra, push Not, max, mathlib
GOAL
  Megatron's MLP `σ(X·A)·B` over ℝ on k ranks. `X` is b × d (b rows = batch × tokens, d features),
  `A` is d × k·m, `B` is k·m × e (e output features); σ acts on every entry (`M.map σ`). The hidden
  dimension k·m is E172's pair index `Fin k × Fin m`, with E172's shards.
  (a) `megatron_mlp`: A split by columns and B by rows; one all-reduce `∑ s` of the ranks' outputs
      is the output, for every σ.
  (b) `row_split_forces_additive`: X split by columns and A by rows, σ applied per rank before `∑ s`:
      if that is right for all X and A, then σ is additive.
  (c) `row_split_first_layer_wrong`: so with relu (`max x 0`) that split is wrong for some X and A.

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace M325

/- MODEL: Megatron-LM's tensor-parallel MLP block, reduced to this subset.
  · Ranks (GPUs) are `Fin k`. The input `X` (b × d) is on every rank. The hidden dimension, of size
    k·m, is the pair index `Fin k × Fin m`: rank `s` holds the hidden units `(s, 0), …, (s, m − 1)`,
    that is column shard `s` of the first weight `A` (d × k·m) and row shard `s` of the second
    weight `B` (k·m × e).
  · Links: the all-reduce of E170, fault-free, synchronous and stated by its result only (no
    schedule): the sum `∑ s` of the ranks' matrices. No crashes, no losses.
  · Rank `s` computes `X * colShard A s`, applies `σ` to every entry and multiplies by
    `rowShard B s`, with no communication. The all-reduce ADDS the k partial outputs.
  · One all-reduce per MLP block, after the second layer, and none between the two layers.
  · The only freedom is which dimension each weight is split along: (a) is Megatron's choice; (b)
    and (c) split the first layer along its contraction dimension d instead (k = 2, m = 1, b = 1).
-/

-- BEGIN SPEC
-- Column shard s of A: the m columns (s, 0), …, (s, m - 1), the ones rank s holds.
def colShard {d k m : ℕ} (A : Matrix (Fin d) (Fin k × Fin m) ℝ) (s : Fin k) :
    Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun i j => A i (s, j)

-- Row shard s of B: the m rows (s, 0), …, (s, m - 1), the ones rank s holds.
def rowShard {k m e : ℕ} (B : Matrix (Fin k × Fin m) (Fin e) ℝ) (s : Fin k) :
    Matrix (Fin m) (Fin e) ℝ :=
  Matrix.of fun i j => B (s, i) j

-- The activation of part (c).
def relu (x : ℝ) : ℝ := max x 0
-- END SPEC

/- SKELETON · megatron_mlp
  In this theorem and the two below, `:=` ends the spec and the hole is the `sorry` on the line
  after `-- END SPEC`: replace it with `by` and indented tactics. Without `by`, Lean reads the first
  tactic as a term: `ext i j` gives "Unknown identifier `i`", `intro x y` "Unknown identifier
  `intro`".
  This is E172's row split, with the full activation `(X * A).map σ` in place of E172's `X`, and
  E172's proof goes through. σ is no obstacle: it acts entry by entry and a column shard only picks
  entries, so rank s's activation `(X * colShard A s).map σ` is column shard s of `(X * A).map σ`
  by definition. You never state that; step 2 shows it.
  1. One entry (TACTIC_STATES `ext i j`), then the left side's product, the right side's sum of
     matrices, the left side's sum over pairs:                              R1, R2, R3
  2. Under `∑`, the products' entries and the activations' entries:          R4
       checkpoint   ⊢ ∑ x, ∑ x_1, σ (∑ j, X i j * A j (x, x_1)) * B (x, x_1) j =
                        ∑ x, ∑ x_1, σ (∑ j, X i j * colShard A x j x_1) * rowShard B x x_1 j
     σ is applied to the same pre-activation on both sides, once the shards are read.
  3. Read the two shards' entries; both sides are then the same:             R5
     (`rfl` also closes the goal of step 2, or of step 1, R6: what is left is unfolding.)
-/
-- BEGIN SPEC
theorem megatron_mlp {b d k m e : ℕ} (σ : ℝ → ℝ) (X : Matrix (Fin b) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin k × Fin m) ℝ) (B : Matrix (Fin k × Fin m) (Fin e) ℝ) :
    (X * A).map σ * B = ∑ s, (X * colShard A s).map σ * rowShard B s :=
-- END SPEC
  by
    ext i j
    rw [Matrix.mul_apply]
    rw [Matrix.sum_apply]
    rw [Fintype.sum_prod_type]
    -- WHY: `rw` cannot reach under `∑ x`; `simp only` can. `Matrix.map_apply` exposes σ.
    simp only [Matrix.mul_apply, Matrix.map_apply]
    simp only [colShard, rowShard, Matrix.of_apply]

/- SKELETON · row_split_forces_additive
  Split by rows, rank s holds only a part of each pre-activation, and σ is applied to the parts.
  Choose X and A so that the one pre-activation is x + y, with part x on rank 0 and y on rank 1:
  entry (0, 0) of `h` at those matrices is then the additivity you want.
  1. Introduce x and y (`intro x y`).
  2. Apply `h` to your two matrices. The column index of X is a pair, so `!![…]` does not fit: R7
  3. The equation of entry (0, 0):                                           R8
  4. Evaluate that entry: one `simp … at` with the product and sum lemmas,
     the two shards, the pair sum and the `Fin 2` sum:                       R9 with R1, R2, R3, R5, R10
       checkpoint   h00 : σ (x + y) = σ x + σ y
  5. That is the goal (`exact`).
-/
-- BEGIN SPEC
theorem row_split_forces_additive (σ : ℝ → ℝ)
    (h : ∀ (X : Matrix (Fin 1) (Fin 2 × Fin 1) ℝ) (A : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ),
      (X * A).map σ = ∑ s, (colShard X s * rowShard A s).map σ) :
    ∀ x y, σ (x + y) = σ x + σ y :=
-- END SPEC
  by
    intro x y
    -- WHY: X = all ones and A = (x on rank 0, y on rank 1): the one pre-activation is x + y, and
    -- each rank's part is x or y. `!![…]` cannot build a matrix with the pair index `Fin 2 × Fin 1`.
    have hxy := h (Matrix.of fun _ _ => 1) (Matrix.of fun p _ => if p.1 = 0 then x else y)
    have h00 := congrFun (congrFun hxy 0) 0
    simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two, colShard,
      rowShard] at h00
    exact h00

/- SKELETON · row_split_first_layer_wrong
  relu (a + b) = relu a + relu b holds when a and b have the same sign, so relu is not additive:
  take two numbers of opposite signs. Use `row_split_forces_additive`.
  1. Suppose the split were right for all X and A:                           R11
  2. Push the negation inside, `¬∃ … ≠ …` → `∀ … = …`:                       R12
       checkpoint   hne : ∀ (X : Matrix (Fin 1) (Fin 2 × Fin 1) ℝ) (A : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ),
                          (X * A).map relu = ∑ s, (colShard X s * rowShard A s).map relu   ⊢ False
     That is the hypothesis of `row_split_forces_additive` for σ = relu.
  3. Apply that theorem to relu, hne and two numbers of opposite signs:      R7
  4. Unfold relu and evaluate the `max`es; the hypothesis becomes `False`:   R13
-/
-- BEGIN SPEC
theorem row_split_first_layer_wrong :
    ∃ (X : Matrix (Fin 1) (Fin 2 × Fin 1) ℝ) (A : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ),
      (X * A).map relu ≠ ∑ s, (colShard X s * rowShard A s).map relu :=
-- END SPEC
  by
    by_contra hne
    push Not at hne
    -- WHY: 1 and -1 have opposite signs. With numbers of the same sign (1 and 1), the hypothesis
    -- `relu (1 + 1) = relu 1 + relu 1` is true and `norm_num [relu]` cannot reach `False`.
    have h := row_split_forces_additive relu hne 1 (-1)
    norm_num [relu] at h

end M325

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (a): it is E172's row split for the matrix `(X * A).map σ`; σ commutes with a column shard
    because both act entry by entry (R6). (b): pick X and A so that the single pre-activation is
    `x + y`, split as x on rank 0 and y on rank 1, and read entry (0, 0) of `h` there. (c): relu
    adds up correctly over numbers of the same sign, so use (b) on two of opposite signs.
H2. (a): `ext i j`, `rw` with R1, R2, R3, then `simp only` with R4 and with R5. (b): `intro x y`,
    `have hxy := h (Matrix.of …) (Matrix.of …)` (R7), entry (0, 0) by `congrFun` (R8), then one
    `simp … at` (R9). (c): `by_contra hne`, `push Not at hne` (R11, R12), then
    `row_split_forces_additive relu hne a b` (R7) and `norm_num [relu] at` it (R13).
H3. (a): `ext i j; rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]`, then
    `simp only [Matrix.mul_apply, Matrix.map_apply]` and `simp only [colShard, rowShard,
    Matrix.of_apply]`. (b): `X = Matrix.of fun _ _ => 1` and
    `A = Matrix.of fun p _ => if p.1 = 0 then x else y`; `simp [Matrix.mul_apply, Matrix.sum_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, colShard, rowShard] at h00` leaves the goal. (c): with
    `a = 1`, `b = -1` the hypothesis is `relu (1 + -1) = relu 1 + relu (-1)`, and `norm_num [relu]`
    at it ends the proof.
-/
