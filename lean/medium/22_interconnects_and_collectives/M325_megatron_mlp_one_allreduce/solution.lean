/- M325 | Megatron MLP: one all-reduce suffices for the column-then-row split; a row-split first layer must reduce before σ | 10-15 min | Megatron-LM, tensor parallelism, MLP, Matrix.map, Fin k × Fin m, generalize, counterexample, congrFun, simp at, Fin.sum_univ_two, max, mathlib
GOAL
  Megatron's MLP `σ(X·A)·B` on k ranks, σ on every entry (`M.map σ`), E172's shards on `Fin k × Fin m`.
  (a) `megatron_mlp`: A split by columns, B by rows; one all-reduce `∑ s` of the ranks' outputs suffices.
  (b) `row_split_first_layer_wrong`: X by columns, A by rows; relu (`max x 0`) per rank before `∑ s` can be wrong.

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace M325

/- MODEL: Megatron-LM's tensor-parallel MLP block, reduced to this subset.
  · Ranks (GPUs) are `Fin k`. The hidden dimension, of size k·m, is the pair index `Fin k × Fin m`:
    rank `s` holds the hidden units `(s, 0), …, (s, m − 1)`, that is column shard `s` of the first
    weight `A` and row shard `s` of the second weight `B`. The input `X` is on every rank.
  · Links: the all-reduce of E170, fault-free, synchronous and stated by its result only (no
    schedule): the sum `∑ s` of the ranks' matrices. No crashes, no losses.
  · Rank `s` computes `X * colShard A s`, applies `σ` to every entry and multiplies by
    `rowShard B s`, with no communication. The all-reduce ADDS the k partial outputs.
  · One all-reduce per MLP block, after the second layer, and none between the two layers.
  · The only freedom is which dimension each weight is split along: (a) is Megatron's choice, (b)
    splits the first layer along its contraction dimension instead.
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

-- The activation of part (b).
def relu (x : ℝ) : ℝ := max x 0
-- END SPEC

/- SKELETON · megatron_mlp
  `:=` ends the spec and the hole is the `sorry` on the line after `-- END SPEC`: replace it with
  `by` and indented tactics. Without `by`, Lean reads the first tactic as a term: after
  `have h : … := fun s => rfl`, the next tactic gives "Unknown identifier `simp`".
  The first layer needs no communication: rank s's activation is column shard s of the full
  activation, because σ acts entry by entry and a shard only picks entries.
  1. State that for every s: h : ∀ s, (X * colShard A s).map σ = colShard ((X * A).map σ) s.
     Both sides unfold to the same entries:                                  R2, R1
  2. Rewrite the right side with h, under `∑ s`:                             R3
  3. Name the full activation (X * A).map σ:                                 R4
       checkpoint   ⊢ Y * B = ∑ x, colShard Y x * rowShard B x
     This is E172's row split for Y: the one all-reduce, after the second layer, computes it.
  4. Prove it as in E172. One entry (TACTIC_STATES `ext i j`), then the left side's
     product, the right side's sum of matrices, the left side's sum over pairs:  R5, R6, R7
  5. Under `∑`, the ranks' product entries, then the two shards' entries:    R8, R9
-/
-- BEGIN SPEC
theorem megatron_mlp {b d k m e : ℕ} (σ : ℝ → ℝ) (X : Matrix (Fin b) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin k × Fin m) ℝ) (B : Matrix (Fin k × Fin m) (Fin e) ℝ) :
    (X * A).map σ * B = ∑ s, (X * colShard A s).map σ * rowShard B s :=
-- END SPEC
  by
    have h : ∀ s, (X * colShard A s).map σ = colShard ((X * A).map σ) s := fun s => rfl
    -- WHY: `s` is bound by `∑ s`, so `rw [h]` finds no occurrence; `simp only` rewrites under it.
    simp only [h]
    generalize (X * A).map σ = Y
    ext i j
    rw [Matrix.mul_apply]
    rw [Matrix.sum_apply]
    rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply]
    simp only [colShard, rowShard, Matrix.of_apply]

/- SKELETON · row_split_first_layer_wrong
  Start the proof with `by` after `-- END SPEC`, as above.
  Split by rows, rank s holds only a part of each pre-activation, and relu is applied to the
  parts. relu (a + b) = relu a + relu b holds when a and b have the same sign, so pick two ranks
  whose parts have opposite signs.
  1. The witnesses X and A. The column index of X is a pair, so `!![…]` does not fit:  R10
  2. `≠` → `False`, with the equation as a hypothesis:                       R11
  3. The equation of entry (0, 0):                                           R12
  4. Evaluate that entry: one `simp … at` with the product and sum lemmas,
     the two shards, the pair sum and the `Fin 2` sum. It applies R15 itself:   R13 with R5, R6, R7, R9, R14
       checkpoint   h00 : relu 0 = relu 1 + relu (-1) ⊢ False
  5. Unfold relu and evaluate the `max`es; the hypothesis becomes `False`:   R13 with R16
-/
-- BEGIN SPEC
theorem row_split_first_layer_wrong :
    ∃ (X : Matrix (Fin 1) (Fin 2 × Fin 1) ℝ) (A : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ),
      (X * A).map relu ≠ ∑ s, (colShard X s * rowShard A s).map relu :=
-- END SPEC
  by
    -- WHY: the parts 1 and -1 have opposite signs. With parts of the same sign (all entries 1),
    -- relu adds up correctly: the first `simp` leaves `h00 : relu 2 = 2 * relu 1`, and the second
    -- (`simp [relu]`) turns it into `h00 : True`, so `False` stays open.
    refine ⟨Matrix.of fun _ _ => 1, Matrix.of fun p _ => if p.1 = 0 then 1 else -1, ?_⟩
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two, colShard,
      rowShard] at h00
    simp [relu] at h00

end M325

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (a): σ acts entry by entry and a column shard only picks entries, so the first layer runs
    locally (R1), and what is left is the second layer's row split, E172's identity. (b): relu adds
    up correctly over parts of the same sign. Make the two ranks' parts of one pre-activation
    opposite: their relus no longer sum to the relu of the total.
H2. (a): `have h : ∀ s, … := fun s => rfl`, `simp only [h]`, `generalize (X * A).map σ = Y`
    (R2, R3, R4), then E172's proof. (b): two `Matrix.of` witnesses (R10), `intro h` (R11), entry
    (0, 0) by `congrFun (congrFun h 0) 0` (R12), then `simp … at` that entry twice (R13).
H3. (a) after the `generalize`: `ext i j; rw [Matrix.mul_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]`, then `simp only [Matrix.mul_apply]` and
    `simp only [colShard, rowShard, Matrix.of_apply]`. (b): `X = Matrix.of fun _ _ => 1` and
    `A = Matrix.of fun p _ => if p.1 = 0 then 1 else -1`; `simp [Matrix.mul_apply, Matrix.sum_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, colShard, rowShard] at h00` leaves
    `relu 0 = relu 1 + relu (-1)`, and `simp [relu] at h00` ends it.
-/
