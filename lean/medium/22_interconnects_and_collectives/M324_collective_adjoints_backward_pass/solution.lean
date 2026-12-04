/- M324 | Backward pass of collectives: reduce-scatter is the adjoint of all-gather | 10-15 min | collectives, adjoint, backward pass, Finset.sum_mul, Finset.mul_sum, Finset.sum_comm, conv_rhs, dotProduct, mathlib
GOAL
  The collectives of E170 on states `x : Fin n → Fin n → ℝ` (node, chunk), with the pairing
  `inner2 x z = ∑ i, ∑ c, x i c * z i c` (entrywise products summed over every node `i` and chunk
  `c`). A map `G` is the adjoint of a map `F` when pairing `G g` with `s` equals pairing `g` with
  `F s`; the backward pass of `F` then sends the gradient `g` to `G g`. Prove:
  (a) `∑ i, reduceScatter x i * y i = inner2 x (allGather y)`: reduce-scatter is the adjoint of
      all-gather (ZeRO/FSDP: the backward of an all-gather of shards is a reduce-scatter);
  (b) `inner2 (allReduce x) z = inner2 x (allReduce z)`: all-reduce is its own adjoint;
  (c) for `v : Fin m → ℝ`, `w : Fin n → Fin m → ℝ`, with `bcast v` (every node gets `v`),
      `reduceSum w` (the nodes' vectors summed) and the dot product `⬝ᵥ`:
      `∑ i, bcast v i ⬝ᵥ w i = v ⬝ᵥ reduceSum w`: the adjoint of broadcast is a reduce (a sum over
      the nodes). Megatron's copy operator `f` is such a broadcast, and its input is held by every
      rank, so every rank needs that sum: the backward of `f` is an all-reduce.

GUIDE
  Entries R1–R7: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M324

/- MODEL: the backward pass of ZeRO/FSDP sharding and of Megatron-LM's tensor-parallel copy
  operator, reduced to this subset.
  · Nodes and chunks are both `Fin n`. A state is `x : Fin n → Fin n → ℝ`, read (node, chunk). A full
    (unchunked) vector is `v : Fin m → ℝ`, and one vector per node is `w : Fin n → Fin m → ℝ`.
  · No links are modelled. The collectives are fault-free, synchronous, stated by their result only
    (no schedule). No crashes, no losses.
  · `reduceScatter` and `allReduce` ADD over all nodes. `allGather` OVERWRITES every node's chunk
    `c` with the value `y c` of its owner, node `c`; `bcast` OVERWRITES every node's copy with the
    one vector `v`. `reduceSum` ADDS the nodes' vectors into one vector.
  · There are no steps: each collective is one function, and gradients are paired with `inner2`,
    with `∑ i, a i * b i` on per-node values, and with `⬝ᵥ` on vectors.
  · The statements are fixed; the only freedom is how you rearrange the sums.
-/

-- BEGIN SPEC
-- Fault-free, synchronous collectives over ℝ, stated by their result only (no schedule).
-- All-reduce: node `_i` ends with every chunk `c` summed over all nodes.
def allReduce {n : ℕ} (x : Fin n → Fin n → ℝ) (_i c : Fin n) : ℝ :=
  ∑ j, x j c

-- Reduce-scatter: node `i` ends with one value, its own chunk `i` summed over all nodes.
def reduceScatter {n : ℕ} (x : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, x j i

-- All-gather: node `c` owns the value `y c`; every node `_i` ends with `y c` as its chunk `c`.
def allGather {n : ℕ} (y : Fin n → ℝ) (_i c : Fin n) : ℝ :=
  y c

-- The pairing of two states: entrywise products summed over every node and chunk.
def inner2 {n : ℕ} (x z : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ c, x i c * z i c

-- Broadcast of a full vector: every node `_i` ends with `v`.
def bcast {n m : ℕ} (v : Fin m → ℝ) (_i : Fin n) (c : Fin m) : ℝ :=
  v c

-- Reduce of one full vector per node: entry `c` summed over all nodes.
def reduceSum {n m : ℕ} (w : Fin n → Fin m → ℝ) (c : Fin m) : ℝ :=
  ∑ j, w j c
-- END SPEC

/- SKELETON · reduceScatter_adjoint
  In this theorem and the two below, `:=` ends the spec and the hole is the `sorry` on the line
  after `-- END SPEC`: replace it with `by` and indented tactics. Without `by`, Lean reads the
  first tactic as a term: `simp only [inner2]` gives "Unknown identifier `simp`".
  1. Unfold `inner2`, `reduceScatter`, `allGather`. Two of them sit under `∑`,
     where `rw` cannot reach:                                                         R1
     checkpoint   ⊢ ∑ x_1, (∑ j, x j x_1) * y x_1 = ∑ x_1, ∑ x_2, x x_1 x_2 * y x_2
  2. Move the factor `y _` into the inner sum on the left:                            R2
     checkpoint   ⊢ ∑ x_1, ∑ i, x i x_1 * y x_1 = ∑ x_1, ∑ x_2, x x_1 x_2 * y x_2
  3. Swap the two sums on the left. The sides then agree up to the names of the
     bound variables, and the rewrite closes the goal:                                R4
-/
-- BEGIN SPEC
theorem reduceScatter_adjoint {n : ℕ} (x : Fin n → Fin n → ℝ) (y : Fin n → ℝ) :
    ∑ i, reduceScatter x i * y i = inner2 x (allGather y) :=
-- END SPEC
  by
  simp only [inner2, reduceScatter, allGather]
  simp only [Finset.sum_mul]
  -- WHY: `rw [Finset.sum_comm]` swaps the first double sum it finds, the left side's; then
  -- both sides are the same sum up to bound-variable names, and `rw` closes it with `rfl`.
  rw [Finset.sum_comm]

/- SKELETON · allReduce_selfAdjoint
  1. Unfold `inner2` and `allReduce`:                                                 R1
     checkpoint   ⊢ ∑ x_1, ∑ x_2, (∑ j, x j x_2) * z x_1 x_2 = ∑ x_1, ∑ x_2, x x_1 x_2 * ∑ j, z j x_2
  2. Nothing can be factored yet: every term depends on both the node and the chunk.
     Make the chunk the outer sum, first on the left:                                 R4
  3. then on the right (a second plain rewrite would swap the left back):             R5 with R4
     checkpoint   ⊢ ∑ y, ∑ x_1, (∑ j, x j y) * z x_1 y = ∑ y, ∑ x_1, x x_1 y * ∑ j, z j y
  4. In each chunk term, factor the total that does not depend on the node out of
     the node sum. Both sides become ∑ over chunks of (total of x) * (total of z):    R6
-/
-- BEGIN SPEC
theorem allReduce_selfAdjoint {n : ℕ} (x z : Fin n → Fin n → ℝ) :
    inner2 (allReduce x) z = inner2 x (allReduce z) :=
-- END SPEC
  by
  simp only [inner2, allReduce]
  rw [Finset.sum_comm]
  -- WHY: a second plain `rw [Finset.sum_comm]` would find the left side again and swap it back.
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/- SKELETON · bcast_adjoint_reduceSum
  1. Unfold `⬝ᵥ`, `bcast` and `reduceSum`:                                            R7, R1
     checkpoint   ⊢ ∑ x, ∑ x_1, v x_1 * w x x_1 = ∑ x, v x * ∑ j, w j x
  2. Move the factor `v _` into the sum on the right:                                 R3
  3. Swap the two sums on the left; the rewrite closes the goal:                      R4
-/
-- BEGIN SPEC
theorem bcast_adjoint_reduceSum {n m : ℕ} (v : Fin m → ℝ) (w : Fin n → Fin m → ℝ) :
    ∑ i, bcast v i ⬝ᵥ w i = v ⬝ᵥ reduceSum w :=
-- END SPEC
  by
  simp only [dotProduct, bcast, reduceSum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

end M324

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Unfold everything (R1, R7) until both sides are nested sums of products of entries. What is left
    is bookkeeping: move a factor into or out of a sum (R2, R3, R6) and swap two sums (R4). Do not
    hand `Finset.sum_comm` to `simp`: it swaps back and forth until the recursion limit.
H2. (a) and (c) need one distribution step and then one swap on the left. In (b) both sides must
    become sums over the chunk first: swap the left with `rw`, the right with `conv_rhs` (R5). Each
    chunk term is then (total of `x` at that chunk) * (total of `z` at that chunk), on both sides.
H3. (a) and (c): after the distribution step (R2, in (c) R3) the closing line is
    `rw [Finset.sum_comm]`. (b): the key line is `conv_rhs => rw [Finset.sum_comm]`, right after the
    swap of the left side; then pull the chunk totals out of the node sums (R6, both lemmas).
-/
