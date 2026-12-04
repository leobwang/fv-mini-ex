/- E170 | Collectives as functions: all-gather after reduce-scatter is all-reduce | 1-2 min | collectives, all-reduce, reduce-scatter, all-gather, funext, rw, Finset.sum, mathlib
GOAL
  `n` nodes share a vector split into `n` chunks; nodes and chunks are both indexed by
  `Fin n = {0, …, n-1}`. A node state is `x : Fin n → Fin n → ℝ`, where `x i c` is chunk `c` as node
  `i` holds it, and `∑ j, x j c` is the sum of chunk `c` over all nodes `j`. The collectives are
  functions on states: `allReduce` leaves every node every chunk summed, `reduceScatter` leaves node
  `i` only its own chunk `i` summed, and `allGather` copies each owner's chunk to every node.
  Prove `allGather (reduceScatter x) = allReduce x` (NCCL's ring all-reduce is a reduce-scatter then
  an all-gather), and that after an all-reduce any two nodes `i`, `i'` hold the same data.

GUIDE
  Entries R1–R3: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E170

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
-- END SPEC

/- SKELETON · allGather_reduceScatter
  1. Equation of states → node `i`, chunk `c`:                              R1
  2. Unfold the outer collective, then the inner one, then the right side;
     the last rewrite closes the goal:                                      R2, R2, R2
-/
-- BEGIN SPEC
theorem allGather_reduceScatter {n : ℕ} (x : Fin n → Fin n → ℝ) :
    allGather (reduceScatter x) = allReduce x :=
-- END SPEC
  by
    funext i c
    rw [allGather, reduceScatter, allReduce]

/- SKELETON · allReduce_replicated
  1. Equation of two nodes' data → chunk `c`:                               R1
  2. Unfold both sides: one rewrite per node:                               R3
-/
-- BEGIN SPEC
theorem allReduce_replicated {n : ℕ} (x : Fin n → Fin n → ℝ) (i i' : Fin n) :
    allReduce x i = allReduce x i' :=
-- END SPEC
  by
    funext c
    rw [allReduce, allReduce]

end E170

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both sides of each theorem are functions. Two functions are equal when they agree at every
    argument (R1), so fix the node and the chunk and compare one real number.
H2. Then unfold the definitions with `rw [name]` until both sides are the same sum (R2). A name is
    unfolded only once it has all its arguments, so `allGather` goes before `reduceScatter`.
H3. `funext i c; rw [allGather, reduceScatter, allReduce]`, and `funext c; rw [allReduce, allReduce]`.
-/
