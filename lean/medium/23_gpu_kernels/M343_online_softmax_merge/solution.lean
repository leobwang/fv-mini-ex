/- M343 | Merging softmax partial states (warp and CTA tree reductions) | 15-20 min | online softmax, warp shuffle reduction, representation predicate, List.map_append, List.sum_append, List.sum_map_mul_right, Real.exp_add, induction on a tree, List.mem_append, le_max_of_le_left, max_comm, max_assoc, mathlib
GOAL
  A softmax kernel splits a row of scores (reals, never floats) across lanes (the 32 threads of a
  warp) and the warps of a CTA (cooperative thread array, i.e. a thread block). Each part keeps a
  partial state `s = (m, l) : ℝ × ℝ`: `SRep s xs` says `l = ∑ exp (x - m)` over its scores `xs`.
  `comb (m₁, l₁) (m₂, l₂)` merges two states as a shuffle step does: new reference point
  `M = max m₁ m₂`, both sums `l₁`, `l₂` rescaled to `M`. An `RTree` is a reduction tree: a leaf holds
  one score `x` with state `(x, 1)`, a node is one `comb`. Prove: a merged state represents the
  concatenated scores; every tree reduces to a state that represents its leaves and whose `m` is
  ≥ each leaf (so every exponent `x - m` is ≤ 0); `comb` is commutative and associative, so lane
  pairing and tree shape cannot change the result.

GUIDE
  Entries R1–R18: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M343

-- BEGIN SPEC
-- Kernel modeled: the warp-shuffle softmax reduction (online normalizer, Milakov-Gimelshein 2018,
-- as in FlashAttention's row max/sum step). Per lane, after loading its score x:
-- `m_o = __shfl_xor_sync(FULL, m, off); l_o = __shfl_xor_sync(FULL, l, off);`
-- `m_new = fmaxf(m, m_o); l = l * __expf(m - m_new) + l_o * __expf(m_o - m_new); m = m_new;`
-- Merge two partial states (m, l): in a warp after the shuffle, or across warps via shared memory.
noncomputable def comb (a b : ℝ × ℝ) : ℝ × ℝ :=
  (max a.1 b.1, a.2 * Real.exp (a.1 - max a.1 b.1) + b.2 * Real.exp (b.1 - max a.1 b.1))

-- Triton fused-attention tutorial (`_attn_fwd_inner`): `qk = qk - m_ij[:, None]; p = tl.math.exp2(qk);
-- l_ij = tl.sum(p, 1)` (base e here, not 2): the state (m, l) represents the scores xs when l is the
-- sum of exp (x - m) over xs (m is the running max in the kernel; any m is allowed here).
def SRep (s : ℝ × ℝ) (xs : List ℝ) : Prop :=
  s.2 = (xs.map fun x => Real.exp (x - s.1)).sum

-- The shape of a reduction: `for (off = 16; off > 0; off /= 2)` pairs lanes in a warp, then the
-- warps' states are merged through shared memory. Thread/phase model: a leaf is one thread's score;
-- a node is one merge, either one shuffle round or one barrier phase that reads two finished states
-- from shared memory and writes one. No two merges write the same state, so there is no race to
-- model; the order of merges is the tree shape, which Part 3 shows does not matter.
inductive RTree where
  | leaf (x : ℝ)
  | node (l r : RTree)

-- The scores under a subtree, left to right.
def RTree.leaves : RTree → List ℝ
  | .leaf x => [x]
  | .node l r => l.leaves ++ r.leaves

-- `m = x; l = 1.0f;` (l = exp (x - x)) at a leaf; `comb` at every node.
noncomputable def RTree.reduce : RTree → ℝ × ℝ
  | .leaf x => (x, 1)
  | .node l r => comb l.reduce r.reduce
-- END SPEC

/- SKELETON · srep_comb
  1. Unfold `SRep` and `comb` in the goal (and in `ha`, `hb`, to read them):                   R1
  2. Replace `a.2` and `b.2` by the sums `ha`, `hb` give:                                rw [ha, hb]
  3. Split the map and the sum over `xs ++ ys`:                                             R2, R3
  4. Move each rescaling factor `exp (… - max a.1 b.1)` into its sum. The first
     `rw` hits the `xs` product (the left one), the second the `ys` product:                R4, R4
  5. Merge the two exponentials under each `map` and cancel the old max; `simp only`
     (not `rw`: the terms mention the bound variable) closes the goal:                      R5, R6
-/
-- BEGIN SPEC
-- The merge line: if (m₁, l₁) represents xs and (m₂, l₂) represents ys, the merged state
-- represents xs ++ ys.
theorem srep_comb {a b : ℝ × ℝ} {xs ys : List ℝ} (ha : SRep a xs) (hb : SRep b ys) :
    SRep (comb a b) (xs ++ ys) :=
-- END SPEC
  by
    simp only [SRep, comb] at ha hb ⊢
    rw [ha, hb, List.map_append, List.sum_append]
    -- WHY: `←` moves the factor into the sum; the first `rw` hits the `xs` product, the second the `ys` one.
    rw [← List.sum_map_mul_right, ← List.sum_map_mul_right]
    -- WHY: the exponentials sit under `fun b => …`, where `rw` cannot reach; `simp only` can.
    simp only [← Real.exp_add, sub_add_sub_cancel]

/- SKELETON · reduce_srep
  1. Induction on the tree, naming the subtrees and their hypotheses. Each hypothesis is
     a conjunction: `ihl.1` is the `SRep` half, `ihl.2` the bound half:                    R7
  2. Leaf: unfold `SRep`, `RTree.reduce`, `RTree.leaves`; `simp` evaluates the one-score
     sum `exp (x - x) = 1` and the bound `x ≤ x` (automatic):                               R1, R8
  3. Node: split the conjunction. The `SRep` half is Part 1's conclusion for the two
     subtrees by definition, so it is `srep_comb ihl.1 ihr.1`; introduce `x hx` for the
     bound:                                          refine ⟨srep_comb ihl.1 ihr.1, fun x hx => ?_⟩
  4. Unfold `RTree.leaves` in `hx` and split membership in `l.leaves ++ r.leaves`:           R1, R9
  5. Case on which subtree holds `x`:                                                        R10
  6. Each case: the goal is `x ≤ max l.reduce.1 r.reduce.1` by definition, and the
     subtree's bound `ihl.2 x hx` (or `ihr.2 x hx`) sits under the left (right) argument:   R11
-/
-- BEGIN SPEC
-- Any warp/CTA reduction tree ends in a state that represents all of its scores, and its reference
-- point is at least every score, so each `__expf(x - m)` has exponent ≤ 0 and cannot overflow.
theorem reduce_srep (t : RTree) : SRep t.reduce t.leaves ∧ ∀ x ∈ t.leaves, x ≤ t.reduce.1 :=
-- END SPEC
  by
    induction t with
    | leaf x => simp [SRep, RTree.reduce, RTree.leaves]
    | node l r ihl ihr =>
      -- WHY: `(l.node r).reduce` is `comb l.reduce r.reduce` by definition, so Part 1 fits as is.
      refine ⟨srep_comb ihl.1 ihr.1, fun x hx => ?_⟩
      simp only [RTree.leaves, List.mem_append] at hx
      rcases hx with hx | hx
      -- WHY: the goal `x ≤ (l.node r).reduce.1` is `x ≤ max l.reduce.1 r.reduce.1` by definition.
      · exact le_max_of_le_left (ihl.2 x hx)
      · exact le_max_of_le_right (ihr.2 x hx)

/- SKELETON · comb_comm_assoc
  1. Split the two laws, introducing `a b` (and `c`):                                       R12
  2. Commutativity: unfold `comb`. `rw [max_comm]` rewrites the first `max` it finds,
     `max a.1 b.1` (left side), at every copy; then `rw [add_comm]` swaps the left
     sum and the rewrite closes the goal:                                         R1, R13, R14
  3. Associativity: unfold `comb`. `rw [max_assoc]` rewrites `max (max a.1 b.1) c.1`
     (only the left side has that shape) at every copy, so both sides use one max:         R1, R15
  4. Distribute the outer factors and regroup so the exponentials sit side by side
     (`simp only` works inside the pair; the first components already agree):           R16, R17
  5. Merge each pair of exponentials, cancelling the inner max (W1):                     R5, R6
  6. Regroup the left three-term sum; the two pairs are then equal and the rewrite
     closes the goal:                                                                       R18
-/
-- BEGIN SPEC
-- The order in which `__shfl_xor_sync` pairs lanes, and the tree shape, cannot change the result.
theorem comb_comm_assoc : (∀ a b : ℝ × ℝ, comb a b = comb b a) ∧
    ∀ a b c : ℝ × ℝ, comb (comb a b) c = comb a (comb b c) :=
-- END SPEC
  by
    refine ⟨fun a b => ?_, fun a b c => ?_⟩
    · simp only [comb]
      rw [max_comm, add_comm]
    · simp only [comb]
      -- WHY: with one max on both sides, every rescaling below targets the same reference point.
      rw [max_assoc]
      -- WHY: `ring` cannot merge `exp u * exp v`; put the exponentials side by side and merge them.
      simp only [add_mul, mul_assoc, ← Real.exp_add, sub_add_sub_cancel]
      rw [add_assoc]

end M343

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1: once `SRep` is unfolded, `ha` and `hb` say what `a.2` and `b.2` are. The sum over `xs ++ ys`
    splits into an `xs` part and a `ys` part, each a rescaled copy of `a.2` or `b.2`. Part 2 is an
    induction whose node case is Part 1 plus a bound: a score of the left subtree is ≤ the left
    max, hence ≤ the merged max. Part 3: the max components agree by `max_comm` / `max_assoc`;
    the sums need `exp (u - v) * exp (v - w) = exp (u - w)` (E175).
H2. Part 1: R1, `rw [ha, hb]`, R2, R3, R4 twice, then R5 with R6 in one `simp only` (it works under the
    `map`). Part 2: `induction t with | leaf x => … | node l r ihl ihr => …`; node: split, then R1 + R9
    on `hx`, R10, R11. Part 3: R12; commutativity
    R1, R13, R14; associativity R1, R15, then R16 + R17, R5 + R6, R18 (W1 is the core move).
H3. Part 1: `simp only [SRep, comb] at ha hb ⊢`, then `rw [ha, hb, List.map_append, List.sum_append,
    ← List.sum_map_mul_right, ← List.sum_map_mul_right]`, then `simp only [← Real.exp_add, sub_add_sub_cancel]`.
    Part 2: leaf `simp [SRep, RTree.reduce, RTree.leaves]`; node
    `refine ⟨srep_comb ihl.1 ihr.1, fun x hx => ?_⟩`, `simp only [RTree.leaves, List.mem_append] at hx`,
    `rcases hx with hx | hx`, then `exact le_max_of_le_left (ihl.2 x hx)` / `le_max_of_le_right (ihr.2 x hx)`.
    Part 3: commutativity `simp only [comb]; rw [max_comm, add_comm]`; associativity
    `simp only [comb]; rw [max_assoc]`, then
    `simp only [add_mul, mul_assoc, ← Real.exp_add, sub_add_sub_cancel]; rw [add_assoc]`.
-/
