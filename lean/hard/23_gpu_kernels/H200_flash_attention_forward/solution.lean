/- H200 | FlashAttention forward pass equals standard attention | 1-1.5 h | FlashAttention-2, online softmax, Triton kernel model, loop invariant over nested lists, List.foldl, induction generalizing, List.flatten_cons, List.smul_sum, List.map_map, smul_smul, Real.exp_add, div_mul_cancel_left₀, grind, mathlib
GOAL
  Over ℝ, one query row: `blocks` splits the KV sequence into lists of pairs `(s, v)` (score q·k, row
  of V); `attn kv` is softmax(s)·V; `kernel m0` folds FlashAttention-2's `blockStep` from (max, sum,
  out) = (m0, 0, 0) and returns out / sum. Prove it equals `attn blocks.flatten`; no exp argument > 0.

GUIDE
  Entries R1–R28: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H200

variable {d : ℕ}

-- BEGIN SPEC
-- The per-row state of `_attn_fwd_inner` (Triton fused attention, one query row, HEAD_DIM = d):
-- `m_i` (running max), `l_i` (running softmax denominator), `acc` (unnormalized output row).
structure FState (d : ℕ) where
  m : ℝ
  l : ℝ
  o : Fin d → ℝ

-- The reference, `torch.softmax(s, dim=-1) @ V` for one row: `kv` lists the pairs (s[j], V[j]).
noncomputable def attn (kv : List (ℝ × (Fin d → ℝ))) : Fin d → ℝ :=
  (1 / (kv.map fun p => Real.exp p.1).sum) • (kv.map fun p => Real.exp p.1 • p.2).sum

-- One iteration of the KV loop over block `blk` (`tl.exp`, base e, not 2; scores already scaled):
-- `m_ij = tl.maximum(m_i, tl.max(qk, 1))`; `p = tl.exp(qk - m_ij[:, None])`;
-- `alpha = tl.exp(m_i - m_ij)`; `l_i = l_i * alpha + tl.sum(p, 1)`;
-- `acc = acc * alpha[:, None] + tl.dot(p, v)`; `m_i = m_ij`.
noncomputable def blockStep (s : FState d) (blk : List (ℝ × (Fin d → ℝ))) : FState d :=
  let m' := (blk.map Prod.fst).foldl max s.m
  ⟨m', s.l * Real.exp (s.m - m') + (blk.map fun p => Real.exp (p.1 - m')).sum,
    Real.exp (s.m - m') • s.o + (blk.map fun p => Real.exp (p.1 - m') • p.2).sum⟩

-- The program instance that owns the row: `m_i = m0; l_i = 0; acc = 0` (any real m0 in place of
-- `-inf`), `for start_n in range(0, N_CTX, BLOCK_N): <blockStep>`, then `acc = acc / l_i[:, None]`.
noncomputable def kernel (m0 : ℝ) (blocks : List (List (ℝ × (Fin d → ℝ)))) : Fin d → ℝ :=
  let s := blocks.foldl blockStep ⟨m0, 0, 0⟩
  (1 / s.l) • s.o
-- END SPEC

/- SKELETON · StateInv   (MILESTONE 1: the loop invariant; milestones 2–4 are about it)
  `StateInv s seen` says that the state `s` has read exactly the pairs `seen`. It is two
  equations, one per accumulator, both relative to the state's OWN running max `s.m`:
    - `s.l` is the sum, over the pairs of `seen`, of exp (score − s.m);
    - `s.o` is the same sum with each term scaling its pair's value vector.
  Write each sum as `List.map` then `.sum`, as `attn` does.
-/
-- MILESTONE (optional: change or delete; block_inv and fold_inv use StateInv)
def StateInv (s : FState d) (seen : List (ℝ × (Fin d → ℝ))) : Prop :=
  s.l = (seen.map fun p => Real.exp (p.1 - s.m)).sum ∧
    s.o = (seen.map fun p => Real.exp (p.1 - s.m) • p.2).sum

/- SKELETON · block_inv   (MILESTONE 2: one block step keeps the invariant; used in milestone 3)
  1. Split `h` into its two equations `hl`, `ho`:                                             R1
  2. Unfold `StateInv` and `blockStep`; `simp only` also inlines the `let m'` and reads the
     fields `.m`, `.l`, `.o` of the new state:                                                R2
  3. Replace `s.l`, `s.o` by their sums, then split the two equations:      rw [hl, ho], constructor
  4. `l` goal. Only the right side maps over `seen ++ blk`, so that is where these land:   R3, R4
     move `exp (s.m - m')` into the `seen` sum (the only `(…).sum * r` in the goal):          R5
     merge the exponentials, cancel `s.m`; `simp only` (the terms mention the bound
     variable) closes the goal:                                                           R6, R7
  5. `o` goal. Split the right side the same way:                                         R3, R4
     push `exp (s.m - m') •` into the `seen` sum (the only `r • (…).sum`), then merge
     the two `map`s:                                                                      R8, R9
     read the composition, merge the two scalings, merge the exponentials, cancel
     `s.m` (now `a - b + (c - a)`); `simp only` closes the goal:                 R10, R11, R6, R12
-/
-- MILESTONE (optional: change or delete)
theorem block_inv (s : FState d) (seen blk : List (ℝ × (Fin d → ℝ))) (h : StateInv s seen) :
    StateInv (blockStep s blk) (seen ++ blk) := by
  obtain ⟨hl, ho⟩ := h
  simp only [StateInv, blockStep]
  rw [hl, ho]
  constructor
  · -- WHY: `←` moves the factor into the sum; only the `seen` sum is multiplied by it.
    rw [List.map_append, List.sum_append, ← List.sum_map_mul_right]
    -- WHY: the exponentials sit under `fun b => …`, where `rw` cannot reach; `simp only` can.
    simp only [← Real.exp_add, sub_add_sub_cancel]
  · -- WHY: no `←` lemma for `•` matches `map (fun p => c • f p)`, so push the scalar in with
    -- `List.smul_sum` and merge the two maps instead.
    rw [List.map_append, List.sum_append, List.smul_sum, List.map_map]
    simp only [Function.comp_def, smul_smul, ← Real.exp_add, sub_add_sub_cancel']

/- SKELETON · fold_inv   (MILESTONE 3: the whole KV loop keeps it; uses milestone 2)
  1. Induct on `blocks`, keeping `s` and `seen` universal: after the first block the
     state is `blockStep s blk` and the seen list `seen ++ blk`:                             R13
  2. `nil`: `simp` reduces the empty fold and `seen ++ []`, and `h` closes it:                 R14
  3. `cons blk rest`: run the first block, split the flatten, regroup the appends
     to `seen ++ blk ++ rest.flatten` (R15 is for reading the goal: `exact` below
     accepts it without R15, but not without R16, R17):                             R15, R16, R17
  4. That is `ih` at the new state `blockStep s blk` and the new seen list `seen ++ blk`;
     milestone 2 proves the invariant `ih` asks for. One `exact` closes the goal.
-/
-- MILESTONE (optional: change or delete)
theorem fold_inv (blocks : List (List (ℝ × (Fin d → ℝ)))) (s : FState d)
    (seen : List (ℝ × (Fin d → ℝ))) (h : StateInv s seen) :
    StateInv (blocks.foldl blockStep s) (seen ++ blocks.flatten) := by
  -- WHY: generalize the state and the seen list; after one block both have changed.
  induction blocks generalizing s seen with
  | nil => simpa using h
  | cons blk rest ih =>
    rw [List.foldl_cons, List.flatten_cons, ← List.append_assoc]
    exact ih _ _ (block_inv s seen blk h)

/- SKELETON · epilogue_eq_attn   (MILESTONE 4: the epilogue; any reference point m gives attn)
  1. The denominator fact, by `have`:
       hS : (kv.map fun p => exp (p.1 - m)).sum = exp (-m) * (kv.map fun p => exp p.1).sum
     move `exp (-m)` into the sum on the right, merge the exponentials, and
     `-m + x` → `x - m`; `simp only` closes it:                                         R18, R6, R19
  2. The output fact, by `have`:
       hT : (kv.map fun p => exp (p.1 - m) • p.2).sum = exp (-m) • (kv.map fun p => exp p.1 • p.2).sum
     push `exp (-m) •` in and merge the maps, then as in milestone 2:    R8, R9, R10, R11, R6, R19
  3. rw [hS, hT]; merge the two scalings on the left, unfold `attn`:          rw [hS, hT], R11, rw [attn]
  4. Cancel `c = exp (-m)`: `1 / (c * S) * c` → `c / (c * S)` → `S⁻¹`; the side
     fact `c ≠ 0` comes from `0 < exp (-m)`:                                         R20, R21, R22
  5. `1 / S` → `S⁻¹` on the right; the rewrite closes the goal:                                R23
-/
-- MILESTONE (optional: change or delete)
theorem epilogue_eq_attn (m : ℝ) (kv : List (ℝ × (Fin d → ℝ))) :
    (1 / (kv.map fun p => Real.exp (p.1 - m)).sum) • (kv.map fun p => Real.exp (p.1 - m) • p.2).sum =
      attn kv := by
  have hS : (kv.map fun p => Real.exp (p.1 - m)).sum =
      Real.exp (-m) * (kv.map fun p => Real.exp p.1).sum := by
    rw [← List.sum_map_mul_left]
    simp only [← Real.exp_add, neg_add_eq_sub]
  have hT : (kv.map fun p => Real.exp (p.1 - m) • p.2).sum =
      Real.exp (-m) • (kv.map fun p => Real.exp p.1 • p.2).sum := by
    rw [List.smul_sum, List.map_map]
    simp only [Function.comp_def, smul_smul, ← Real.exp_add, neg_add_eq_sub]
  -- WHY: `1 / (c * S) * c = S⁻¹` needs `c ≠ 0` but not `S ≠ 0`, so `kv = []` needs no case split.
  rw [hS, hT, smul_smul, attn, one_div_mul_eq_div, div_mul_cancel_left₀ (Real.exp_pos (-m)).ne',
    one_div]

/- SKELETON · kernel_eq_attn
  Prove milestones 1–4 first.
  1. Milestone 3 from the start state `⟨m0, 0, 0⟩` with nothing seen (`seen = []`). The
     invariant it needs at the start is about two empty sums; prove it inline by unfolding
     `StateInv` (R25). Split the result into `hl`, `ho`:                                  R1, R25
  2. `[] ++ blocks.flatten` → `blocks.flatten` in both hypotheses:                            R24
  3. Unfold `kernel` first (`rw [kernel]` inlines its `let s`); only then does the goal show
     the `.l` and `.o` of the final state, which `hl` and `ho` replace. The goal is now
     milestone 4's left side, at m := the final running max.
  4. Rewriting with milestone 4 closes the goal.
-/
-- BEGIN SPEC
-- The forward pass is standard attention over the whole KV sequence, whatever the start max m0.
theorem kernel_eq_attn (m0 : ℝ) (blocks : List (List (ℝ × (Fin d → ℝ)))) :
    kernel m0 blocks = attn blocks.flatten :=
-- END SPEC
  by
    obtain ⟨hl, ho⟩ := fold_inv blocks ⟨m0, 0, 0⟩ [] (by simp [StateInv])
    rw [List.nil_append] at hl ho
    -- WHY: `rw [kernel]` inlines `let s := …`, so `hl` and `ho` find `(List.foldl …).l` and `.o`.
    rw [kernel, hl, ho, epilogue_eq_attn]

/- SKELETON · le_foldl_max   (MILESTONE 5: the running max bounds everything it has read)
  1. Induct on `xs`, keeping `m` universal (after one score the fold starts from `max m y`):  R13
  2. `nil`: `[].foldl max m = m` and nothing is in `[]` (automatic)                          simp
  3. `cons y ys`: `grind` runs the fold one step, splits `x ∈ y :: ys`, uses `ih` at
     `max m y` (it can because `ih` is universal) and the `max` bounds; it closes the goal:  R26
-/
-- MILESTONE (optional: change or delete)
theorem le_foldl_max (xs : List ℝ) (m : ℝ) :
    m ≤ xs.foldl max m ∧ ∀ x ∈ xs, x ≤ xs.foldl max m := by
  -- WHY: the fold over `y :: ys` starts from `max m y`; `grind` needs `ih` for that start.
  induction xs generalizing m with
  | nil => simp
  | cons y ys ih => grind

/- SKELETON · exponents_nonpos
  1. Turn each `a - b ≤ 0` into `a ≤ b`, unfolding `blockStep` on the way so that the
     new state's `.m` shows as the fold (R2 is for reading: `exact` below sees through
     `(blockStep s blk).m` anyway):                                                     R2, R27
  2. Milestone 5 for the block's scores `blk.map Prod.fst`, started at `s.m`; split it
     into `h1`, `h2`:                                                                          R1
  3. `h1` is the first conjunct. For the second, a pair `p` with `hp : p ∈ blk` has its
     score `p.1` in `blk.map Prod.fst` (R28), so `h2` at `p.1` applies. Give both halves
     as one anonymous-constructor term to `exact`:                                           R28
-/
-- BEGIN SPEC
-- `tl.exp` never sees a positive argument: in every block step, `m_i - m_ij` (alpha) and
-- `qk - m_ij` (each entry of p) are ≤ 0, whatever the state.
theorem exponents_nonpos (s : FState d) (blk : List (ℝ × (Fin d → ℝ))) :
    s.m - (blockStep s blk).m ≤ 0 ∧ ∀ p ∈ blk, p.1 - (blockStep s blk).m ≤ 0 :=
-- END SPEC
  by
    simp only [blockStep, sub_nonpos]
    obtain ⟨h1, h2⟩ := le_foldl_max (blk.map Prod.fst) s.m
    exact ⟨h1, fun p hp => h2 p.1 (List.mem_map_of_mem hp)⟩

end H200

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The kernel never knows the true max of what it has read, only its running max `s.m`, and the
    start `m0` is arbitrary. So the invariant must hold relative to `s.m`, whatever value it has
    (as M343's `SRep`). Then: the invariant survives one block (two rescalings in a row, E175), so it
    survives the loop; at the end, a common factor `exp (-m)` cancels between `l` and `o`.
    Part 2 is "the running max is at least everything it has read", by induction on the fold.
H2. `StateInv s seen` is two equations: `s.l` is the sum over `seen` of `exp (score - s.m)`, and
    `s.o` the same sum with each term scaling the pair's value (`map` then `.sum`, as `attn`).
    block_inv: split the sums over `seen ++ blk` (R3, R4), push the rescaling `exp (s.m - m')` into
    the `seen` sums (R5 for `l`; R8, R9 for `o`), merge the exponentials under `fun` (R6, R7 / R12).
    fold_inv and le_foldl_max: induction on the list, generalizing the state (R13).
    epilogue_eq_attn: pull `exp (-m)` out of both sums (`hS`, `hT`), merge with `smul_smul`, cancel
    (R20–R23). exponents_nonpos: milestone 5 on the block's scores, started at `s.m`.
H3. `StateInv s seen := s.l = (seen.map fun p => Real.exp (p.1 - s.m)).sum ∧
      s.o = (seen.map fun p => Real.exp (p.1 - s.m) • p.2).sum`.
    The `o` case of block_inv ends with
    `simp only [Function.comp_def, smul_smul, ← Real.exp_add, sub_add_sub_cancel']`.
    fold_inv: `induction blocks generalizing s seen with`; its `cons` case ends with
    `exact ih _ _ (block_inv s seen blk h)`.
    epilogue_eq_attn's cancellation step: `div_mul_cancel_left₀ (Real.exp_pos (-m)).ne'`.
    kernel_eq_attn starts with `obtain ⟨hl, ho⟩ := fold_inv blocks ⟨m0, 0, 0⟩ [] (by simp [StateInv])`.
    le_foldl_max: `induction xs generalizing m with | nil => simp | cons y ys ih => grind`.
-/
