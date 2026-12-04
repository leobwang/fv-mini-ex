/- M344 | Row softmax on a 32-lane warp with −∞ padding | 20 min | Triton softmax model, masked load, WithBot, Finset.sup, Finset.sup', Finset.coe_sup', le_antisymm, split, Fin.sum_congr', Fin.sum_univ_add, mathlib
GOAL
  Triton's row softmax loads a row `x : Fin N → ℝ` (N ≤ 32 reals) into one 32-lane warp. Lane l < N
  holds x[l]; the lanes past N are padded with `other = -inf`, modelled as `⊥ : WithBot ℝ` (ℝ with a
  new least element ⊥; `↑a` is the real `a` inside it). `expm v m` is the masked `tl.exp(v - m)`:
  `expm ⊥ m = 0`, `expm ↑a m = exp (a - m)`. `s.sup f` is the max of `f` over `s` (⊥ when `s` is
  empty); `s.sup' H f` is the max in ℝ, which needs `H : s.Nonempty` (here from 0 < N). Prove:
  (1) the warp max over the 32 lanes is the row max; (2) for every m, the warp sum of `expm` is the
  row sum `∑ i, exp (x i - m)`; (3) padding with `other = 0` breaks the max: for N = 1 and x = ![-1]
  the zero-padded max is not the row max.

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M344

variable {N : ℕ}

-- BEGIN SPEC
-- `row = tl.load(X + offs, mask=offs < N, other=-float('inf'))` with `offs = tl.arange(0, 32)`:
-- lane `l` of the warp holds `x[l]` if `l < N`, and −∞ (`⊥`) otherwise.
def lanes (x : Fin N → ℝ) (l : Fin 32) : WithBot ℝ :=
  if h : l.val < N then ↑(x ⟨l.val, h⟩) else ⊥

-- `tl.exp(row - m)` on one lane: a padded lane gives exp(−∞ − m) = 0.
noncomputable def expm : WithBot ℝ → ℝ → ℝ
  | ⊥, _ => 0
  | (a : ℝ), m => Real.exp (a - m)

-- `row = tl.load(X + offs, mask=offs < N, other=0.0)`: the same load, padded with 0 instead.
def lanesZero (x : Fin N → ℝ) (l : Fin 32) : ℝ :=
  if h : l.val < N then x ⟨l.val, h⟩ else 0
-- END SPEC

/- SKELETON · warp_max
  1. Pin the warp max by two inequalities:                                          R1
  2. Warp max ≤ row max, one lane `l` at a time:                                    R2, intro l _
       unfold the lane and split on `l < N`:                                        R3, R4
       a live lane: compare in ℝ, where it is one of the row's terms:               R5 → R6
       a padded lane is ⊥:                                                          R7
  3. Row max ≤ warp max: write the cast row max as a `WithBot` max, then take one
     row entry `i` at a time:                                                       R8, R2, intro i _
       name the value of lane i first:
         hl : lanes x ⟨i.val, by omega⟩ = ↑(x i)           proof: R10 (the index), R11 (`simp [lanes]`)
       read `(WithBot.some ∘ x) i` as `↑(x i)`, then turn it back into lane i; the
       only `↑(x i)` is on the left (`sup (lanes x)` never applies `lanes x`):      R9, rw [← hl]
       a lane is below the warp max:                                                R12
-/
-- BEGIN SPEC
-- `tl.max(row, axis=0)`: the max over the 32 lanes is the max of the N entries of the row.
theorem warp_max (hN : 0 < N) (h32 : N ≤ 32) (x : Fin N → ℝ) :
    Finset.univ.sup (lanes x) = ↑(Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ x) :=
-- END SPEC
  by
    apply le_antisymm
    · apply Finset.sup_le
      intro l _
      unfold lanes
      split
      · rw [WithBot.coe_le_coe]
        exact Finset.le_sup' x (Finset.mem_univ _)
      · exact bot_le
    · rw [Finset.coe_sup']
      apply Finset.sup_le
      intro i _
      -- WHY: lane `i` is a `Fin 32` index built from `i : Fin N`; `omega` uses `↑i < N ≤ 32`.
      have hl : lanes x ⟨i.val, by omega⟩ = ↑(x i) := by
        simp [lanes]
      -- WHY: `← hl` turns `↑(x i)` back into lane i, so `Finset.le_sup` applies to `lanes x`.
      rw [Function.comp_apply, ← hl]
      exact Finset.le_sup (Finset.mem_univ _)

/- SKELETON · warp_sum
  1. Count the lanes as N + (32 − N): rewrite with `32 = N + (32 − N)`. Only the
     left sum is over `Fin 32` (the row sum is over `Fin N`), so that one changes:  R13, R14
  2. Split it into the N live lanes and the 32 − N padded lanes:                    R15
  3. Read the lane indices, take the live / the ⊥ branch, evaluate `expm`; the live
     sum is the row sum and the padded terms are 0 (automatic):      simp [lanes, expm] (R16, R11, R17)
-/
-- BEGIN SPEC
-- `tl.sum(tl.exp(row - m), axis=0)`: the padded lanes add nothing, for any reference point `m`.
theorem warp_sum (h32 : N ≤ 32) (x : Fin N → ℝ) (m : ℝ) :
    ∑ l : Fin 32, expm (lanes x l) m = ∑ i, Real.exp (x i - m) :=
-- END SPEC
  by
    -- WHY: `Nat.add_sub_cancel' h32 : N + (32 - N) = 32`, so only the sum over `Fin 32` is rewritten.
    rw [← Fin.sum_congr' _ (Nat.add_sub_cancel' h32), Fin.sum_univ_add]
    simp [lanes, expm]

/- SKELETON · zero_pad_wrong
  1. Compute both sides first, as two facts:
       h1 : the zero-padded max of ![-1] is 0
            pin it:                                                                 R1
            ≤ 0: one lane at a time, unfold and split, `simp` in each case:        R18, R3, R4
            ≥ 0: lane 1 is padded and holds 0, then `simp [lanesZero]`:            R19
  2. Put h1 in for the left side:                                                   rw [h1]
  3. `norm_num` evaluates the row max of ![-1] to -1 and closes `0 ≠ -1`:           R20
-/
-- BEGIN SPEC
-- `other=0.0` is wrong for `tl.max`: a negative row gets max 0 from its padded lanes.
theorem zero_pad_wrong :
    Finset.univ.sup' Finset.univ_nonempty (lanesZero ![(-1 : ℝ)]) ≠
      Finset.univ.sup' Finset.univ_nonempty ![(-1 : ℝ)] :=
-- END SPEC
  by
    have h1 : Finset.univ.sup' Finset.univ_nonempty (lanesZero ![(-1 : ℝ)]) = 0 := by
      apply le_antisymm
      · apply Finset.sup'_le
        intro l _
        unfold lanesZero
        split <;> simp
      -- WHY: lane 1 is past N = 1, so it holds the padding value 0.
      · apply Finset.le_sup'_of_le _ (Finset.mem_univ 1)
        simp [lanesZero]
    rw [h1]
    -- WHY: `norm_num` evaluates the max over `Fin 1` (`Finset.sup'_const`) to -1, then `0 ≠ -1`.
    norm_num

end M344

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A max is pinned by two `≤`, and each `≤` is proved one term at a time (R1, R2, R18). Part 2: the 32
    lanes are N live lanes followed by 32 − N padded ones (R13–R15). Part 3: compute the zero-padded max.
H2. Part 1: `apply le_antisymm`; for `≤`, `apply Finset.sup_le` and split each lane on `l < N`; for `≥`,
    `rw [Finset.coe_sup']` first, then `apply Finset.sup_le` and look at lane `⟨i.val, by omega⟩`.
    Part 2: `Nat.add_sub_cancel' h32 : N + (32 - N) = 32` feeds `Fin.sum_congr'` (R14), then R15.
    Part 3: `have h1 : … = 0` by `le_antisymm` with `Finset.sup'_le` and `Finset.le_sup'_of_le`.
H3. Part 1, `≥`: `have hl : lanes x ⟨i.val, by omega⟩ = ↑(x i) := by simp [lanes]`, then
    `rw [Function.comp_apply, ← hl]` and R12.
    Part 2: `rw [← Fin.sum_congr' _ (Nat.add_sub_cancel' h32), Fin.sum_univ_add]`, then `simp [lanes, expm]`.
    Part 3: the `≥ 0` half is `apply Finset.le_sup'_of_le _ (Finset.mem_univ 1)` (lane 1 holds 0);
    after `h1`, `rw [h1]` and `norm_num`.
-/
