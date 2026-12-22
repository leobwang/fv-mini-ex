/- M299 | Cut-and-choose: the median cut is the cutter's guarantee | 10-15 min | fair division, structure, intermediate value theorem, Set.image, split_ifs at, linarith, mathlib
GOAL
  A cake is the interval `[0,1]`. A player's valuation `V : Val` gives the worth `V.F x` of the piece
  `[0,x]`; the whole cake is worth 1, so `[x,1]` is worth `1 - V.F x`. The cutter `A` cuts at `x`, the
  chooser `B` takes the piece `B` values more (`[0,x]` on ties), and `A` gets the other one.
  `shares A B x` is the pair (worth of A's piece to A, worth of B's piece to B).
  Prove that `A` can cut at her median (`A.F x = 1/2`), that the chooser always gets at least half,
  and that a cut guarantees `A` half against every chooser exactly when it is at her median.
BANNED: grind, try?

GUIDE
  Entries R1–R11: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M299

-- BEGIN SPEC
-- A valuation of the cake [0,1]: F x is the worth of the piece [0,x]; the whole cake is worth 1.
structure Val where
  F : ℝ → ℝ
  cont : ContinuousOn F (Set.Icc 0 1)
  mono : MonotoneOn F (Set.Icc 0 1)
  zero : F 0 = 0
  one : F 1 = 1

-- A cuts at x. B takes the piece B values more ([0,x] on ties), and A gets the other piece.
-- The result is (A's piece as valued by A, B's piece as valued by B).
noncomputable def shares (A B : Val) (x : ℝ) : ℝ × ℝ :=
  if 1 - B.F x ≤ B.F x then (1 - A.F x, B.F x) else (A.F x, 1 - B.F x)
-- END SPEC

/- SKELETON · cut_exists
  1. `A.F` is continuous on `[0,1]`, so it takes every value between its
     values at the two ends:                                                 R1
  2. Replace the two end values, using the fields of `A`:                    R2
       checkpoint   h : Set.Icc 0 1 ⊆ A.F '' Set.Icc 0 1
  3. A separate fact: the target value lies in `[0,1]`:                      `have`, R3
  4. Feed that fact to `h`:                                                  R4
  5. Read the result as an `∃`; it is the goal. Optional: `exact` accepts
     the image form too:                                                     R5
-/
-- BEGIN SPEC
theorem cut_exists (A : Val) : ∃ x ∈ Set.Icc (0 : ℝ) 1, A.F x = 1 / 2 :=
-- END SPEC
  by
    have h := intermediate_value_Icc zero_le_one A.cont
    rw [A.zero, A.one] at h
    have hmid : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
    have h1 := h hmid
    rw [Set.mem_image] at h1
    exact h1

/- SKELETON · chooser_proportional
  1. Unfold the shares, so the goal shows the `if`:                          R6
  2. Split on which piece `B` takes:                                         R7
       checkpoint, first goal   h : 1 - B.F x ≤ B.F x
                                ⊢ 1 / 2 ≤ (1 - A.F x, B.F x).2
  3. In both goals `h` says that `B`'s piece is the larger one:              R8 on all goals (`<;>`)
-/
-- BEGIN SPEC
theorem chooser_proportional (A B : Val) (x : ℝ) : 1 / 2 ≤ (shares A B x).2 :=
-- END SPEC
  by
    unfold shares
    split_ifs with h <;> linarith

/- SKELETON · median_cut_iff
  1. Split the `↔`:                                                          R9
  2. (→) Assume the guarantee `h`. It holds for every chooser, so use it for
     ONE chooser, the one who hurts `A` most. Who is that?                   `intro`, R10
  3. Unfold the shares in the new fact and split its `if`:                   R6 `at`, R11
       checkpoint, first goal, `(…)` is your chooser
         hc : 1 - (…).F x ≤ (…).F x
         h1 : 1 / 2 ≤ (1 - A.F x, (…).F x).1
         ⊢ A.F x = 1 / 2
  4. Both goals follow from `hc` and `h1`:                                   R8
  5. (←) Assume `A` cuts at her median, and take any chooser:                `intro`
     unfold, split, and finish both goals:                                   R6 → R7 → R8
-/
-- BEGIN SPEC
theorem median_cut_iff (A : Val) (x : ℝ) :
    (∀ B : Val, 1 / 2 ≤ (shares A B x).1) ↔ A.F x = 1 / 2 :=
-- END SPEC
  by
    constructor
    · intro h
      -- WHY: the worst chooser for A values the cake as A does, and takes the piece A wants.
      have h1 := h A
      unfold shares at h1
      split_ifs at h1 with hc <;> linarith
    · intro h B
      unfold shares
      split_ifs <;> linarith

end M299

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `cut_exists`: `A.F` goes continuously from 0 to 1. `chooser_proportional`: the two pieces are worth
    1 together to `B`, and `B` takes the larger. `median_cut_iff`, (→): if `A` does not cut at her
    median, one piece is worth less than half to her. Which chooser leaves her that piece?
    (←): at her median both pieces are worth the same to `A`, so the choice of `B` does not matter.
H2. `cut_exists`: get an inclusion from the intermediate value theorem (R1), rewrite its ends (R2) and
    apply it to `1 / 2 ∈ Set.Icc 0 1` (R3, R4, R5). `chooser_proportional`: unfold the shares in the
    goal (R6), split the `if` (R7) and finish both goals with R8. `median_cut_iff`, (→): `A` does worst
    against a chooser with her own taste, who takes the piece that `A` wants. Specialize `h` to that
    chooser (R10), then split the `if` in the hypothesis (R11) and finish with R8. (←): introduce the
    median fact and the chooser, then use R6, R7, R8 as in `chooser_proportional`.
H3. `cut_exists`: `have h := intermediate_value_Icc zero_le_one A.cont`, then
    `rw [A.zero, A.one] at h`. `median_cut_iff`, (→): `have h1 := h A`, then `unfold shares at h1` and
    `split_ifs at h1 with hc <;> linarith`. `chooser_proportional`, and (←) after `intro h B`: once the
    shares are unfolded, `split_ifs <;> linarith`.
-/
