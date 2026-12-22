/- E159 | Second-price auction with two bidders | 2-3 min | mechanism design, auction, dominant strategy, if-then-else, intro, unfold, split_ifs, linarith, mathlib
GOAL
  Bidders 0 and 1 submit sealed bids `b0 b1 : ℝ` for one item. The higher bid wins, bidder 0 wins
  ties, and the winner pays the other bid (the second price). The item is worth `v : ℝ` to bidder 0,
  so his utility `util0 v b0 b1` is `v - b1` if he wins (`b1 ≤ b0`) and `0` if he loses. Prove that
  bidding his true value is a dominant strategy: whatever bidder 1 bids (`b1`), no bid `b0` gives
  bidder 0 more than bidding `v` does.
BANNED: grind, try?

GUIDE
  Entries R1–R4: one per tactic, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  The theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E159

-- BEGIN SPEC
-- Bidder 0's utility: value v, own bid b0, rival bid b1. He wins ties and pays the rival's bid.
noncomputable def util0 (v b0 b1 : ℝ) : ℝ := if b1 ≤ b0 then v - b1 else 0
-- END SPEC

/- SKELETON · truthful0
  1. Fix the value and both bids:                                            R1
  2. Unfold the utility, so the goal shows one `if` on each side of `≤`:     R2
  3. Split both `if`s. Four goals: does bidder 0 win with the bid `b0`,
     and does he win with the bid `v`?                                       R3
  4. In every goal, both sides are now linear in `v` and `b1`, and the
     hypotheses say how `v` compares with `b1`:                              R4 on all goals (`<;>`)
-/
-- BEGIN SPEC
theorem truthful0 : ∀ v b0 b1 : ℝ, util0 v b0 b1 ≤ util0 v v b1 :=
-- END SPEC
  by
    intro v b0 b1
    unfold util0
    -- WHY: `<;>`, not `;`: `split_ifs` leaves four goals and each one needs `linarith`.
    split_ifs <;> linarith

end E159

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Bidder 0's own bid decides only whether he wins, never what he pays. Which cases are there, and
    in which of them do the two bids lead to different outcomes?
H2. Introduce the variables (R1), unfold `util0` (R2) and split both `if`s (R3). When the outcomes
    differ, the goal is `v - b1 ≤ 0` with `¬b1 ≤ v` in the context, or `0 ≤ v - b1` with `b1 ≤ v`.
    Linear arithmetic (R4) closes these, and the two trivial goals too.
H3. After `intro v b0 b1` and `unfold util0`, the last line is `split_ifs <;> linarith`.
-/
