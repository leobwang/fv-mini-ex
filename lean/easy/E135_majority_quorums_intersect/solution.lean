/- E135 | Majority quorums intersect | 2-3 min | distributed, quorum, Finset, Finset.card, Finset.Nonempty, unfold, apply, Finset.inter_nonempty_of_card_lt_card_add_card, Finset.subset_univ, Finset.card_univ, Fintype.card_fin, omega, mathlib
GOAL
  A system has `n` processes, named by `Fin n = {0, …, n - 1}`. A quorum `Q : Finset (Fin n)` is a
  finite set of processes, and `Q.card` is its number of members. `Q` is a majority quorum,
  `IsMajority Q`, when `n < 2 * Q.card`. Prove, for every `n`, that two majority quorums `Q₁, Q₂`
  share a process: `(Q₁ ∩ Q₂).Nonempty` (some process lies in both). Majority protocols such as
  Paxos (agreement on one value) and ABD (a replicated register) rest on this fact.

GUIDE
  Entries R1–R6: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E135

-- BEGIN SPEC
-- Processes are `Fin n`; a quorum is a finite set of processes.
-- A majority quorum holds strictly more than half of the `n` processes.
def IsMajority {n : ℕ} (Q : Finset (Fin n)) : Prop := n < 2 * Q.card
-- END SPEC

/- SKELETON · majority_quorums_intersect
  1. Turn both hypotheses into inequalities between numbers:                R1
       h₁ : n < 2 * Q₁.card,  h₂ : n < 2 * Q₂.card
  2. "They meet" follows from counting: both quorums sit inside the set of
     all processes, so it is enough that its size is < Q₁.card + Q₂.card:   R2, with R3 for each quorum
  3. The set of all processes has size `n`:                                 R4 → R5
  4. What is left is linear arithmetic over ℕ, from h₁ and h₂:              R6
-/
-- BEGIN SPEC
theorem majority_quorums_intersect {n : ℕ} (Q₁ Q₂ : Finset (Fin n))
    (h₁ : IsMajority Q₁) (h₂ : IsMajority Q₂) : (Q₁ ∩ Q₂).Nonempty :=
-- END SPEC
  by
    unfold IsMajority at h₁ h₂
    apply Finset.inter_nonempty_of_card_lt_card_add_card (Finset.subset_univ Q₁) (Finset.subset_univ Q₂)
    rw [Finset.card_univ, Fintype.card_fin]
    omega

end E135

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two subsets of an `n`-element set must overlap when their sizes add up to more than `n`. Look
    for a `Finset` lemma whose conclusion is `(t ∩ u).Nonempty`, and take the set of all processes
    as the big set.
H2. `unfold IsMajority at h₁ h₂` (R1). Then `apply Finset.inter_nonempty_of_card_lt_card_add_card`,
    giving it `Finset.subset_univ` for each quorum (R2, R3). The goal becomes a comparison with
    `Finset.univ.card`; rewrite that to `n` (R4, R5) and let `omega` finish (R6).
H3. `apply Finset.inter_nonempty_of_card_lt_card_add_card (Finset.subset_univ Q₁) (Finset.subset_univ Q₂)`,
    then `rw [Finset.card_univ, Fintype.card_fin]`; the goal is now `n < Q₁.card + Q₂.card`.
-/
