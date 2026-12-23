/- E187 | One Bellman backup on a two-state docking MDP | 2-3 min | MDP structure, Finset.sup', Fin.univ_succ, Fin.sum_univ_two, norm_num, mathlib
GOAL
  A Markov decision process (MDP) models a robot that acts under uncertainty. In state `s` it picks an action
  `a`, earns the reward `R s a`, and lands in state `s'` with probability `P s a s'`. The discount `γ < 1`
  makes later rewards count less. For a value function `V : S → ℝ` (a guess of how good each state is):
    `qval M V s a = R s a + γ * ∑ s', P s a s' * V s'`   the value of taking `a` in `s`, then collecting `V`
    `evalOp M π V s`                                     that value for the action `π s` of a fixed policy `π`
    `bellman M V s`                                      that value for the best action: one Bellman backup
  (`evalOp` belongs to the same vocabulary; neither theorem uses it.) In `dock`, state 0 is "undocked" and
  state 1 is "docked". For `V = ![0, 4]` (`V 0 = 0`, `V 1 = 4`), prove that trying to dock from state 0 is worth
  1/2, and that the backup at state 0 is also 1/2, so docking is the best action.

GUIDE
  Entries R1–R6: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E187

-- BEGIN SPEC
/-- A finite Markov decision process with states `S` and actions `A`. -/
structure MDP (S A : Type) [Fintype S] where
  /-- `P s a s'` is the probability of moving from `s` to `s'` under action `a`. -/
  P : S → A → S → ℝ
  /-- `R s a` is the reward for taking action `a` in state `s`. -/
  R : S → A → ℝ
  /-- The discount factor. -/
  γ : ℝ
  P_nonneg : ∀ s a s', 0 ≤ P s a s'
  P_sum : ∀ s a, ∑ s', P s a s' = 1
  γ_nonneg : 0 ≤ γ
  γ_lt_one : γ < 1

/-- The value of taking action `a` in state `s` and then collecting `V`. -/
noncomputable def qval {S A : Type} [Fintype S] (M : MDP S A) (V : S → ℝ) (s : S) (a : A) : ℝ :=
  M.R s a + M.γ * ∑ s', M.P s a s' * V s'

/-- One backup under the fixed policy `π`. -/
noncomputable def evalOp {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) (V : S → ℝ) (s : S) : ℝ :=
  qval M V s (π s)

/-- One backup under the best action: the maximum of `qval M V s a` over all actions `a`. -/
noncomputable def bellman {S A : Type} [Fintype S] [Fintype A] [Nonempty A]
    (M : MDP S A) (V : S → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (qval M V s)
-- END SPEC

-- BEGIN SPEC
/-- States: 0 = undocked, 1 = docked (never left, reward 2 per step).
Actions at state 0: 0 = wait (reward 0, stays), 1 = try to dock (reward -1, succeeds with probability 3/4). -/
noncomputable def dock : MDP (Fin 2) (Fin 2) where
  P := ![![![1, 0], ![1/4, 3/4]],   -- from state 0: wait, try to dock
         ![![0, 1], ![0, 1]]]       -- from state 1: both actions stay
  R := ![![0, -1], ![2, 2]]
  γ := 1/2
  P_nonneg := by intro s a s'; fin_cases s <;> fin_cases a <;> fin_cases s' <;> norm_num
  P_sum := by intro s a; fin_cases s <;> fin_cases a <;> norm_num [Fin.sum_univ_two]
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num
-- END SPEC

/- SKELETON · dock_q
  1. Unfold `qval`:                                                         R1
       dock.R 0 1 + dock.γ * ∑ s', dock.P 0 1 s' * ![0, 4] s' = 1 / 2
  2. The sum over the two next states → two terms:                          R2
       dock.R 0 1 + dock.γ * (dock.P 0 1 0 * ![0, 4] 0 + dock.P 0 1 1 * ![0, 4] 1) = 1 / 2
  3. Put in the numbers of `dock` and compute, in one `norm_num`:           R6 with R3, R4
-/
-- BEGIN SPEC
theorem dock_q : qval dock ![0, 4] 0 1 = 1/2 :=
-- END SPEC
  by
    simp only [qval]
    rw [Fin.sum_univ_two]
    norm_num [dock]

/- SKELETON · dock_backup
  1. Unfold `bellman` only:                                                 R1
       Finset.univ.sup' ⋯ (qval dock ![0, 4] 0) = 1 / 2
  2. The maximum over the two actions → a `max` of two numbers:             R5
       max (qval dock ![0, 4] 0 0) (qval dock ![0, 4] 0 1) = 2⁻¹
  3. Evaluate both `qval`s and the `max`, in one `norm_num`:                R6 with R1–R4
-/
-- BEGIN SPEC
theorem dock_backup : bellman dock ![0, 4] 0 = 1/2 :=
-- END SPEC
  by
    simp only [bellman]
    simp [Fin.univ_succ]
    norm_num [qval, dock, Fin.sum_univ_two]

end E187

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. By hand: waiting is worth 0 + 1/2 * (1 * 0 + 0 * 4) = 0, docking is worth -1 + 1/2 * (1/4 * 0 + 3/4 * 4) = 1/2.
    Unfold the definitions (R1) until Lean sees the same arithmetic.
H2. `dock_q`: write the sum as two terms (R2), then compute (R6). `dock_backup`: first turn the maximum over
    all actions into a `max` of two numbers (R5); only then evaluate the two `qval`s (R6).
H3. `dock_q` ends with `norm_num [dock]`. In `dock_backup`, `simp [Fin.univ_succ]` produces the `max`, and
    `norm_num [qval, dock, Fin.sum_univ_two]` finishes.
-/
