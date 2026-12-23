/- M387 | Acting greedily on an approximate value function (Singh–Yee bound) | 15-20 min | MDP, Bellman operators, sup norm, fixed point, triangle inequality, mathlib
GOAL
  A finite Markov decision process (MDP) `M` has states `S` and actions `A`. In state `s`, action `a` earns the
  reward `M.R s a` and leads to state `s'` with probability `M.P s a s'`. The discount is `M.γ`, `0 ≤ γ < 1`.
  A policy `π : S → A` picks an action in each state. A value function `V : S → ℝ` gives each state a number.
    `qval M V s a = R s a + γ * ∑ s', P s a s' * V s'`   the value of `a` in `s`, collecting `V` afterwards
    `evalOp M π V s = qval M V s (π s)`                  the same, for the action that `π` picks
    `bellman M V s`                                      the largest `qval M V s a` over all actions `a`
  `evalOp M π` and `bellman M` turn `V` into a new value function. Applying one of them once is called a backup.
  A robot has only an estimate `V` of the optimal value function `Vs`, and acts greedily on it. How much value
  does it lose? `Vs` is optimal: `bellman M Vs = Vs`. `π` is greedy for `V`: `π s` attains the maximum
  `bellman M V s` in every state. `Vπ` is the value of `π`: `evalOp M π Vπ = Vπ`. `‖V‖` is the largest `|V s|`
  over all states, and `ε` bounds the error of the estimate: `‖V - Vs‖ ≤ ε`.
  Prove that `evalOp M π` shrinks distances by the factor `γ`, and that `‖Vs - Vπ‖ ≤ 2 * γ * ε / (1 - γ)`.
  The hypothesis `hT` says that `bellman M` shrinks distances by `γ` too. That is a theorem about every MDP,
  proved in M383; here you may use it.

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M387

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
/-- Already proved: the average of the numbers `X s'`, weighted by the probabilities `M.P s a s'`, is at most `‖X‖`
in absolute value. -/
theorem abs_expect_le {S A : Type} [Fintype S] (M : MDP S A) (s : S) (a : A) (X : S → ℝ) :
    |∑ s', M.P s a s' * X s'| ≤ ‖X‖ := by
  calc |∑ s', M.P s a s' * X s'|
      ≤ ∑ s', |M.P s a s' * X s'| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s', M.P s a s' * ‖X‖ := by
        refine Finset.sum_le_sum fun s' _ => ?_
        rw [abs_mul, abs_of_nonneg (M.P_nonneg s a s')]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm X s') (M.P_nonneg s a s')
    _ = ‖X‖ := by rw [← Finset.sum_mul, M.P_sum, one_mul]
-- END SPEC

/- SKELETON · evalOp_sub_norm_le
  1. Sup norm → one state `s`:                                                       R1
       ‖(evalOp M π V - evalOp M π W) s‖ ≤ M.γ * ‖V - W‖
     The side condition `0 ≤ M.γ * ‖V - W‖` is `mul_nonneg M.γ_nonneg (norm_nonneg _)`.
  2. Prove what the difference is at `s` (the rewards cancel):
       hdiff : (evalOp M π V - evalOp M π W) s
                 = M.γ * ∑ s', M.P s (π s) s' * (V - W) s'
     Unfold and split the sum in one `simp only`, then `ring`:                       R2, R3, R4, ring
  3. Rewrite the goal: hdiff, then norm → absolute value, then `M.γ` out of it:      rw [hdiff], R5, R6
       M.γ * |∑ s', M.P s (π s) s' * (V - W) s'| ≤ M.γ * ‖V - W‖
  4. Cancel `M.γ`; the supplied `abs_expect_le` is what remains:                     R7
-/
-- BEGIN SPEC
theorem evalOp_sub_norm_le {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) (V W : S → ℝ) :
    ‖evalOp M π V - evalOp M π W‖ ≤ M.γ * ‖V - W‖ :=
-- END SPEC
  by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg M.γ_nonneg (norm_nonneg _))]
    intro s
    have hdiff : (evalOp M π V - evalOp M π W) s
        = M.γ * ∑ s', M.P s (π s) s' * (V - W) s' := by
      simp only [evalOp, qval, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg M.γ_nonneg]
    exact mul_le_mul_of_nonneg_left (abs_expect_le M s (π s) (V - W)) M.γ_nonneg

/- SKELETON · greedy_loss_le
  1. Greedy means that both operators agree at `V`:                                  R8
       hgr : evalOp M π V = bellman M V
  2. Write the loss as three differences, each of ONE operator at two points:
       hsplit : Vs - Vπ = (bellman M Vs - bellman M V) + (evalOp M π V - evalOp M π Vs)
                            + (evalOp M π Vs - evalOp M π Vπ)
     Rewrite with hgr and the two fixed-point equations; the terms then cancel:      rw, R9
  3. Triangle inequality:                                                            rw [hsplit], R10
       htri : ‖Vs - Vπ‖ ≤ ‖bellman M Vs - bellman M V‖ + ‖evalOp M π V - evalOp M π Vs‖
                            + ‖evalOp M π Vs - evalOp M π Vπ‖
  4. Bound each piece, with the same `‖V - Vs‖` in the first two:
       h1 : ‖bellman M Vs - bellman M V‖ ≤ M.γ * ‖V - Vs‖                            hT, then R11 at h1
       h2 : ‖evalOp M π V - evalOp M π Vs‖ ≤ M.γ * ‖V - Vs‖                          evalOp_sub_norm_le
       h3 : ‖evalOp M π Vs - evalOp M π Vπ‖ ≤ M.γ * ‖Vs - Vπ‖                        evalOp_sub_norm_le
  5. Multiply `hε` by `M.γ`:                                                         R7
       hγε : M.γ * ‖V - Vs‖ ≤ M.γ * ε
  6. The loss is on both sides of the chain now. Clear the denominator, then add up: R12, R13, R14
       ‖Vs - Vπ‖ * (1 - M.γ) ≤ 2 * M.γ * ε
-/
-- BEGIN SPEC
theorem greedy_loss_le {S A : Type} [Fintype S] [Fintype A] [Nonempty A] (M : MDP S A)
    (hT : ∀ V W : S → ℝ, ‖bellman M V - bellman M W‖ ≤ M.γ * ‖V - W‖)
    {Vs V Vπ : S → ℝ} {ε : ℝ} {π : S → A}
    (hVs : bellman M Vs = Vs) (hε : ‖V - Vs‖ ≤ ε)
    (hgreedy : ∀ s, qval M V s (π s) = bellman M V s) (hVπ : evalOp M π Vπ = Vπ) :
    ‖Vs - Vπ‖ ≤ 2 * M.γ * ε / (1 - M.γ) :=
-- END SPEC
  by
    have hgr : evalOp M π V = bellman M V := funext hgreedy
    have hsplit : Vs - Vπ = (bellman M Vs - bellman M V) + (evalOp M π V - evalOp M π Vs)
        + (evalOp M π Vs - evalOp M π Vπ) := by
      rw [hgr, hVs, hVπ]
      abel
    have htri : ‖Vs - Vπ‖ ≤ ‖bellman M Vs - bellman M V‖ + ‖evalOp M π V - evalOp M π Vs‖
        + ‖evalOp M π Vs - evalOp M π Vπ‖ := by
      rw [hsplit]
      exact norm_add₃_le
    have h1 := hT Vs V
    rw [norm_sub_rev Vs V] at h1
    have h2 := evalOp_sub_norm_le M π V Vs
    have h3 := evalOp_sub_norm_le M π Vs Vπ
    have hγε := mul_le_mul_of_nonneg_left hε M.γ_nonneg
    rw [le_div_iff₀ (sub_pos.mpr M.γ_lt_one)]
    linarith

end M387

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `bellman M` and `evalOp M π` agree at `V`, because `π` is greedy there. So go from `Vs = bellman M Vs` to
    `Vπ = evalOp M π Vπ` in steps that never leave one operator, and change operators at `V`. The last step has
    size `γ * ‖Vs - Vπ‖`: the unknown appears again, with a factor below 1, so you can solve for it.
H2. First theorem: R1, then `hdiff` (R2–R4 and `ring`), then R5, R6, R7. Second theorem: `hgr` by R8, `hsplit`
    by `rw` and R9, `htri` by R10. Then three contraction bounds, `hε` times `M.γ` (R7), and R12 with R14.
H3. First theorem: after `hdiff` and R7, the goal is `abs_expect_le` with `X := V - W`. Second theorem:
    `hsplit` is `rw [hgr, hVs, hVπ]; abel`. `hγε := mul_le_mul_of_nonneg_left hε M.γ_nonneg`; without it the final
    `linarith` cannot use `hε`.
-/
