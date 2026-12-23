/- H223 | Simulated rollouts: Monte-Carlo evaluation is unbiased for the truncated value | 45-75 min | MDP, Monte-Carlo rollout, path sums, Fin.consEquiv, Fin.tail, induction, Function.iterate, LipschitzWith.iterate, sup norm, mathlib
GOAL
  A finite Markov decision process `M` has states `S`, actions `A`, transition probabilities `M.P s a s'`,
  rewards `M.R s a` and a discount `M.γ` with `0 ≤ γ < 1`. A policy `π : S → A` picks an action in each state.
  A simulator starts in `s`, follows `π` for `H` steps and visits the states `x 0, …, x (H - 1)`. That is one
  rollout: `pathProb M π H s x` is its probability, `pathRet M π H s x` its discounted return (total reward,
  with step `k` weighted by `γ ^ k`), and `rolloutValue M π H s` the expected return over all paths `x`.
  `evalOp M π V` is one step of policy evaluation: `(evalOp M π V) s = R s (π s) + γ * ∑ s', P s (π s) s' * V s'`.
  The value of `π` is the `V : S → ℝ` with `evalOp M π V = V`. `‖V‖` is the maximum of `|V s|` over `s`.
  `pathProb_dist`: the path probabilities are `≥ 0` and add up to 1.
  `rollout_eq_iterate`: the expected return is exactly `H` steps of policy evaluation, started from 0.
  `rollout_truncation_error`: stopping after `H` steps costs at most `γ ^ H * ‖V‖`.
  "Unbiased" is a statement about this exact expectation. Samples and their random error are left out.

GUIDE
  Entries R1–R34: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H223

/- MODEL: finite state space, discrete time, exact real numbers.
  · `x : Fin H → S` holds the `H` states AFTER the start `s`. So `x 0` is where the first step lands.
  · `Fin.tail x` is `x` without its first entry: the rest of the rollout, which starts in `x 0`.
  · The policy is deterministic; all randomness is in `M.P`.
-/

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

/-- Probability that the first `H` steps from `s` visit the states `x 0, …, x (H - 1)`. -/
noncomputable def pathProb {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) :
    (H : ℕ) → S → (Fin H → S) → ℝ
  | 0, _, _ => 1
  | H + 1, s, x => M.P s (π s) (x 0) * pathProb M π H (x 0) (Fin.tail x)

/-- Discounted reward collected in those `H` steps. -/
noncomputable def pathRet {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) :
    (H : ℕ) → S → (Fin H → S) → ℝ
  | 0, _, _ => 0
  | H + 1, s, x => M.R s (π s) + M.γ * pathRet M π H (x 0) (Fin.tail x)

/-- Expected return of one simulated rollout of length `H` from `s`. -/
noncomputable def rolloutValue {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) (H : ℕ) (s : S) : ℝ :=
  ∑ x : Fin H → S, pathProb M π H s x * pathRet M π H s x
-- END SPEC

/- SKELETON · sum_cons_split   (milestone 1: used by `pathProb_dist` and `rollout_succ`)
  Every path with `H + 1` states is `Fin.cons s y` for exactly one pair (first state `s`, rest `y`).
  1. The double sum on the right → one sum over pairs                                R1
       checkpoint: ⊢ ∑ x, f x = ∑ x, f (Fin.cons x.1 x.2)
  2. Swap the sides, then compare the sums along the equivalence `Fin.consEquiv fun _ => S`   R2 → R3
  3. Term by term both sides are the same by definition                              R4
-/
-- MILESTONE (optional: change or delete)
theorem sum_cons_split {S : Type} [Fintype S] {H : ℕ} (f : (Fin (H + 1) → S) → ℝ) :
    ∑ x, f x = ∑ s, ∑ y : Fin H → S, f (Fin.cons s y) := by
  rw [← Fintype.sum_prod_type']
  symm
  exact Fintype.sum_equiv (Fin.consEquiv fun _ => S) _ _ fun p => rfl

/- SKELETON · pathProb_dist
  Replace the `sorry` by `by` and indented tactics.
  1. Split the `∧`. Do steps 2–3 for the first goal and steps 4–5 for the second.    constructor
  2. Induction on `H`, for every start state `s`: the rest of a path starts elsewhere   R5
  3. Both cases hold by definition: `intro x`, then `exact` or `refine`, no unfolding needed.
       zero: the probability is the number 1                                         `exact zero_le_one`
       succ: a product; `M.P_nonneg _ _ _` proves the first factor `≥ 0`, `ih _ _` the second   R6
  4. Induction again. zero: a sum over the single path of length 0                   R5, R7 with R8
  5. succ: split off the first state                                                 rw with milestone 1
       unfold one step and evaluate the entries of `Fin.cons`                        R8, R9
         checkpoint: ⊢ ∑ x, ∑ x_1, M.P s (π s) x * pathProb M π H x x_1 = 1
       pull the first factor out of the inner sum, which is then 1 by `ih`           R10, then `ih`, `mul_one`
         checkpoint: ⊢ ∑ x, M.P s (π s) x = 1
       that is a field of `M`
-/
-- BEGIN SPEC
theorem pathProb_dist {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) (H : ℕ) (s : S) :
    (∀ x, 0 ≤ pathProb M π H s x) ∧ ∑ x, pathProb M π H s x = 1 :=
-- END SPEC
  by
    constructor
    · induction H generalizing s with
      | zero =>
        intro x
        exact zero_le_one
      | succ H ih =>
        intro x
        exact mul_nonneg (M.P_nonneg _ _ _) (ih _ _)
    · induction H generalizing s with
      | zero => simp [pathProb]
      | succ H ih =>
        rw [sum_cons_split]
        simp only [pathProb, Fin.cons_zero, Fin.tail_cons]
        simp only [← Finset.mul_sum, ih, mul_one]
        exact M.P_sum _ _

/- SKELETON · rollout_succ   (milestone 2: the step of `rollout_eq_iterate`)
  1. First the inner sum, for one fixed first state `s'`. The rests `y` have total probability 1:
       hinner : ∀ s', ∑ y, M.P s (π s) s' * pathProb M π H s' y * (M.R s (π s) + M.γ * pathRet M π H s' y)
                  = M.P s (π s) s' * M.R s (π s) + M.γ * (M.P s (π s) s' * rolloutValue M π H s')
     proof: `intro s'`, then a chain of three links                                  R11
       … = ∑ y, (M.P s (π s) s' * M.R s (π s) * pathProb M π H s' y
                 + M.γ * M.P s (π s) s' * (pathProb M π H s' y * pathRet M π H s' y))      R12 → R13
       … = M.P s (π s) s' * M.R s (π s) * ∑ y, pathProb M π H s' y
             + M.γ * M.P s (π s) s' * ∑ y, pathProb M π H s' y * pathRet M π H s' y        R14, then R10 for each sum
       … = the right side of `hinner`       second half of `pathProb_dist M π H s'`, unfold   R15, R13
  2. Unfold `rolloutValue` on the left (`rw` does only that one), split off the first state   rw, milestone 1
  3. Unfold one step of `pathProb` and `pathRet`, evaluate `Fin.cons`                R8, R9
       checkpoint: ⊢ ∑ x, ∑ x_1, M.P s (π s) x * pathProb M π H x x_1 * (M.R s (π s) + M.γ * pathRet M π H x x_1) =
                       M.R s (π s) + M.γ * ∑ s', M.P s (π s) s' * rolloutValue M π H s'
  4. Use `hinner` under the outer sum                                                R16
  5. Split the sum, pull the reward out of the first part to the right               R14, R17
       checkpoint:
       ⊢ (∑ i, M.P s (π s) i) * M.R s (π s) + ∑ x, M.γ * (M.P s (π s) x * rolloutValue M π H x) =
           M.R s (π s) + M.γ * ∑ s', M.P s (π s) s' * rolloutValue M π H s'
  6. The probabilities add up to 1; then pull `M.γ` out of the second part to the left   `M.P_sum`, one_mul, R10
     Now both sides are the same, and the last `rw` closes the goal by itself, as in W3.
-/
-- MILESTONE (optional: change or delete)
theorem rollout_succ {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) (H : ℕ) (s : S) :
    rolloutValue M π (H + 1) s =
      M.R s (π s) + M.γ * ∑ s', M.P s (π s) s' * rolloutValue M π H s' := by
  have hinner : ∀ s', ∑ y, M.P s (π s) s' * pathProb M π H s' y *
        (M.R s (π s) + M.γ * pathRet M π H s' y)
      = M.P s (π s) s' * M.R s (π s) + M.γ * (M.P s (π s) s' * rolloutValue M π H s') := by
    intro s'
    calc ∑ y, M.P s (π s) s' * pathProb M π H s' y * (M.R s (π s) + M.γ * pathRet M π H s' y)
        = ∑ y, (M.P s (π s) s' * M.R s (π s) * pathProb M π H s' y
            + M.γ * M.P s (π s) s' * (pathProb M π H s' y * pathRet M π H s' y)) :=
          Finset.sum_congr rfl fun y _ => by ring
      _ = M.P s (π s) s' * M.R s (π s) * ∑ y, pathProb M π H s' y
            + M.γ * M.P s (π s) s' * ∑ y, pathProb M π H s' y * pathRet M π H s' y := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = M.P s (π s) s' * M.R s (π s) + M.γ * (M.P s (π s) s' * rolloutValue M π H s') := by
          rw [(pathProb_dist M π H s').2, rolloutValue]
          ring
  rw [rolloutValue, sum_cons_split]
  simp only [pathProb, pathRet, Fin.cons_zero, Fin.tail_cons]
  simp only [hinner]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, M.P_sum, one_mul, ← Finset.mul_sum]

/- SKELETON · rollout_eq_iterate
  Replace the `sorry` by `by` and indented tactics.
  1. Induction on `H`. The statement is about functions, so no start state needs generalizing   R5
  2. zero: at one state both sides are 0                                             R18, R7 with R8
  3. succ: take the LAST of the `H + 1` evaluation steps outside, then use `ih` from right to left   R19, rw
       checkpoint: ⊢ rolloutValue M π (H + 1) = evalOp M π (rolloutValue M π H)
  4. At one state this is milestone 2: `evalOp` and `qval` unfold by definition, so `exact` accepts it   R18
-/
-- BEGIN SPEC
theorem rollout_eq_iterate {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) (H : ℕ) :
    rolloutValue M π H = (evalOp M π)^[H] 0 :=
-- END SPEC
  by
    induction H with
    | zero =>
      funext s
      simp [rolloutValue, pathRet]
    | succ H ih =>
      rw [Function.iterate_succ_apply', ← ih]
      funext s
      exact rollout_succ M π H s

/-- The discount as a nonnegative real, the type `LipschitzWith` expects. -/
noncomputable def γNN {S A : Type} [Fintype S] (M : MDP S A) : NNReal := ⟨M.γ, M.γ_nonneg⟩

/- SKELETON · evalOp_lipschitz   (milestone 3: used by `rollout_truncation_error`)
  (The Lipschitz half, `.2`, of M382's `evalOp_contracting` is the same fact. If you solved it, adapt that part.)
  1. One inequality between norms, for arbitrary `V` and `W`                         R20, R21 (twice)
     Show the constant as `M.γ`, not `↑(γNN M)`                                      R22
  2. Sup norm → one state `s`                                                        R23
       0 ≤ the bound:  mul_nonneg M.γ_nonneg (norm_nonneg _)
  3. The rewards cancel in the difference:
       hdiff : (evalOp M π V - evalOp M π W) s = M.γ * ∑ s', M.P s (π s) s' * (V - W) s'
       proof: unfold, R24, R25 in one `simp only`, then R13
  4. rw [hdiff], norm → absolute value, take `M.γ` out and cancel it                 R26, R27, R28
       left: ⊢ |∑ s', M.P s (π s) s' * (V - W) s'| ≤ ‖V - W‖
  5. A chain of three links                                                          R11
       |∑ …| ≤ ∑ |…|                                                                 R29
       ∑ |…| ≤ ∑ s', M.P s (π s) s' * ‖V - W‖                                        R30, then R27, R28, R31
         after R28: ⊢ |(V - W) s'| ≤ ‖V - W‖, which `exact` closes with R31's lemma (it sees `|…|` as `‖…‖`)
       … = ‖V - W‖                                                                   R17, `M.P_sum`, one_mul
-/
-- MILESTONE (optional: change or delete)
theorem evalOp_lipschitz {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) :
    LipschitzWith (γNN M) (evalOp M π) := by
  refine LipschitzWith.of_dist_le_mul fun V W => ?_
  rw [dist_eq_norm, dist_eq_norm]
  change _ ≤ M.γ * _
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg M.γ_nonneg (norm_nonneg _))]
  intro s
  have hdiff : (evalOp M π V - evalOp M π W) s
      = M.γ * ∑ s', M.P s (π s) s' * (V - W) s' := by
    simp only [evalOp, qval, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg M.γ_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ M.γ_nonneg
  calc |∑ s', M.P s (π s) s' * (V - W) s'|
      ≤ ∑ s', |M.P s (π s) s' * (V - W) s'| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s', M.P s (π s) s' * ‖V - W‖ := by
        refine Finset.sum_le_sum fun s' _ => ?_
        rw [abs_mul, abs_of_nonneg (M.P_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (V - W) s') (M.P_nonneg _ _ _)
    _ = ‖V - W‖ := by rw [← Finset.sum_mul, M.P_sum, one_mul]

/- SKELETON · rollout_truncation_error
  Replace the `sorry` by `by` and indented tactics.
  1. `V` does not move, however often you evaluate:
       hfix : (evalOp M π)^[H] V = V                                                 R32
  2. `H` evaluation steps shrink the distance from 0 to `V` by the factor `γ ^ H`    milestone 3, R33
       h : dist ((evalOp M π)^[H] 0) ((evalOp M π)^[H] V) ≤ ↑(γNN M ^ H) * dist 0 V
  3. Rewrite in `h`: `rollout_eq_iterate` (right to left), `hfix`, distances → norms, `0 - V`   R21, R34
       checkpoint: h : ‖rolloutValue M π H - V‖ ≤ ↑(γNN M ^ H) * ‖V‖
  4. One state is at most the norm; continue with `h`                                R31
     `exact … .trans h` accepts the constant `↑(γNN M ^ H)` as it is. If you finish with `linarith` instead,
     show it as `M.γ ^ H` first                                                      R22 (`change … at h`)
-/
-- BEGIN SPEC
theorem rollout_truncation_error {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) {V : S → ℝ}
    (hV : evalOp M π V = V) (H : ℕ) (s : S) :
    |rolloutValue M π H s - V s| ≤ M.γ ^ H * ‖V‖ :=
-- END SPEC
  by
    have hfix : (evalOp M π)^[H] V = V := Function.IsFixedPt.iterate hV H
    have h := ((evalOp_lipschitz M π).iterate H).dist_le_mul 0 V
    rw [← rollout_eq_iterate, hfix, dist_eq_norm, dist_eq_norm, zero_sub, norm_neg] at h
    exact (norm_le_pi_norm (rolloutValue M π H - V) s).trans h

end H223

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A path of length `H + 1` is a first state `x 0` and a path of length `H` from there. Its probability is one
    factor times the probability of the rest, and its return is one reward plus `γ` times the return of the
    rest. So every sum over long paths is a sum over first states of a sum over short paths. For the error:
    a rollout is `H` evaluation steps from 0, `V` is `H` evaluation steps from `V`, and each step brings two
    functions closer by the factor `γ`.
H2. Milestone 1 is one change of variables (R1, R3 with `Fin.consEquiv`). `pathProb_dist`: induction on `H`
    generalizing `s` (R5), then milestone 1, R8, R9 and R10 until `ih` fits. `rollout_succ`: the reward part of
    the inner sum needs `pathProb_dist`, the `γ` part is `rolloutValue M π H s'` by definition.
    `rollout_eq_iterate`: `Function.iterate_succ_apply'` (R19), with the prime. `rollout_truncation_error`: R32, R33.
H3. Milestone 1: `rw [← Fintype.sum_prod_type']; symm`, then
      `exact Fintype.sum_equiv (Fin.consEquiv fun _ => S) _ _ fun p => rfl`.
    Step of the second half of `pathProb_dist`: `rw [sum_cons_split]`, then
      `simp only [pathProb, Fin.cons_zero, Fin.tail_cons]; simp only [← Finset.mul_sum, ih, mul_one]`.
    End of `rollout_succ`: `simp only [hinner]`, then
      `rw [Finset.sum_add_distrib, ← Finset.sum_mul, M.P_sum, one_mul, ← Finset.mul_sum]`.
    `rollout_truncation_error`: `have h := ((evalOp_lipschitz M π).iterate H).dist_le_mul 0 V`, and at the end
      `exact (norm_le_pi_norm (rolloutValue M π H - V) s).trans h`.
-/
