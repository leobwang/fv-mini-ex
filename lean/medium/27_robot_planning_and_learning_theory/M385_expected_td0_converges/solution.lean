/- M385 | Expected TD(0) is a damped Bellman iteration that converges to V^π | 15-20 min | MDP, TD(0), sup norm, triangle inequality, gcongr, ContractingWith, Tendsto, mathlib
GOAL
  A finite Markov decision process `M` has states `S`, actions `A`, transition probabilities `M.P s a s'`,
  rewards `M.R s a` and a discount `M.γ` with `0 ≤ γ < 1`. For a policy `π : S → A`, a robot in state `s` earns
  `r = R s (π s)` and lands in a random `s'`. TD(0) (temporal-difference learning with one-step lookahead)
  then moves its estimate `V s` by `η * (r + γ * V s' - V s)`, where `η` is the step size. Averaged over `s'`,
  this update is `V s + η * (T V s - V s)`, with `(T V) s = R s (π s) + γ * ∑ s', P s (π s) s' * V s'`
  (`evalOp M π`): `tdStep` below, at all states at once.
  With `‖V‖ = max over s of |V s|`, prove: for `η ≠ 0`, `tdStep` and `T` have the same fixed points; for
  `0 < η ≤ 1`, `tdStep` shrinks distances by the factor `1 - η * (1 - γ)`; and, given the value `Vπ` of `π`,
  that is, a `Vπ` with `T Vπ = Vπ` (assumed here; M382 proves there is exactly one), iterating `tdStep` from
  any `V0` converges to `Vπ`. Convergence of the random, sampled TD(0) is out of scope.

GUIDE
  Entries R1–R28: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Filter Topology

namespace M385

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

/-- The expected TD(0) update with step size `η`, applied to every state at once. -/
noncomputable def tdStep {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) (η : ℝ) (V : S → ℝ)
    (s : S) : ℝ :=
  V s + η * (evalOp M π V s - V s)
-- END SPEC

/-- GIVEN, already proved (it is the contraction of M382): one Bellman evaluation step shrinks sup-norm
distances by the factor `M.γ`. Use it in `tdStep_norm_sub_le`; you need not read the proof. -/
theorem evalOp_norm_sub_le {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) (V W : S → ℝ) :
    ‖evalOp M π V - evalOp M π W‖ ≤ M.γ * ‖V - W‖ := by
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

/- SKELETON · tdStep_fixed_iff
  1. Both equations between functions → equations at every state:                    R1 (twice)
       (∀ (x : S), tdStep M π η V x = V x) ↔ ∀ (x : S), evalOp M π V x = V x
  2. Compare them at one state `s`, and unfold `tdStep`:                             R2, R3
       V s + η * (evalOp M π V s - V s) = V s ↔ evalOp M π V s = V s
  3. Simplify the left equation until it is the right one; `rw` then closes it:      R4 → R5 → R6 → R7
-/
-- BEGIN SPEC
theorem tdStep_fixed_iff {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) {η : ℝ} (hη : η ≠ 0)
    (V : S → ℝ) : tdStep M π η V = V ↔ evalOp M π V = V :=
-- END SPEC
  by
    rw [funext_iff, funext_iff]
    refine forall_congr' fun s => ?_
    simp only [tdStep]
    rw [add_eq_left, mul_eq_zero, or_iff_right hη, sub_eq_zero]

/- SKELETON · tdStep_norm_sub_le
  1. Split the difference into an old part and a Bellman part, as functions:
       hsplit : tdStep M π η V - tdStep M π η W
                  = (1 - η) • (V - W) + η • (evalOp M π V - evalOp M π W)
                                                            proof: R8, then R3 with R9, R10, then R11
  2. Get the given bound:  hT := evalOp_norm_sub_le M π V W
  3. A chain of four links:                                                          R12
       ‖tdStep M π η V - tdStep M π η W‖
         ≤ ‖(1 - η) • (V - W)‖ + ‖η • (evalOp M π V - evalOp M π W)‖                rw [hsplit], R13
       … = (1 - η) * ‖V - W‖ + η * ‖evalOp M π V - evalOp M π W‖                    R14 (twice), R15 (twice)
             `0 ≤ 1 - η` is `sub_nonneg.mpr hη1`, `0 ≤ η` is `hη0.le`                R16
       … ≤ (1 - η) * ‖V - W‖ + η * (M.γ * ‖V - W‖)                                  R17 with hT
       … = (1 - η * (1 - M.γ)) * ‖V - W‖                                            R11
-/
-- BEGIN SPEC
theorem tdStep_norm_sub_le {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) (V W : S → ℝ) :
    ‖tdStep M π η V - tdStep M π η W‖ ≤ (1 - η * (1 - M.γ)) * ‖V - W‖ :=
-- END SPEC
  by
    have hsplit : tdStep M π η V - tdStep M π η W
        = (1 - η) • (V - W) + η • (evalOp M π V - evalOp M π W) := by
      ext s
      simp only [tdStep, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hT := evalOp_norm_sub_le M π V W
    calc ‖tdStep M π η V - tdStep M π η W‖
        ≤ ‖(1 - η) • (V - W)‖ + ‖η • (evalOp M π V - evalOp M π W)‖ := by
          rw [hsplit]
          exact norm_add_le _ _
      _ = (1 - η) * ‖V - W‖ + η * ‖evalOp M π V - evalOp M π W‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hη1),
            Real.norm_of_nonneg hη0.le]
      _ ≤ (1 - η) * ‖V - W‖ + η * (M.γ * ‖V - W‖) := by gcongr
      _ = (1 - η * (1 - M.γ)) * ‖V - W‖ := by ring

/- SKELETON · tdStep_tendsto
  1. The factor is a nonnegative real below 1. Prove the two facts:
       hpos : 0 < η * (1 - M.γ)                                                      R18
       hK : 0 ≤ 1 - η * (1 - M.γ)          from `mul_nonneg hη0.le M.γ_nonneg`       R19
  2. Package the factor with `hK`, and prove the contraction:
       hc : ContractingWith (⟨1 - η * (1 - M.γ), hK⟩ : NNReal) (tdStep M π η)        R20
         first half:   1 - η * (1 - M.γ) < 1                                         R21, linarith
         second half:  one inequality between norms, for arbitrary `V` and `W`       R22, R23 (twice)
                       it is `tdStep_norm_sub_le`; `exact` sees through the package  R24
                       (R23 only makes the goal readable: `exact` sees through `dist` too)
  3. `Vπ` is a fixed point of `tdStep` too, by `tdStep_fixed_iff`:
       hfix : tdStep M π η Vπ = Vπ                                                   R25, R26
  4. So `Vπ` is THE fixed point of `hc`; rewrite the limit with that:                R27
       Tendsto (fun k => (tdStep M π η)^[k] V0) atTop (𝓝 (ContractingWith.fixedPoint (tdStep M π η) hc))
  5. Banach's theorem says the iterates converge to it:                              R28
-/
-- BEGIN SPEC
theorem tdStep_tendsto {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) {Vπ : S → ℝ} (hVπ : evalOp M π Vπ = Vπ) (V0 : S → ℝ) :
    Tendsto (fun k => (tdStep M π η)^[k] V0) atTop (𝓝 Vπ) :=
-- END SPEC
  by
    have hpos : 0 < η * (1 - M.γ) := mul_pos hη0 (sub_pos.mpr M.γ_lt_one)
    have hK : 0 ≤ 1 - η * (1 - M.γ) := by linarith [mul_nonneg hη0.le M.γ_nonneg]
    have hc : ContractingWith (⟨1 - η * (1 - M.γ), hK⟩ : NNReal) (tdStep M π η) := by
      refine ⟨?_, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
      · change 1 - η * (1 - M.γ) < 1
        linarith
      · rw [dist_eq_norm, dist_eq_norm]
        exact tdStep_norm_sub_le M π hη0 hη1 V W
    have hfix : tdStep M π η Vπ = Vπ := (tdStep_fixed_iff M π hη0.ne' Vπ).mpr hVπ
    rw [hc.fixedPoint_unique hfix]
    exact hc.tendsto_iterate_fixedPoint V0

end M385

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `tdStep` is a weighted average: `(1 - η)` times the old `V` plus `η` times `T V`. Two old parts are
    `‖V - W‖` apart, two Bellman parts at most `γ * ‖V - W‖`. The weighted total is `(1 - η) + η * γ`, which is
    `1 - η * (1 - γ) < 1`. A contraction has one fixed point, and its iterates converge to it.
H2. Fixed points: R1 twice, R2, R3, then R4–R7 in one `rw`. Norm bound: prove `hsplit` state by state (R8), then
    the `calc` (R12) by R13, R14 with R15, R17, R11. Convergence: build `hc` (R20) from the norm bound, get
    `hfix` from the first theorem with `hη0.ne'` (R25, R26), then R27 and R28.
H3. Fixed points: `rw [add_eq_left, mul_eq_zero, or_iff_right hη, sub_eq_zero]`.
    `hsplit`: `ext s`, `simp only [tdStep, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]`, `ring`.
    Second link: `rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hη1), Real.norm_of_nonneg hη0.le]`.
    `hc`: `refine ⟨?_, LipschitzWith.of_dist_le_mul fun V W => ?_⟩`, then `change 1 - η * (1 - M.γ) < 1`, and
    `rw [dist_eq_norm, dist_eq_norm]` in the second goal.
    The limit: `rw [hc.fixedPoint_unique hfix]`, then `exact hc.tendsto_iterate_fixedPoint V0`.
-/
