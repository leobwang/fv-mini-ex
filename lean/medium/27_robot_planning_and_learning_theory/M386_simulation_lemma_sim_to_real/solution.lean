/- M386 | The simulation lemma and sim-to-real transfer | 20 min | MDP, simulator model error, sup norm, abs_sum_le_sum_abs, calc, le_div_iff₀, mathlib
GOAL
  A finite Markov decision process `M` has states `S`, actions `A`, transition probabilities `M.P s a s'`,
  rewards `M.R s a` and a discount `M.γ` with `0 ≤ γ < 1`. A policy `π : S → A` picks an action in each state.
  Its value is the `V : S → ℝ` with `V s = R s (π s) + γ * ∑ s', P s (π s) s' * V s'` for every `s`, written
  `evalOp M π V = V`. `M` is the real robot. `M'` is a simulator with the same rewards and discount, whose
  probabilities are off by at most `ε` in total for each `s` and `a`: `∑ s', |P s a s' - P' s a s'| ≤ ε`.
  Prove, with `‖V‖ = max over s of |V s|`:
  (a) the real value `V` and the simulated value `V'` of one policy differ by at most `γ * ε * ‖V‖ / (1 - γ)`;
  (b) if `π'` is the best policy in the simulator, then in reality any policy `π` beats it by at most
      `γ * ε * (‖V^π‖ + ‖V^π'‖) / (1 - γ)`, where `V^π` is the real value of `π` (`Vr π` in the theorem; `Vs π`
      is the simulated one).

GUIDE
  Entries R1–R23: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M386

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
-- END SPEC

/- SKELETON · simulation_lemma
  1. First prove a bound with the unknown `‖V - V'‖` on both sides (`have h : … := by`):
       h : ‖V - V'‖ ≤ M.γ * (ε * ‖V‖ + ‖V - V'‖)
     Steps 2–7 prove `h`; step 8 uses it.
  2. Sup norm → one state `s`:                                                       R1
       0 ≤ the bound:  mul_nonneg M.γ_nonneg (add_nonneg (mul_nonneg hε (norm_nonneg _)) (norm_nonneg _))
  3. Both value equations at `s`, unfolded, both with the real `M.R` and `M.γ`:      R2
       hVat  : V s  = M.R s (π s) + M.γ * ∑ s', M.P s (π s) s' * V s'
       hVat' : V' s = M.R s (π s) + M.γ * ∑ s', M'.P s (π s) s' * V' s'       first rw [hR, hγ], then R2
  4. The difference is a model error plus a value error (the rewards cancel):
       hdiff : (V - V') s = M.γ * (∑ s', (M.P s (π s) s' - M'.P s (π s) s') * V s'
                                    + ∑ s', M'.P s (π s) s' * (V - V') s')
       proof: R3, rw [hVat, hVat'], then R3 and R4 in one `simp only`, then R5
  5. The model error, a chain of three links:                                        R6
       hmodel : |∑ s', (M.P s (π s) s' - M'.P s (π s) s') * V s'| ≤ ε * ‖V‖
         |∑ …| ≤ ∑ |…|                                                               R7
         ∑ |…| ≤ ∑ s', |M.P s (π s) s' - M'.P s (π s) s'| * ‖V‖                      R8, then R9, R10, R12
         … ≤ ε * ‖V‖                              (`hP s (π s)`)                     R13, R11
  6. The value error, a chain of three links:                                        R6
       hvalue : |∑ s', M'.P s (π s) s' * (V - V') s'| ≤ ‖V - V'‖
         |∑ …| ≤ ∑ |…|                                                               R7
         ∑ |…| ≤ ∑ s', M'.P s (π s) s' * ‖V - V'‖                                    R8, then R9, R10, R12
         … = ‖V - V'‖                             (`M'.P_sum`)                       R13, one_mul
  7. Put them together: norm → absolute value, rw [hdiff], take `M.γ` out, cancel it: R14, R9, R10
       left: |∑ … + ∑ …| ≤ ε * ‖V‖ + ‖V - V'‖                                        R15, R16
  8. Back at the theorem, clear the denominator and solve for `‖V - V'‖` with `h`:   R17, R18, R19
       left before R19: ‖V - V'‖ * (1 - M.γ) ≤ M.γ * ε * ‖V‖
-/
-- BEGIN SPEC
theorem simulation_lemma {S A : Type} [Fintype S] (M M' : MDP S A) (π : S → A) {ε : ℝ}
    (hε : 0 ≤ ε) (hR : M.R = M'.R) (hγ : M.γ = M'.γ)
    (hP : ∀ s a, ∑ s', |M.P s a s' - M'.P s a s'| ≤ ε)
    {V V' : S → ℝ} (hV : evalOp M π V = V) (hV' : evalOp M' π V' = V') :
    ‖V - V'‖ ≤ M.γ * ε * ‖V‖ / (1 - M.γ) :=
-- END SPEC
  by
    have h : ‖V - V'‖ ≤ M.γ * (ε * ‖V‖ + ‖V - V'‖) := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg M.γ_nonneg
        (add_nonneg (mul_nonneg hε (norm_nonneg _)) (norm_nonneg _)))]
      intro s
      have hVat : V s = M.R s (π s) + M.γ * ∑ s', M.P s (π s) s' * V s' := (congrFun hV s).symm
      have hVat' : V' s = M.R s (π s) + M.γ * ∑ s', M'.P s (π s) s' * V' s' := by
        rw [hR, hγ]
        exact (congrFun hV' s).symm
      have hdiff : (V - V') s = M.γ * (∑ s', (M.P s (π s) s' - M'.P s (π s) s') * V s'
          + ∑ s', M'.P s (π s) s' * (V - V') s') := by
        rw [Pi.sub_apply, hVat, hVat']
        simp only [Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
        ring
      have hmodel : |∑ s', (M.P s (π s) s' - M'.P s (π s) s') * V s'| ≤ ε * ‖V‖ := by
        calc |∑ s', (M.P s (π s) s' - M'.P s (π s) s') * V s'|
            ≤ ∑ s', |(M.P s (π s) s' - M'.P s (π s) s') * V s'| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s', |M.P s (π s) s' - M'.P s (π s) s'| * ‖V‖ := by
              refine Finset.sum_le_sum fun s' _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (norm_le_pi_norm V s') (abs_nonneg _)
          _ ≤ ε * ‖V‖ := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right (hP s (π s)) (norm_nonneg _)
      have hvalue : |∑ s', M'.P s (π s) s' * (V - V') s'| ≤ ‖V - V'‖ := by
        calc |∑ s', M'.P s (π s) s' * (V - V') s'|
            ≤ ∑ s', |M'.P s (π s) s' * (V - V') s'| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s', M'.P s (π s) s' * ‖V - V'‖ := by
              refine Finset.sum_le_sum fun s' _ => ?_
              rw [abs_mul, abs_of_nonneg (M'.P_nonneg _ _ _)]
              exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (V - V') s') (M'.P_nonneg _ _ _)
          _ = ‖V - V'‖ := by rw [← Finset.sum_mul, M'.P_sum, one_mul]
      rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_nonneg M.γ_nonneg]
      refine mul_le_mul_of_nonneg_left ?_ M.γ_nonneg
      exact (abs_add_le _ _).trans (add_le_add hmodel hvalue)
    rw [le_div_iff₀ (sub_pos.mpr M.γ_lt_one)]
    linarith

/- SKELETON · sim_to_real
  Go from `Vr π` to `Vr π'` through the simulator. Three differences add up to `Vr π s - Vr π' s`:
    (Vr π s - Vs π s) + (Vs π s - Vs π' s) + (Vs π' s - Vr π' s)
  1. The first and the last are part (a) at one state, for any policy `ρ`:
       gap : ∀ ρ, |Vr ρ s - Vs ρ s| ≤ M.γ * ε * ‖Vr ρ‖ / (1 - M.γ)                   intro, R12, R20
  2. Open the absolute values of `gap π` and `gap π'`:                               R21
  3. The middle one is `≤ 0`, because `π'` is optimal in the simulator:              R22
       h3 : Vs π s ≤ Vs π' s
  4. Split the fraction on the right into two, then add everything up:               R23, R19
-/
-- BEGIN SPEC
theorem sim_to_real {S A : Type} [Fintype S] (M M' : MDP S A) {ε : ℝ}
    (hε : 0 ≤ ε) (hR : M.R = M'.R) (hγ : M.γ = M'.γ)
    (hP : ∀ s a, ∑ s', |M.P s a s' - M'.P s a s'| ≤ ε)
    {Vr Vs : (S → A) → S → ℝ} (hVr : ∀ π, evalOp M π (Vr π) = Vr π)
    (hVs : ∀ π, evalOp M' π (Vs π) = Vs π) {π' : S → A} (hopt : ∀ π, Vs π ≤ Vs π')
    (π : S → A) (s : S) :
    Vr π s - Vr π' s ≤ M.γ * ε * (‖Vr π‖ + ‖Vr π'‖) / (1 - M.γ) :=
-- END SPEC
  by
    have gap : ∀ ρ, |Vr ρ s - Vs ρ s| ≤ M.γ * ε * ‖Vr ρ‖ / (1 - M.γ) := fun ρ =>
      (norm_le_pi_norm (Vr ρ - Vs ρ) s).trans (simulation_lemma M M' ρ hε hR hγ hP (hVr ρ) (hVs ρ))
    have h1 := abs_le.mp (gap π)
    have h2 := abs_le.mp (gap π')
    have h3 : Vs π s ≤ Vs π' s := hopt π s
    rw [mul_add, add_div]
    linarith

end M386

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (a) Write `P * V` for the function `s ↦ ∑ s', M.P s (π s) s' * V s'`, the expected next value, and `P'` for
    the simulator's probabilities. `V` and `V'` satisfy almost the same equation. Subtract the two at a state
    `s`: the rewards cancel, and `P * V - P' * V' = (P - P') * V + P' * (V - V')`. The first part is small
    because the simulator is accurate, the second is an average of `V - V'`. (b) `π'` wins in the simulator, and each policy's
    simulated value is close to its real value.
H2. (a) `hVat` is `(congrFun hV s).symm` (R2). Prove `hdiff` with
    `simp only [Pi.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]` and `ring` (R4, R5). Bound the two
    sums separately with R7, R8, R13, add the bounds (R15, R16), and solve for `‖V - V'‖` (R17, R19).
    (b) Use `simulation_lemma` twice, for `π` and for `π'` (R12, R20); then R21, R22, R23.
H3. Middle link of `hmodel`: `refine Finset.sum_le_sum fun s' _ => ?_`, `rw [abs_mul]`, then
    `exact mul_le_mul_of_nonneg_left (norm_le_pi_norm V s') (abs_nonneg _)`. Its last link:
    `rw [← Finset.sum_mul]`, then `exact mul_le_mul_of_nonneg_right (hP s (π s)) (norm_nonneg _)`.
    After `h`: `rw [le_div_iff₀ (sub_pos.mpr M.γ_lt_one)]; linarith`.
    `gap ρ`: `(norm_le_pi_norm (Vr ρ - Vs ρ) s).trans (simulation_lemma M M' ρ hε hR hγ hP (hVr ρ) (hVs ρ))`.
    The end of (b): `rw [mul_add, add_div]; linarith`, with `abs_le.mp (gap π)` and `abs_le.mp (gap π')`
    in the context.
-/
