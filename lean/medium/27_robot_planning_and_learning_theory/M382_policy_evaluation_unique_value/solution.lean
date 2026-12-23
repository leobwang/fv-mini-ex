/- M382 | Policy evaluation is a γ-contraction with a unique value | 15-20 min | MDP, Bellman operator, ContractingWith, sup norm, fixed point, mathlib
GOAL
  A finite Markov decision process `M` has states `S`, actions `A`, transition probabilities `M.P s a s'`,
  rewards `M.R s a` and a discount `M.γ` with `0 ≤ γ < 1`. A policy `π : S → A` picks an action in each state.
  Its evaluation operator maps `V : S → ℝ` to `(T V) s = R s (π s) + γ * ∑ s', P s (π s) s' * V s'`.
  Prove, with `‖V‖ = max over s of |V s|`: `T` shrinks distances by the factor `γ`; exactly one `V` satisfies
  `T V = V` (the value of `π`); and if `0 ≤ Rmax` and every reward has `|R s a| ≤ Rmax`, then this `V` has
  `‖V‖ ≤ Rmax / (1 - γ)`.

GUIDE
  Entries R1–R25: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M382

-- BEGIN SPEC
/-- A finite Markov decision process: states `S`, actions `A`. -/
structure MDP (S A : Type) [Fintype S] where
  P : S → A → S → ℝ
  R : S → A → ℝ
  γ : ℝ
  P_nonneg : ∀ s a s', 0 ≤ P s a s'
  P_sum : ∀ s a, ∑ s', P s a s' = 1
  γ_nonneg : 0 ≤ γ
  γ_lt_one : γ < 1

/-- One-step lookahead: reward now plus the discounted expected value of the next state. -/
def qval {S A : Type} [Fintype S] (M : MDP S A) (V : S → ℝ) (s : S) (a : A) : ℝ :=
  M.R s a + M.γ * ∑ s', M.P s a s' * V s'

/-- Bellman evaluation operator of the deterministic policy `π`. -/
def evalOp {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) (V : S → ℝ) : S → ℝ :=
  fun s => qval M V s (π s)

/-- The discount as a nonnegative real, the type `ContractingWith` expects. -/
def γNN {S A : Type} [Fintype S] (M : MDP S A) : NNReal := ⟨M.γ, M.γ_nonneg⟩
-- END SPEC

/- SKELETON · evalOp_contracting
  1. Split the contraction; `M.γ_lt_one` proves the first half:                      R1
  2. Second half → one inequality between norms, for arbitrary `V` and `W`:          R2, R3 (twice)
     Show the constant as `M.γ`, not `↑(γNN M)`:                                     R4
  3. Sup norm → one state `s`:                                                       R5
  4. Prove what the difference is at `s` (the rewards cancel), then rewrite with it:
       hdiff : (evalOp M π V - evalOp M π W) s
                 = M.γ * ∑ s', M.P s (π s) s' * (V - W) s'       proof: unfold, R8, R9, ring
  5. Take `M.γ` out of the absolute value and cancel it:                             R7, R10, R11
       left: |∑ s', M.P s (π s) s' * (V - W) s'| ≤ ‖V - W‖
  6. A chain of three links:                                                         R12
       |∑ …| ≤ ∑ |…|                                                                 R13
       ∑ |…| ≤ ∑ s', M.P s (π s) s' * ‖V - W‖                      R14, then R10, R11, R6
       … = ‖V - W‖                  (`M.P_sum`: the probabilities add up to 1)       R15, one_mul
-/
-- BEGIN SPEC
theorem evalOp_contracting {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) :
    ContractingWith (γNN M) (evalOp M π) :=
-- END SPEC
  by
    refine ⟨M.γ_lt_one, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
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

/- SKELETON · evalOp_existsUnique
  1. Name the contraction:  hT := evalOp_contracting M π
  2. Give the fixed point `hT.fixedPoint` as the witness:                            R16
  3. It satisfies the equation:                                                      R17
  4. Any other solution `W` equals it:                                               intro, R18
-/
-- BEGIN SPEC
theorem evalOp_existsUnique {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) :
    ∃! V, evalOp M π V = V :=
-- END SPEC
  by
    have hT := evalOp_contracting M π
    refine ⟨hT.fixedPoint, ?_, ?_⟩
    · exact hT.fixedPoint_isFixedPt
    · intro W hW
      exact hT.fixedPoint_unique hW

/- SKELETON · value_norm_le
  1. Applied to the zero function, the operator leaves only rewards:
       h0 : ‖evalOp M π 0‖ ≤ Rmax                     R5, `unfold evalOp qval`, R22, then `hR s (π s)`
  2. Contraction between `V` and `0`, with `evalOp M π V` rewritten to `V`:
                                                      R19, then at h: R3 (twice), R20, rw [hV]
       h : ‖V - evalOp M π 0‖ ≤ M.γ * ‖V‖                                            R4 (`change … at h`)
  3. Triangle inequality through `evalOp M π 0`, then combine with h0 and h:         R21, R25
       h1 : ‖V‖ ≤ M.γ * ‖V‖ + Rmax
  4. Clear the denominator (it is positive by `M.γ_lt_one`) and finish:              R23, R24, R25
-/
-- BEGIN SPEC
theorem value_norm_le {S A : Type} [Fintype S] (M : MDP S A) (π : S → A) {Rmax : ℝ}
    (hRmax : 0 ≤ Rmax) (hR : ∀ s a, |M.R s a| ≤ Rmax) {V : S → ℝ} (hV : evalOp M π V = V) :
    ‖V‖ ≤ Rmax / (1 - M.γ) :=
-- END SPEC
  by
    have h0 : ‖evalOp M π 0‖ ≤ Rmax := by
      rw [pi_norm_le_iff_of_nonneg hRmax]
      intro s
      simpa [evalOp, qval] using hR s (π s)
    have h1 : ‖V‖ ≤ M.γ * ‖V‖ + Rmax := by
      have h := (evalOp_contracting M π).toLipschitzWith.dist_le_mul V 0
      rw [dist_eq_norm, dist_eq_norm, sub_zero, hV] at h
      change _ ≤ M.γ * _ at h
      have := norm_le_norm_sub_add V (evalOp M π 0)
      linarith
    rw [le_div_iff₀ (sub_pos.mpr M.γ_lt_one)]
    linarith

end M382

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. An average of the numbers `(V - W) s'` with weights that are `≥ 0` and add up to 1 is at most `‖V - W‖`
    in absolute value. `γ` times that average is the whole difference (R9). Uniqueness uses only the
    contraction. The norm bound also needs the operator at `V = 0`: unfold it there, and the sum vanishes.
H2. After R2–R5, prove `hdiff` with `simp only [evalOp, qval, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]`
    and `ring`. Uniqueness: R16 with `hT.fixedPoint`. Norm bound: compare `V` with `0` (R19), because
    `evalOp M π 0` contains only rewards; `simp` shows that only after `evalOp` and `qval` are unfolded.
H3. The middle link: `refine Finset.sum_le_sum fun s' _ => ?_`, then
    `rw [abs_mul, abs_of_nonneg (M.P_nonneg _ _ _)]`, then
    `exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (V - W) s') (M.P_nonneg _ _ _)`.
    The last link: `rw [← Finset.sum_mul, M.P_sum, one_mul]`.
    Norm bound, after `h1`: `rw [le_div_iff₀ (sub_pos.mpr M.γ_lt_one)]; linarith`.
-/
