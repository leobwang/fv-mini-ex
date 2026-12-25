/- H209 | Roll's estimator: the full autocovariance structure | 1-1.5 h | ProbabilityTheory covariance, variance, MemLp, IndepFun, bilinearity, split_ifs, index arithmetic, Real.sqrt, mathlib
GOAL
  In Roll's bid-ask bounce model (MODEL block below: trade signs `q t` (variance 1; ±1 with
  equal chance is the example, but the values are not fixed), price shocks `u t` with variance `σ²`,
  spread `s`, price change `dp t = u (t+1) + (s/2)·(q (t+1) - q t)`), prove: (1) `cov[dp t, dp (t+1)] = -s²/4`; (2) `cov[dp t, dp (t+k)] = 0` for `k ≥ 2`;
  (3) `Var[dp t] = σ² + s²/2`; (4) `s = 2·√(-cov[dp t, dp (t+1)])` when `s ≥ 0`; (5) the lag-1
  autocorrelation `cov / Var` lies in `[-1/2, 0]`. (If `Var[dp t] = 0`, there is no autocorrelation, and Lean's
  `0 / 0 = 0` satisfies (5).)

GUIDE
  Entries R1–R25: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open MeasureTheory ProbabilityTheory

namespace H209

/- MODEL: Roll (1984), the bid-ask bounce on top of a random-walk efficient price.
  · Prices are real numbers in price units (the continuous version of the topic's ticks); `s` is
    the quoted spread, the ask minus the bid. Nothing is rounded.
  · The efficient (fundamental) mid `m` is a random walk: `m (t+1) = m t + u (t+1)`. Trade `t`
    prints at `p t = m t + (s/2) · q t`: at the ask `m t + s/2` when `q t = +1` (buyer-initiated,
    the sign convention of the topic: positive = a buy), at the bid `m t - s/2` when `q t = -1`.
  · `dp t = p (t+1) - p t = u (t+1) + (s/2) • (q (t+1) - q t)` is the price change from trade `t`
    to trade `t+1`. Time is the trade index `t : ℕ`; no wall clock.
  · Random variables are functions `Ω → ℝ`, added and scaled pointwise (`+`, `-`, `•` on functions:
    the "Pi form" the covariance lemmas match).
  · Probability: a general Mathlib probability space `(Ω, μ)` with `IsProbabilityMeasure μ` (not
    E181's finite uniform model). Everything `RollModel` assumes is written in it: every `q i`,
    `u i` is square-integrable (`MemLp _ 2 μ`), `Var[q i] = 1` (true for ±1 signs with mean 0),
    `Var[u i] = σ²`, and pairwise independence of distinct variables.
    No hidden iid assumption: means and distributions are otherwise free.
  · (1)–(3) and (5) hold for every real `s`; (4) needs `0 ≤ s`. Nothing here says anyone profits:
    the theorems are identities and a bound.
-/

-- BEGIN SPEC
/-- The hypotheses of Roll's model: square-integrable signs and shocks, their variances, and
independence of every pair of distinct variables. -/
structure RollModel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (q u : ℕ → Ω → ℝ) (σ : ℝ) :
    Prop where
  memLp_q : ∀ i, MemLp (q i) 2 μ
  memLp_u : ∀ i, MemLp (u i) 2 μ
  var_q : ∀ i, Var[q i; μ] = 1
  var_u : ∀ i, Var[u i; μ] = σ ^ 2
  indep_qu : ∀ i j, q i ⟂ᵢ[μ] u j
  indep_qq : ∀ i j, i ≠ j → q i ⟂ᵢ[μ] q j
  indep_uu : ∀ i j, i ≠ j → u i ⟂ᵢ[μ] u j

/-- The observed price change from trade `t` to trade `t + 1`. -/
noncomputable def dp {Ω : Type*} (s : ℝ) (q u : ℕ → Ω → ℝ) (t : ℕ) : Ω → ℝ :=
  u (t + 1) + (s / 2) • (q (t + 1) - q t)
-- END SPEC

/- SKELETON · memLp_dp   (replace `sorry` with `by`, then these steps)
  (milestone 1; used by milestone 5 as `hZ` and by `roll_variance` for `AEMeasurable`)
  1. Unfold `dp`:                                                                     R6
     Checkpoint: the goal is then `MemLp (u (t + 1) + (s / 2) • (q (t + 1) - q t)) 2 μ`.
  2. Peel the operations from the outside in: `+`, then `•`, then `-`:                R2, R4, R3
  3. Each leaf is a field of `hm` (`hm.memLp_u _`, `hm.memLp_q _`):                    R1
-/
-- MILESTONE (optional: change or delete)
theorem memLp_dp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q u : ℕ → Ω → ℝ} {σ : ℝ} (hm : RollModel μ q u σ) (s : ℝ) (t : ℕ) :
    MemLp (dp s q u t) 2 μ :=
  by
    rw [dp]
    apply MemLp.add (hm.memLp_u _)
    apply MemLp.const_smul
    exact (hm.memLp_q _).sub (hm.memLp_q _)

/- SKELETON · cov_dp_left   (replace `sorry` with `by`, then these steps)
  (milestone 2: expand the LEFT argument; used four times by milestone 5)
  1. The bounce term is square-integrable:                                       R2–R4, R1
       hd : MemLp ((s / 2) • (q (i + 1) - q i)) 2 μ
  2. Unfold `dp`, then split the sum, pull out the scalar, split the difference:
     give R7 and R9 their three `MemLp` facts explicitly (fields of `hm`, `hd`, `hZ`):  R6, R7, R8, R9
     Checkpoint: before R9 the goal is
       `cov[u (i + 1), Z; μ] + s / 2 * cov[q (i + 1) - q i, Z; μ] = …`; R9 closes it.
-/
-- MILESTONE (optional: change or delete)
theorem cov_dp_left {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q u : ℕ → Ω → ℝ} {σ : ℝ} (hm : RollModel μ q u σ) (s : ℝ) (i : ℕ) {Z : Ω → ℝ}
    (hZ : MemLp Z 2 μ) :
    cov[dp s q u i, Z; μ] =
      cov[u (i + 1), Z; μ] + s / 2 * (cov[q (i + 1), Z; μ] - cov[q i, Z; μ]) :=
  by
    have hd : MemLp ((s / 2) • (q (i + 1) - q i)) 2 μ :=
      ((hm.memLp_q _).sub (hm.memLp_q _)).const_smul _
    -- WHY: give each bilinearity lemma its `MemLp` facts; a bare `rw [covariance_add_left]` leaves
    -- three `MemLp` side goals behind, which `fun_prop` and `simp` do not prove.
    rw [dp, covariance_add_left (hm.memLp_u _) hd hZ, covariance_smul_left]
    rw [covariance_sub_left (hm.memLp_q _) (hm.memLp_q _) hZ]

/- SKELETON · cov_q_q   (replace `sorry` with `by`, then these steps)
  (milestone 3: the covariance table of the signs)
  1. Split on the `if`:                                                              R13
  2. Case `h : i = j`: eliminate `j`:                                                 R14
     Checkpoint: the goal is then `cov[q i, q i; μ] = 1`.
     covariance with itself is the variance, then the field `hm.var_q`:     R11 (with R5), R1
  3. Case `h : ¬i = j`: independence gives 0 (field `hm.indep_qq i j h`):            R12, R1
-/
-- MILESTONE (optional: change or delete)
theorem cov_q_q {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q u : ℕ → Ω → ℝ} {σ : ℝ} (hm : RollModel μ q u σ) (i j : ℕ) :
    cov[q i, q j; μ] = if i = j then 1 else 0 :=
  by
    split_ifs with h
    · subst h
      rw [covariance_self (hm.memLp_q i).aemeasurable, hm.var_q]
    · exact (hm.indep_qq i j h).covariance_eq_zero (hm.memLp_q i) (hm.memLp_q j)

/- SKELETON · cov_u_u   (replace `sorry` with `by`, then these steps)
  (milestone 4: the covariance table of the shocks; the same three steps as milestone 3)
  1. Split on the `if`:                                                              R13
  2. Case `i = j`: R14, then R11 (with R5) and the field `hm.var_u`:                R14, R11, R1
     Checkpoint: after R14 the goal is `cov[u i, u i; μ] = σ ^ 2`.
  3. Case `¬i = j`: the field `hm.indep_uu i j h`:                                   R12, R1
-/
-- MILESTONE (optional: change or delete)
theorem cov_u_u {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q u : ℕ → Ω → ℝ} {σ : ℝ} (hm : RollModel μ q u σ) (i j : ℕ) :
    cov[u i, u j; μ] = if i = j then σ ^ 2 else 0 :=
  by
    split_ifs with h
    · subst h
      rw [covariance_self (hm.memLp_u i).aemeasurable, hm.var_u]
    · exact (hm.indep_uu i j h).covariance_eq_zero (hm.memLp_u i) (hm.memLp_u j)

/- SKELETON · cov_dp   (replace `sorry` with `by`, then these steps)
  (milestone 5: the whole autocovariance function in one formula; (1)–(3) are read off it)
  Prove milestones 1–4 first.
  1. The cross terms vanish (sign and shock are independent, in either order):
       hqu : ∀ a b, cov[q a, u b; μ] = 0                                           R12, R1
       huq : ∀ a b, cov[u a, q b; μ] = 0                                     R10, then hqu
  2. Expand the left `dp` with milestone 2 at `Z := dp s q u j` (milestone 1 for `hZ`).
  3. Turn the three new covariances around, one at a time, naming the first
     argument (`u (i + 1)`, `q (i + 1)`, `q i`); expand each with milestone 2:     R10, milestone 2
     Checkpoint: nine covariances of single variables `u _`, `q _` remain, e.g. the goal
       starts `cov[u (j + 1), u (i + 1); μ] + s / 2 * (cov[q (j + 1), u (i + 1); μ] - …`.
  4. Replace all nine at once with milestones 3, 4, `hqu`, `huq`:                     R16
     Checkpoint: the goal is then an equation of `if`s on index tests (`j + 1 = i + 1`,
       `j = i + 1`, `j + 1 = i`, `j = i`, …), with no `cov[…]` left.
  5. Split every `if`; impossible index combinations go to `omega`, the rest to `ring`:  R13, R18, R17
-/
-- MILESTONE (optional: change or delete)
theorem cov_dp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q u : ℕ → Ω → ℝ} {σ : ℝ} (hm : RollModel μ q u σ) (s : ℝ) (i j : ℕ) :
    cov[dp s q u i, dp s q u j; μ] =
      (if i = j then σ ^ 2 + s ^ 2 / 2 else 0) -
        (if i + 1 = j ∨ j + 1 = i then s ^ 2 / 4 else 0) :=
  by
    have hqu : ∀ a b, cov[q a, u b; μ] = 0 := fun a b =>
      (hm.indep_qu a b).covariance_eq_zero (hm.memLp_q a) (hm.memLp_u b)
    have huq : ∀ a b, cov[u a, q b; μ] = 0 := fun a b => by
      rw [covariance_comm, hqu]
    rw [cov_dp_left hm s i (memLp_dp hm s j)]
    -- WHY: milestone 2 expands only the LEFT argument. `covariance_comm (u (i + 1))` names the
    -- covariance to turn around, so the other two are left alone until their own rewrite.
    rw [covariance_comm (u (i + 1)), covariance_comm (q (i + 1)), covariance_comm (q i),
      cov_dp_left hm s j (hm.memLp_u _), cov_dp_left hm s j (hm.memLp_q _),
      cov_dp_left hm s j (hm.memLp_q _)]
    simp only [cov_u_u hm, cov_q_q hm, hqu, huq]
    -- WHY: in a branch whose index tests contradict (`j + 1 = i + 1` and `¬i = j`) the real goal
    -- can be false (`σ ^ 2 + … = 0`), so `ring` fails; `omega` closes it from the hypotheses alone.
    split_ifs <;> first | omega | ring

/- SKELETON · roll_lag_one   (replace `sorry` with `by`, then these steps)
  1. Rewrite with milestone 5.
  2. Pick the branches: `t = t + 1` is false, `t + 1 = t + 1 ∨ …` is true:   R15 with (by omega)
     Checkpoint: the goal is then `0 - s ^ 2 / 4 = -s ^ 2 / 4`, with no `if` left.
  3. Finish:                                                                       ring
-/
-- BEGIN SPEC
theorem roll_lag_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q u : ℕ → Ω → ℝ} {σ : ℝ} (hm : RollModel μ q u σ) (s : ℝ) (t : ℕ) :
    cov[dp s q u t, dp s q u (t + 1); μ] = -s ^ 2 / 4 :=
-- END SPEC
  by
    rw [cov_dp hm, if_neg (by omega), if_pos (by omega)]
    ring

/- SKELETON · roll_lag_far   (replace `sorry` with `by`, then these steps)
  1. Rewrite with milestone 5.
  2. Both conditions are false because `2 ≤ k`:                         R15 with (by omega), twice
     Checkpoint: the goal is then `0 - 0 = 0`.
  3. Finish:                                                                       ring
-/
-- BEGIN SPEC
theorem roll_lag_far {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q u : ℕ → Ω → ℝ} {σ : ℝ} (hm : RollModel μ q u σ) (s : ℝ) (t k : ℕ) (hk : 2 ≤ k) :
    cov[dp s q u t, dp s q u (t + k); μ] = 0 :=
-- END SPEC
  by
    rw [cov_dp hm, if_neg (by omega), if_neg (by omega)]
    ring

/- SKELETON · roll_variance   (replace `sorry` with `by`, then these steps)
  1. Turn the variance into `cov[dp s q u t, dp s q u t; μ]`, right to left:
     the `AEMeasurable` fact comes from milestone 1:                                R11 (←), R5
  2. Rewrite with milestone 5; pick the branches (`t = t` true, the lag-1 test false):
                                                              R15 (`if_pos rfl`, `(by omega)`)
     Checkpoint: the goal is then `σ ^ 2 + s ^ 2 / 2 - 0 = σ ^ 2 + s ^ 2 / 2`.
  3. Finish:                                                                       ring
-/
-- BEGIN SPEC
theorem roll_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q u : ℕ → Ω → ℝ} {σ : ℝ} (hm : RollModel μ q u σ) (s : ℝ) (t : ℕ) :
    Var[dp s q u t; μ] = σ ^ 2 + s ^ 2 / 2 :=
-- END SPEC
  by
    -- WHY: there is no variance version of the expansion here; reuse milestone 5 at `i = j = t`.
    rw [← covariance_self (memLp_dp hm s t).aemeasurable]
    rw [cov_dp hm, if_pos rfl, if_neg (by omega)]
    ring

/- SKELETON · roll_estimator   (replace `sorry` with `by`, then these steps)
  Uses roll_lag_one.
  1. A perfect square under the root:
       h : -(-s ^ 2 / 4) = (s / 2) ^ 2                                               ring
  2. Rewrite with roll_lag_one, then `h`, then take the root; its side condition
     `0 ≤ s / 2` follows from `hs`:                                                R19, R20
     Checkpoint: the goal is then `s = 2 * (s / 2)`.
  3. Finish:                                                                       ring
-/
-- BEGIN SPEC
theorem roll_estimator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q u : ℕ → Ω → ℝ} {σ : ℝ} (hm : RollModel μ q u σ) (s : ℝ) (t : ℕ) (hs : 0 ≤ s) :
    s = 2 * Real.sqrt (-cov[dp s q u t, dp s q u (t + 1); μ]) :=
-- END SPEC
  by
    have h : -(-s ^ 2 / 4) = (s / 2) ^ 2 := by ring
    rw [roll_lag_one hm, h, Real.sqrt_sq (by positivity)]
    ring

/- SKELETON · roll_autocorrelation   (replace `sorry` with `by`, then these steps)
  Uses roll_lag_one and roll_variance.
  1. Rewrite with both:
     Checkpoint: the goal is then
       `-1 / 2 ≤ -s ^ 2 / 4 / (σ ^ 2 + s ^ 2 / 2) ∧ -s ^ 2 / 4 / (σ ^ 2 + s ^ 2 / 2) ≤ 0`.
  2. hD : 0 ≤ σ ^ 2 + s ^ 2 / 2                                                      R20
  3. Split the `∧`; the upper bound is R24 (numerator by R25 with `sq_nonneg s`, then `hD`).
  4. Lower bound: the denominator is `0` or positive:                                 R21
       `0 = …`: substitute it (rw [← h]), divide by zero, numbers:              R22, norm_num
       `0 < …`: clear the denominator, then R25 with the hint `sq_nonneg σ`:        R23, R25
-/
-- BEGIN SPEC
theorem roll_autocorrelation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q u : ℕ → Ω → ℝ} {σ : ℝ} (hm : RollModel μ q u σ) (s : ℝ) (t : ℕ) :
    -1 / 2 ≤ cov[dp s q u t, dp s q u (t + 1); μ] / Var[dp s q u t; μ] ∧
      cov[dp s q u t, dp s q u (t + 1); μ] / Var[dp s q u t; μ] ≤ 0 :=
-- END SPEC
  by
    rw [roll_lag_one hm, roll_variance hm]
    have hD : 0 ≤ σ ^ 2 + s ^ 2 / 2 := by positivity
    refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg s]) hD⟩
    -- WHY: `σ = s = 0` makes the denominator 0, and Lean's `x / 0 = 0` lands inside [-1/2, 0].
    rcases hD.eq_or_lt with h | h
    · rw [← h, div_zero]
      norm_num
    · rw [le_div_iff₀ h]
      nlinarith [sq_nonneg σ]

end H209

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything is bilinearity plus a covariance table. Expand `cov[dp i, dp j]` into the nine
    covariances of single variables; each is `Var` (same variable), `0` (independent), or a cross
    term `cov[q _, u _] = 0`. Do it once for general `i j` (milestone 5) and read off (1)–(3) by
    index arithmetic. (4) and (5) are algebra on (1) and (3); in (5) the denominator can be `0`.
H2. Bilinearity: `covariance_add_left`, `covariance_smul_left`, `covariance_sub_left` (R7–R9), each
    with its `MemLp` facts given explicitly; the right argument via `covariance_comm` (R10). Table:
    `split_ifs`, `subst`, `covariance_self` (R11), `IndepFun.covariance_eq_zero` (R12). Indices:
    `if_pos`/`if_neg` with `(by omega)` (R15), or `split_ifs <;> first | omega | ring` (R18).
    (4): `Real.sqrt_sq` (R19). (5): `rcases hD.eq_or_lt`, `div_zero`, `le_div_iff₀` (R21–R23).
H3. Milestone 2: `rw [dp, covariance_add_left (hm.memLp_u _) hd hZ, covariance_smul_left,
    covariance_sub_left (hm.memLp_q _) (hm.memLp_q _) hZ]`.
    Milestone 5: `rw [cov_dp_left hm s i (memLp_dp hm s j), covariance_comm (u (i + 1)),
    covariance_comm (q (i + 1)), covariance_comm (q i), cov_dp_left hm s j (hm.memLp_u _),
    cov_dp_left hm s j (hm.memLp_q _), cov_dp_left hm s j (hm.memLp_q _)]`, then
    `simp only [cov_u_u hm, cov_q_q hm, hqu, huq]` and `split_ifs <;> first | omega | ring`.
    (3): `rw [← covariance_self (memLp_dp hm s t).aemeasurable, cov_dp hm, if_pos rfl,
    if_neg (by omega)]; ring`.
-/
