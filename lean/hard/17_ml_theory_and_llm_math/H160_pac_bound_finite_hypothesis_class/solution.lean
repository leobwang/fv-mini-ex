/- H160 | PAC learning a finite hypothesis class | 1-1.5 h | PAC learning, Measure.pi, Measure.pi_pi, union bound, measure_biUnion_finset_le, prob_compl_eq_one_sub, ENNReal, ENNReal.ofReal, Real.one_sub_le_exp_neg, mathlib
GOAL
  `X` carries a probability measure `μ` (the data distribution). `c : X → Bool` is the target and
  `H : Finset (X → Bool)` a finite class of hypotheses, each agreement set `{x | h x = c x}` measurable;
  `H.card` is the number of hypotheses in `H`. `err μ c h = μ {x | h x ≠ c x}` is the true error of `h`,
  in `ℝ≥0∞` (the reals in [0, ∞]). A sample `S : Fin m → X` is `m` iid draws; `Pm` (shorthand here, not
  a Lean name) is its law `Measure.pi (fun _ : Fin m => μ)`. `Bad μ c H ε` is the event "some `h ∈ H`
  with `ε < err μ c h` agrees with `c` on every `S i`". Prove
  (A) `Pm (Bad μ c H ε) ≤ H.card * (1 - ε) ^ m` for every `ε : ℝ≥0∞`;
  (B) over ℝ, for any natural number `n` and reals `ε δ` with `0 < ε < 1`, `0 < δ` and
      `(log n + log (1 / δ)) / ε ≤ m`: `n * (1 - ε) ^ m ≤ δ`;
  (C) the PAC guarantee: under (B)'s conditions with `n = H.card`,
      `Pm (Bad μ c H (ofReal ε)) ≤ ofReal δ`, where `ENNReal.ofReal` maps a real into `ℝ≥0∞`.

GUIDE
  Entries R1–R35: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open MeasureTheory
open scoped ENNReal

namespace H160

-- BEGIN SPEC
noncomputable def err {X : Type*} [MeasurableSpace X] (μ : Measure X) (c h : X → Bool) : ℝ≥0∞ :=
  μ {x | h x ≠ c x}

def Bad {X : Type*} [MeasurableSpace X] {m : ℕ} (μ : Measure X) (c : X → Bool)
    (H : Finset (X → Bool)) (ε : ℝ≥0∞) : Set (Fin m → X) :=
  {S | ∃ h ∈ H, ε < err μ c h ∧ ∀ i, h (S i) = c (S i)}
-- END SPEC

-- MILESTONE (optional: change or delete)
/- SKELETON · consistent_measure
  1. The event "h agrees with c at every sample point" is a box, one factor per draw:   R1
       e : {S : Fin m → X | ∀ i, h (S i) = c (S i)} = Set.univ.pi (fun _ => {x | h x = c x})
     prove it with `ext S`, then `simp` closes it.
  2. `rw [e]`, then the box rule: the goal becomes  ∏ i, μ {x | h x = c x} = …            R2
  3. A product of a constant is a power, and `Finset.univ.card` for `Fin m` is `m`;
     the last `rw` closes the goal:                                                     R3, R4
-/
theorem consistent_measure {X : Type*} [MeasurableSpace X] {m : ℕ} (μ : Measure X)
    [IsProbabilityMeasure μ] (c h : X → Bool) :
    Measure.pi (fun _ : Fin m => μ) {S | ∀ i, h (S i) = c (S i)} = μ {x | h x = c x} ^ m := by
  have e : {S : Fin m → X | ∀ i, h (S i) = c (S i)} = Set.univ.pi (fun _ => {x | h x = c x}) := by
    ext S
    simp
  rw [e, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

-- MILESTONE (optional: change or delete)
/- SKELETON · agree_le
  1. The error is one minus the agreement probability:                                 R5, R6
       e : err μ c h = 1 - μ {x | h x = c x}
     after `rw [← prob_compl_eq_one_sub hm]` the goal is  err μ c h = μ {x | h x = c x}ᶜ,
     and `rfl` closes it (err unfolds to the measure of the same set).
  2. A `calc` with two steps:                                                          R9
       μ {x | h x = c x} = 1 - err μ c h     `rw [e]`, then cancel 1 - (1 - a):       R7
                     _ ≤ 1 - ε               subtract more, get less (`hε.le`):      R8
-/
theorem agree_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (c h : X → Bool) (ε : ℝ≥0∞) (hm : MeasurableSet {x | h x = c x})
    (hε : ε < err μ c h) : μ {x | h x = c x} ≤ 1 - ε := by
  have e : err μ c h = 1 - μ {x | h x = c x} := by
    rw [← prob_compl_eq_one_sub hm]
    -- WHY: `{x | h x = c x}ᶜ` and `{x | h x ≠ c x}` are the same set by definition.
    rfl
  calc μ {x | h x = c x} = 1 - err μ c h := by
        rw [e, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
    _ ≤ 1 - ε := tsub_le_tsub_left hε.le 1

-- MILESTONE (optional: change or delete)
/- SKELETON · bad_subset
  1. Take a bad sample and its witness:                                                R10, R11
       intro S hS, then obtain ⟨h, hH, hε, hc⟩ := hS
  2. Turn union membership into two nested ∃:                                          R12
       ∃ i, ∃ (_ : i ∈ {h ∈ H | ε < err μ c h}), S ∈ {S | ∀ (i_2 : Fin m), i (S i_2) = c (S i_2)}
  3. `exact` one anonymous constructor: the witness `h`, its filter membership,
     and `hc` (membership in {S | …} is the condition itself):                        R13, R11
-/
theorem bad_subset {X : Type*} [MeasurableSpace X] {m : ℕ} (μ : Measure X) (c : X → Bool)
    (H : Finset (X → Bool)) (ε : ℝ≥0∞) :
    (Bad μ c H ε : Set (Fin m → X)) ⊆
      ⋃ h ∈ H.filter (fun h => ε < err μ c h), {S | ∀ i, h (S i) = c (S i)} := by
  intro S hS
  obtain ⟨h, hH, hε, hc⟩ := hS
  simp only [Set.mem_iUnion]
  exact ⟨h, Finset.mem_filter.mpr ⟨hH, hε⟩, hc⟩

/- SKELETON · prob_bad_le_card_mul_pow
  Prove consistent_measure, agree_le and bad_subset first. Below, Pm is the sample law
  Measure.pi (fun _ : Fin m => μ), B is the filtered class H.filter (fun h => ε < err μ c h)
  and A h is the event {S | ∀ i, h (S i) = c (S i)}.
  The proof goes after `-- END SPEC`, in place of the term `sorry`: start it with `by`.
  A `calc` with four steps:                                                             R9
  1. Pm (Bad μ c H ε) ≤ Pm (⋃ h ∈ B, A h)    bad_subset, through measure_mono:          R15
  2.                _ ≤ ∑ h ∈ B, Pm (A h)    the union bound:                            R16
  3.                _ ≤ B.card • (1 - ε) ^ m  every term is at most (1 - ε) ^ m:         R17
       the goal becomes  ∀ x ∈ B, Pm (A x) ≤ (1 - ε) ^ m; `intro h hh`, read hh:         R10, R13
       rw [consistent_measure], then raise agree_le to the power m and `exact` it:      R21
  4.                _ ≤ H.card * (1 - ε) ^ m  `rw [nsmul_eq_mul]`, then `gcongr`:        R18, R19
       the goal becomes  B ⊆ H; `exact` the filter fact:                                 R14
-/
-- BEGIN SPEC
theorem prob_bad_le_card_mul_pow {X : Type*} [MeasurableSpace X] {m : ℕ} (μ : Measure X)
    [IsProbabilityMeasure μ] (c : X → Bool) (H : Finset (X → Bool)) (ε : ℝ≥0∞)
    (hH : ∀ h ∈ H, MeasurableSet {x | h x = c x}) :
    Measure.pi (fun _ : Fin m => μ) (Bad μ c H ε) ≤ H.card * (1 - ε) ^ m :=
-- END SPEC
  by
    calc Measure.pi (fun _ : Fin m => μ) (Bad μ c H ε)
        ≤ Measure.pi (fun _ : Fin m => μ)
            (⋃ h ∈ H.filter (fun h => ε < err μ c h), {S | ∀ i, h (S i) = c (S i)}) :=
          measure_mono (bad_subset μ c H ε)
      _ ≤ ∑ h ∈ H.filter (fun h => ε < err μ c h),
            Measure.pi (fun _ : Fin m => μ) {S | ∀ i, h (S i) = c (S i)} :=
          measure_biUnion_finset_le _ _
      _ ≤ (H.filter (fun h => ε < err μ c h)).card • (1 - ε) ^ m := by
          apply Finset.sum_le_card_nsmul
          intro h hh
          rw [Finset.mem_filter] at hh
          rw [consistent_measure]
          -- WHY: in ℝ≥0∞ every base is ≥ 0, so `zero_le` is the side condition.
          exact pow_le_pow_left₀ zero_le (agree_le μ c h ε (hH h hh.1) hh.2) m
      _ ≤ H.card * (1 - ε) ^ m := by
          rw [nsmul_eq_mul]
          gcongr
          exact Finset.filter_subset _ _

-- MILESTONE (optional: change or delete)
/- SKELETON · one_sub_pow_le_exp
  1. 1 - ε ≤ exp (-ε), raised to the power m (the base 1 - ε is ≥ 0 by `linarith`):   R20, R21
       h : (1 - ε) ^ m ≤ Real.exp (-ε) ^ m
  2. A power of exp is exp of a product, in h:                                         R22
       h : (1 - ε) ^ m ≤ Real.exp (↑m * -ε)
  3. Rewrite the goal's exponent into h's form with a `ring` identity; `rwa` closes it: R23
-/
theorem one_sub_pow_le_exp (ε : ℝ) (m : ℕ) (h1 : ε ≤ 1) :
    (1 - ε) ^ m ≤ Real.exp (-(ε * m)) := by
  have h := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg ε) m
  rw [← Real.exp_nat_mul] at h
  rwa [show -(ε * m) = m * -ε by ring]

/- SKELETON · sample_size_suffices
  Prove one_sub_pow_le_exp first. The proof goes after `-- END SPEC`, in place of the term
  `sorry`: start it with `by` (without it, `rcases` is an "Unknown identifier").
  1. Split n = 0 / n > 0:                                                              R29
     n = 0: `subst hn`, then `simp` leaves  0 ≤ δ; finish with `linarith`.
  2. n > 0: two facts first.                                                         R28, R27
       hm' : Real.log ↑n + -Real.log δ ≤ ↑m * ε      clear the division in hm, then the log rules in hm'
       hn' : (0 : ℝ) < ↑n                             by `exact_mod_cast hn`
  3. A `calc` with four steps:                                                         R9
       ↑n * (1 - ε) ^ m ≤ ↑n * Real.exp (-(ε * ↑m))   `gcongr`, then one_sub_pow_le_exp:   R30
                      _ = Real.exp (Real.log ↑n - ε * ↑m)
                            `rw [sub_eq_add_neg]`, then exp of a sum, exp of a log:  R24, R25
                      _ ≤ Real.exp (Real.log δ)      compare exponents, then `linarith`:  R26
                      _ = δ                          exp of a log again:                  R25
-/
-- BEGIN SPEC
theorem sample_size_suffices (n m : ℕ) (ε δ : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hm : (Real.log n + Real.log (1 / δ)) / ε ≤ m) : (n : ℝ) * (1 - ε) ^ m ≤ δ :=
-- END SPEC
  by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
      linarith
    have hm' := (div_le_iff₀ hε).mp hm
    rw [one_div, Real.log_inv] at hm'
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc (n : ℝ) * (1 - ε) ^ m ≤ n * Real.exp (-(ε * m)) := by
          gcongr
          exact one_sub_pow_le_exp ε m hε1.le
      _ = Real.exp (Real.log n - ε * m) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hn']
      _ ≤ Real.exp (Real.log δ) := by
          rw [Real.exp_le_exp]
          linarith
      _ = δ := Real.exp_log hδ

-- MILESTONE (optional: change or delete)
/- SKELETON · ofReal_bound
  One `rw` chain on the right side, from the outside in; the last rewrite closes the goal:
    ofReal of a product (the factor ↑n is ≥ 0 by `positivity`),                       R31
    ofReal of a power (the base 1 - ε is ≥ 0 by `linarith`),                          R32
    ofReal of a difference (needs 0 ≤ ε), then ofReal 1 and ofReal ↑n:                R33, R34
-/
theorem ofReal_bound (n m : ℕ) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (n : ℝ≥0∞) * (1 - ENNReal.ofReal ε) ^ m = ENNReal.ofReal (n * (1 - ε) ^ m) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by linarith),
    ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one, ENNReal.ofReal_natCast]

/- SKELETON · pac_guarantee
  Use the theorems above. Below, Pm is the sample law Measure.pi (fun _ : Fin m => μ).
  The proof goes after `-- END SPEC`, in place of the term `sorry`: start it with `by`.
  A `calc` with three steps:                                                            R9
  1. Pm (Bad μ c H (ENNReal.ofReal ε)) ≤ ↑H.card * (1 - ENNReal.ofReal ε) ^ m
                                        prob_bad_le_card_mul_pow
  2.          _ = ENNReal.ofReal (↑H.card * (1 - ε) ^ m)   ofReal_bound
  3.          _ ≤ ENNReal.ofReal δ      sample_size_suffices, moved into ℝ≥0∞:          R35
-/
-- BEGIN SPEC
theorem pac_guarantee {X : Type*} [MeasurableSpace X] {m : ℕ} (μ : Measure X)
    [IsProbabilityMeasure μ] (c : X → Bool) (H : Finset (X → Bool)) (ε δ : ℝ)
    (hH : ∀ h ∈ H, MeasurableSet {x | h x = c x}) (hε : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (hm : (Real.log H.card + Real.log (1 / δ)) / ε ≤ m) :
    Measure.pi (fun _ : Fin m => μ) (Bad μ c H (ENNReal.ofReal ε)) ≤ ENNReal.ofReal δ :=
-- END SPEC
  by
    calc Measure.pi (fun _ : Fin m => μ) (Bad μ c H (ENNReal.ofReal ε))
        ≤ H.card * (1 - ENNReal.ofReal ε) ^ m := prob_bad_le_card_mul_pow μ c H _ hH
      _ = ENNReal.ofReal (H.card * (1 - ε) ^ m) := ofReal_bound _ _ _ hε.le hε1.le
      _ ≤ ENNReal.ofReal δ :=
          ENNReal.ofReal_le_ofReal (sample_size_suffices _ _ _ _ hε hε1 hδ hm)

end H160

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A bad sample needs some ε-bad h to agree with c at all m points. For one fixed h the m draws are
    independent, so that has probability μ {h = c} ^ m ≤ (1 - ε) ^ m; the union bound over the bad
    hypotheses multiplies by at most H.card. For (B), 1 - ε ≤ exp (-ε) turns (1 - ε) ^ m into exp (-ε m),
    and the condition on m says exactly log n - ε m ≤ log δ. (C) moves (B) into ℝ≥0∞ with ofReal.
H2. Product measure: write the agreement event as `Set.univ.pi` and use `Measure.pi_pi`,
    `Finset.prod_const`. Subtraction in ℝ≥0∞: `prob_compl_eq_one_sub`, `ENNReal.sub_sub_cancel`,
    `tsub_le_tsub_left`. Union bound: `measure_mono`, `measure_biUnion_finset_le`,
    `Finset.sum_le_card_nsmul`. Reals: `Real.one_sub_le_exp_neg`, `pow_le_pow_left₀`,
    `Real.exp_nat_mul`, `div_le_iff₀`, `Real.log_inv`, `Real.exp_add`, `Real.exp_log`, `Real.exp_le_exp`.
    Transfer: `ENNReal.ofReal_mul`, `ofReal_pow`, `ofReal_sub`, `ofReal_one`, `ofReal_natCast`,
    `ENNReal.ofReal_le_ofReal`.
H3. The key lines. agree_le: the cancellation is `ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one`
    (R7), and `ε < err μ c h` enters only as `hε.le`. (A), step 3: after `rw [consistent_measure]` the
    term is `μ {x | h x = c x} ^ m`; it is `pow_le_pow_left₀ zero_le (agree_le …) m`, with `hh` read by
    `Finset.mem_filter`. (B), n > 0: everything follows from
    `hm' : Real.log ↑n + -Real.log δ ≤ ↑m * ε`, because `↑n * exp (-(ε m)) = exp (log ↑n - ε m)`.
    ofReal_bound: the side conditions are `0 ≤ ↑n` (`positivity`), `0 ≤ 1 - ε` (`linarith`) and `h0`.
-/
