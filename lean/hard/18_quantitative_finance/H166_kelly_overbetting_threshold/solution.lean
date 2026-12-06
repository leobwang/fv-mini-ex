/- H166 | Overbetting: the critical Kelly fraction | 1.5-2 h | Kelly criterion, overbetting, log-optimal betting, HasDerivAt, deriv, strictMonoOn_of_deriv_pos, strictAntiOn_of_deriv_neg, interior, ContinuousOn, intermediate value theorem, ExistsUnique, Real.log, Real.exp, field_simp, nlinarith, milestones, mathlib
GOAL
  A bettor stakes the fraction `f` of their wealth on a bet that wins with probability `p`
  (`0 < p < 1`) at net odds `b > 0`; the expected log growth per round is
  `growth p b f = p * log (1 + b * f) + (1 - p) * log (1 - f)` and the Kelly fraction is
  `f* = kellyFrac p b = p - (1 - p) / b` (M286). With an edge (`1 - p < p * b`) prove that there
  is exactly one critical fraction `fc` in the open interval `Set.Ioo f* 1 = {x | f* < x < 1}`
  with `growth p b fc = 0`, and that growth is positive for every stake in `(0, fc)` and
  negative for every stake in `(fc, 1)`: betting more than `fc` makes wealth shrink.

GUIDE
  Entries R1–R44: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H166

/- MODEL: repeated proportional betting (the frozen betting rules of topic 18).
  · Each round is one bet with two outcomes: it wins with probability `p`, `0 < p < 1`, and loses
    with probability `1 - p`. Rounds are independent and identical.
  · The net odds are `b > 0`: a stake of 1 returns `1 + b` on a win and 0 on a loss.
  · The bettor stakes the fraction `f` of current wealth, `0 ≤ f < 1`, so wealth is multiplied by
    `1 + b * f` on a win and by `1 - f` on a loss. Wealth stays positive.
  · The objective is the expected log of that factor, `growth p b f`: after many rounds, wealth
    grows like `exp (n * growth p b f)`, so a larger `growth` means faster growth.
  · The Kelly fraction is `kellyFrac p b = p - (1 - p) / b`. The bet has an edge when its expected
    net gain per unit staked, `p * b - (1 - p)`, is positive: `1 - p < p * b`.
  · Logs are natural logs (`Real.log`); every quantity is a real number, never a float.
  This problem adds:
  · Overbetting: staking more than `f*`. The growth rate then falls, and past a critical fraction
    `fc` (with `f* < fc < 1`) it is negative: wealth shrinks like `exp (n * growth p b f)` with a
    negative exponent, although every single bet has an edge.
  · `Set.Ioo a b` is the open interval `{x | a < x ∧ x < b}`; `Set.Icc a b` the closed one,
    `Set.Ico a b` the one closed at `a` and open at `b`.
-/

-- BEGIN SPEC
/-- Expected log growth per round when staking the fraction `f` of wealth on a bet that wins
with probability `p` at net odds `b`. -/
noncomputable def growth (p b f : ℝ) : ℝ :=
  p * Real.log (1 + b * f) + (1 - p) * Real.log (1 - f)

/-- The Kelly fraction `f* = p - (1 - p) / b`. -/
noncomputable def kellyFrac (p b : ℝ) : ℝ :=
  p - (1 - p) / b
-- END SPEC

/- SKELETON · kelly_mem   (replace `sorry` with `by`, then these steps)
  (milestone 1, the first theorem of M286 again; used by every later proof)
  1. The edge, divided by `b`:   hd : (1 - p) / b < p                                    R1
  2. The subtracted term is positive:   hd0 : 0 < (1 - p) / b                        R2, R4
  3. Unfold the Kelly fraction:                                                          R3
       Checkpoint: the goal is then `0 < p - (1 - p) / b ∧ p - (1 - p) / b < 1`.
  4. Split the `∧`, then finish each half:                                  constructor, R4
-/
-- MILESTONE (optional: change or delete)
-- The Kelly fraction lies strictly between 0 and 1.
theorem kelly_mem (p b : ℝ) (hp1 : p < 1) (hb : 0 < b) (hedge : 1 - p < p * b) :
    0 < kellyFrac p b ∧ kellyFrac p b < 1 :=
  by
    have hd : (1 - p) / b < p := by
      rw [div_lt_iff₀ hb]
      exact hedge
    have hd0 : 0 < (1 - p) / b := div_pos (by linarith) hb
    unfold kellyFrac
    constructor
    · linarith
    · linarith

/- SKELETON · growth_hasDerivAt   (replace `sorry` with `by`, then these steps)
  (milestone 2; used by milestones 3 and 4 and by the first main theorem)
  Differentiate from the inside out, then show the value Lean found is the one stated.
  1. The two wealth factors, from the identity function `fun x => x`:            R6, R7, R8, R9
       hw : HasDerivAt (fun x => 1 + b * x) (b * 1) f
       hl : HasDerivAt (fun x => 1 - x) (-1) f
  2. Take each log (its argument must be `≠ 0`: R12), multiply by its weight `p` or `1 - p`,
     and add the two:                                                           R10, R12, R7, R11
       Checkpoint: the new fact is then
         `HasDerivAt (fun i => p * Real.log (1 + b * i) + (1 - p) * Real.log (1 - i))
           (p * (b * 1 / (1 + b * f)) + (1 - p) * (-1 / (1 - f))) f`.
  3. Unfold `growth`:                                                                    R3
  4. Use that fact, leaving only the equation between the two derivative values:        R13
       Checkpoint: the goal is then `p * (b * 1 / (1 + b * f)) + (1 - p) * (-1 / (1 - f)) =
         b * (kellyFrac p b - f) / ((1 + b * f) * (1 - f))`.
  5. Unfold `kellyFrac`, clear the denominators, then `ring`:                       R3, R14, ring
       R14 uses `hb` to clear the `/ b` inside `kellyFrac`.
       Checkpoint: if you `clear hb` first, R14 stops at
         `p * b * (1 - f) + -((1 + b * f) * (1 - p)) = b * (p - (1 - p) / b - f)` and `ring` fails.
-/
-- MILESTONE (optional: change or delete)
-- The derivative of `growth` in the stake, written so that its sign is the sign of `f* - f`.
theorem growth_hasDerivAt (p b f : ℝ) (hb : 0 < b) (hA : 0 < 1 + b * f) (hB : 0 < 1 - f) :
    HasDerivAt (growth p b) (b * (kellyFrac p b - f) / ((1 + b * f) * (1 - f))) f :=
  by
    have hw := ((hasDerivAt_id' f).const_mul b).const_add 1
    have hl := (hasDerivAt_id' f).const_sub 1
    have h := ((hw.log hA.ne').const_mul p).fun_add ((hl.log hB.ne').const_mul (1 - p))
    unfold growth
    apply h.congr_deriv
    -- WHY: `field_simp` clears the `/ b` inside `kellyFrac` only because `hb` is in the context.
    unfold kellyFrac
    field_simp
    ring

/- SKELETON · growth_strictMonoOn   (replace `sorry` with `by`, then these steps)
  (milestone 3; used by both main theorems)
  1. hk0 : 0 < kellyFrac p b,  hk1 : kellyFrac p b < 1, from milestone 1:                 R5
  2. The derivative test on the convex interval `[0, f*]`:                         R15, R16
       Checkpoint: the goals are then `ContinuousOn (growth p b) (Set.Icc 0 (kellyFrac p b))`
         and `∀ x ∈ interior (Set.Icc 0 (kellyFrac p b)), 0 < deriv (growth p b) x`.
  3. Continuity. Take the point and split its membership:                          R17, R18
       Checkpoint: the goal is then
         `ContinuousWithinAt (growth p b) (Set.Icc 0 (kellyFrac p b)) x`.
     The two wealth factors are positive:   hA : 0 < 1 + b * x,  hB : 0 < 1 - x     R23, R4
     milestone 2 at `x` gives continuity at `x`:                                       R19
  4. The sign. Take the point; the interior of `[0, f*]` is `(0, f*)`; split:   R17, R20, R18
     hA, hB as in step 3; replace `deriv` by milestone 2's value:                 R23, R4, R21
       Checkpoint: the goal is then `0 < b * (kellyFrac p b - x) / ((1 + b * x) * (1 - x))`.
  5. A quotient of positive numbers:                                                R2, R22, R4
-/
-- MILESTONE (optional: change or delete)
-- Up to the Kelly fraction, betting more grows faster.
theorem growth_strictMonoOn (p b : ℝ) (hp1 : p < 1) (hb : 0 < b) (hedge : 1 - p < p * b) :
    StrictMonoOn (growth p b) (Set.Icc 0 (kellyFrac p b)) :=
  by
    obtain ⟨hk0, hk1⟩ := kelly_mem p b hp1 hb hedge
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (kellyFrac p b))
    · intro x hx
      obtain ⟨hx0, hx1⟩ := hx
      have hA : 0 < 1 + b * x := by nlinarith
      have hB : 0 < 1 - x := by linarith
      exact (growth_hasDerivAt p b x hb hA hB).continuousAt.continuousWithinAt
    · intro x hx
      -- WHY: the derivative test asks only about interior points, where `x < f*` is strict.
      rw [interior_Icc] at hx
      obtain ⟨hx0, hx1⟩ := hx
      have hA : 0 < 1 + b * x := by nlinarith
      have hB : 0 < 1 - x := by linarith
      rw [(growth_hasDerivAt p b x hb hA hB).deriv]
      apply div_pos
      · apply mul_pos hb
        linarith
      · exact mul_pos hA hB

/- SKELETON · growth_strictAntiOn   (replace `sorry` with `by`, then these steps)
  (milestone 4; used by both main theorems)
  The mirror image of milestone 3 on `[f*, 1)`, open at 1 where `log (1 - f)` breaks down.
  1. hk0, hk1 from milestone 1:                                                          R5
  2. The derivative test for "decreasing" on the convex interval `[f*, 1)`:       R15, R16
  3. Continuity, as in milestone 3. `hA` now needs `0 < f* ≤ x` times `0 < b`:
                                                                           R17, R18, R23, R4, R19
  4. The sign: the interior of `[f*, 1)` is `(f*, 1)`; then as in milestone 3:
                                                                           R17, R20, R18, R21
       Checkpoint: the goal is then `b * (kellyFrac p b - x) / ((1 + b * x) * (1 - x)) < 0`.
  5. A negative number over a positive one:                                         R24, R22, R4
-/
-- MILESTONE (optional: change or delete)
-- Past the Kelly fraction, betting more grows slower.
theorem growth_strictAntiOn (p b : ℝ) (hp1 : p < 1) (hb : 0 < b) (hedge : 1 - p < p * b) :
    StrictAntiOn (growth p b) (Set.Ico (kellyFrac p b) 1) :=
  by
    obtain ⟨hk0, hk1⟩ := kelly_mem p b hp1 hb hedge
    apply strictAntiOn_of_deriv_neg (convex_Ico (kellyFrac p b) 1)
    · intro x hx
      obtain ⟨hx0, hx1⟩ := hx
      have hA : 0 < 1 + b * x := by nlinarith
      have hB : 0 < 1 - x := by linarith
      exact (growth_hasDerivAt p b x hb hA hB).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      obtain ⟨hx0, hx1⟩ := hx
      have hA : 0 < 1 + b * x := by nlinarith
      have hB : 0 < 1 - x := by linarith
      rw [(growth_hasDerivAt p b x hb hA hB).deriv]
      apply div_neg_of_neg_of_pos
      · apply mul_neg_of_pos_of_neg hb
        linarith
      · exact mul_pos hA hB

/- SKELETON · exists_losing_bet   (replace `sorry` with `by`, then these steps)
  (milestone 5; used by the first main theorem)
  Stake almost everything: with `1 - f1 = t` tiny, the loss term `(1 - p) * log t` is hugely
  negative, while the win term stays below `p * b`. Pick `t` with `log t ≤ -(b / (1 - p))`.
  1. hk0, hk1 (R5);   hp0 : 0 < p, from `hb` and the edge (R23);
     hq : 0 < 1 - p,   hm : 0 < 1 - kellyFrac p b (R4)
  2. State the small number `t` as a claim and name its parts at once:                 R25
       ∃ t, 0 < t ∧ t < 1 - kellyFrac p b ∧ Real.log t ≤ -(b / (1 - p))
     Prove the claim with the witness `(1 - kellyFrac p b) * Real.exp (-(b / (1 - p)))`:  R26
       goals:  `0 < …` by R27;
               `… < 1 - kellyFrac p b`: he1 : Real.exp (-(b / (1 - p))) < 1 by R28 then R27,
                 then R29 with `hm`, `he1`;
               `Real.log … ≤ …`: `rw` with R30 (its `≠ 0` facts from `hm` and R31, R12), then
                 hl0 : Real.log (1 - kellyFrac p b) ≤ 0 by R32, then R4.
       Checkpoint: after the `rw` the third goal is
         `Real.log (1 - kellyFrac p b) + -(b / (1 - p)) ≤ -(b / (1 - p))`.
  3. The losing stake is `1 - t`; the interval goals by R4:                               R26
  4. hA : 0 < 1 + b * (1 - t) (R23);   hwin, the bound `log x ≤ x - 1` at that factor (R33);
     e : (1 - p) * -(b / (1 - p)) = -b                                                   R14
  5. Unfold `growth`, then simplify `1 - (1 - t)`:                                  R3, R34
       Checkpoint: the goal is then `p * Real.log (1 + b * (1 - t)) + (1 - p) * Real.log t < 0`.
  6. Finish with `linarith`, given the weighted bounds `p * hwin` and `(1 - p) * hlt` (R35) and
     the positive products `0 < p * b * t`, `0 < b * (1 - p)` (R22):                    R36
       Checkpoint: without `e` in the context, `linarith` fails.
-/
-- MILESTONE (optional: change or delete)
-- Some stake between the Kelly fraction and 1 loses money in the long run.
theorem exists_losing_bet (p b : ℝ) (hp1 : p < 1) (hb : 0 < b) (hedge : 1 - p < p * b) :
    ∃ f1 ∈ Set.Ioo (kellyFrac p b) 1, growth p b f1 < 0 :=
  by
    obtain ⟨hk0, hk1⟩ := kelly_mem p b hp1 hb hedge
    have hp0 : 0 < p := by nlinarith
    have hq : 0 < 1 - p := by linarith
    have hm : 0 < 1 - kellyFrac p b := by linarith
    obtain ⟨t, ht0, ht1, hlt⟩ :
        ∃ t, 0 < t ∧ t < 1 - kellyFrac p b ∧ Real.log t ≤ -(b / (1 - p)) := by
      refine ⟨(1 - kellyFrac p b) * Real.exp (-(b / (1 - p))), ?_, ?_, ?_⟩
      · positivity
      · have he1 : Real.exp (-(b / (1 - p))) < 1 := by
          rw [Real.exp_lt_one_iff, neg_lt_zero]
          positivity
        exact mul_lt_of_lt_one_right hm he1
      · rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp]
        have hl0 : Real.log (1 - kellyFrac p b) ≤ 0 := Real.log_nonpos hm.le (by linarith)
        linarith
    refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩
    have hA : 0 < 1 + b * (1 - t) := by nlinarith
    have hwin := Real.log_le_sub_one_of_pos hA
    -- WHY: `linarith` treats `b / (1 - p)` as an unknown; `e` tells it what `(1 - p)` times it is.
    have e : (1 - p) * -(b / (1 - p)) = -b := by
      field_simp
    unfold growth
    rw [sub_sub_cancel]
    linarith [mul_le_mul_of_nonneg_left hwin hp0.le, mul_le_mul_of_nonneg_left hlt hq.le,
      mul_pos (mul_pos hp0 hb) ht0, mul_pos hb hq]

/- SKELETON · critical_fraction_exists_unique   (replace `sorry` with `by`, then these steps)
  Prove the milestones first. Existence is the intermediate value theorem on `[f*, f1]`;
  uniqueness is milestone 4 (a strictly decreasing function takes the value 0 at most once).
  1. hk0, hk1 (milestone 1); `f1`, its interval facts and hg1 : growth p b f1 < 0
     (milestone 5);  hmono, hanti (milestones 3, 4):                                       R5
  2. h0 : growth p b 0 = 0                                                              R37
  3. hpos : 0 < growth p b (kellyFrac p b): milestone 3 at `0 < f*`, then rw [h0] at it:  R38
       Checkpoint: before the `rw` the fact is `growth p b 0 < growth p b (kellyFrac p b)`.
  4. hcont : ContinuousOn (growth p b) (Set.Icc (kellyFrac p b) f1), as step 3 of
     milestone 3 (here `hA` needs R23):                                    R17, R18, R23, R4, R19
  5. The intermediate value theorem: `0` lies between `growth p b f1 < 0` and
     `0 < growth p b f*`, so some `fc ∈ [f*, f1]` has growth 0. Name `fc` and its facts:   R39
       Checkpoint: then `hc1 : kellyFrac p b ≤ fc`, `hc2 : fc ≤ f1`, `hfc : growth p b fc = 0`.
  6. Give `fc` and the facts you have; leave two holes:                                  R40
       Checkpoint: the goals are then `kellyFrac p b < fc` and
         `∀ (y : ℝ), (fun fc => fc ∈ Set.Ioo (kellyFrac p b) 1 ∧ growth p b fc = 0) y → y = fc`.
     goals: `kellyFrac p b < fc`: R41 with `hc1`, then `fc = f*` contradicts `hpos`
              (`rw [← h] at hfc`, R4);
            uniqueness: R42, then R43 on `hanti` with the two memberships.
-/
-- BEGIN SPEC
theorem critical_fraction_exists_unique (p b : ℝ) (hp1 : p < 1) (hb : 0 < b)
    (hedge : 1 - p < p * b) :
    ∃! fc, fc ∈ Set.Ioo (kellyFrac p b) 1 ∧ growth p b fc = 0 :=
-- END SPEC
  by
    obtain ⟨hk0, hk1⟩ := kelly_mem p b hp1 hb hedge
    obtain ⟨f1, ⟨hf1a, hf1b⟩, hg1⟩ := exists_losing_bet p b hp1 hb hedge
    have hmono := growth_strictMonoOn p b hp1 hb hedge
    have hanti := growth_strictAntiOn p b hp1 hb hedge
    have h0 : growth p b 0 = 0 := by simp [growth]
    have hpos : 0 < growth p b (kellyFrac p b) := by
      have h := hmono ⟨le_rfl, hk0.le⟩ ⟨hk0.le, le_rfl⟩ hk0
      rw [h0] at h
      exact h
    have hcont : ContinuousOn (growth p b) (Set.Icc (kellyFrac p b) f1) := by
      intro x hx
      obtain ⟨hx0, hx1⟩ := hx
      have hA : 0 < 1 + b * x := by nlinarith
      have hB : 0 < 1 - x := by linarith
      exact (growth_hasDerivAt p b x hb hA hB).continuousAt.continuousWithinAt
    -- WHY: the IVT runs from `f*` (growth > 0) to `f1` (growth < 0), not from 0, where growth is 0.
    obtain ⟨fc, ⟨hc1, hc2⟩, hfc⟩ := intermediate_value_Icc' hf1a.le hcont ⟨hg1.le, hpos.le⟩
    refine ⟨fc, ⟨⟨?_, by linarith⟩, hfc⟩, ?_⟩
    · apply lt_of_le_of_ne hc1
      intro h
      rw [← h] at hfc
      linarith
    · rintro y ⟨⟨hy1, hy2⟩, hy⟩
      exact hanti.injOn ⟨hy1.le, hy2⟩ ⟨hc1, by linarith⟩ (hy.trans hfc.symm)

/- SKELETON · critical_fraction_sign   (replace `sorry` with `by`, then these steps)
  1. hk0, hk1 (milestone 1); split `hfc` into hc1 : kellyFrac p b < fc, hc2 : fc < 1;
     hmono, hanti (milestones 3, 4); h0 : growth p b 0 = 0:                   R5, R18, R37
  2. Split the `∧`:                                                                constructor
  3. Stakes in `(0, fc)`: take `f` and its two bounds, then compare `f` with `f*`:     R42, R44
       `f ≤ f*`: milestone 3 at `0 < f`, then rw [h0] at it:                              R38
       `f* < f`: milestone 4 at `f < fc`, then rw [hzero] at it:                          R38
  4. Stakes in `(fc, 1)`: take `f`; milestone 4 at `fc < f`, then rw [hzero] at it:  R42, R38
-/
-- BEGIN SPEC
theorem critical_fraction_sign (p b : ℝ) (hp1 : p < 1) (hb : 0 < b)
    (hedge : 1 - p < p * b) (fc : ℝ) (hfc : fc ∈ Set.Ioo (kellyFrac p b) 1)
    (hzero : growth p b fc = 0) :
    (∀ f ∈ Set.Ioo 0 fc, 0 < growth p b f) ∧ (∀ f ∈ Set.Ioo fc 1, growth p b f < 0) :=
-- END SPEC
  by
    obtain ⟨hk0, hk1⟩ := kelly_mem p b hp1 hb hedge
    obtain ⟨hc1, hc2⟩ := hfc
    have hmono := growth_strictMonoOn p b hp1 hb hedge
    have hanti := growth_strictAntiOn p b hp1 hb hedge
    have h0 : growth p b 0 = 0 := by simp [growth]
    constructor
    · rintro f ⟨hf0, hf1⟩
      -- WHY: `(0, fc)` straddles `f*`: below it growth rises from 0, above it falls to 0.
      rcases le_or_gt f (kellyFrac p b) with h | h
      · have h' := hmono ⟨le_rfl, hk0.le⟩ ⟨hf0.le, h⟩ hf0
        rw [h0] at h'
        exact h'
      · have h' := hanti ⟨h.le, by linarith⟩ ⟨hc1.le, hc2⟩ hf1
        rw [hzero] at h'
        exact h'
    · rintro f ⟨hf0, hf1⟩
      have h' := hanti ⟨hc1.le, hc2⟩ ⟨by linarith, hf1⟩ hf0
      rw [hzero] at h'
      exact h'

end H166

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `growth` rises on `[0, f*]` and falls on `[f*, 1)`: its derivative has the sign of `f* - f`.
    It starts at `growth p b 0 = 0`, so it is positive at `f*`. Staking almost everything makes
    `log (1 - f)` hugely negative, so it is negative somewhere in `(f*, 1)`. The intermediate value
    theorem gives a zero between the two, and "strictly decreasing" makes it unique. The sign
    theorem compares every stake with `0` or with `fc` through the same two monotonicity facts.
H2. Milestone 2: `hasDerivAt_id'`, `.const_mul`, `.const_add`, `.const_sub`, `.log`, `.fun_add`,
    then `apply h.congr_deriv` (R6–R13). Milestones 3, 4: `apply strictMonoOn_of_deriv_pos
    (convex_Icc _ _)` / `strictAntiOn_of_deriv_neg (convex_Ico _ _)`, `.continuousAt
    .continuousWithinAt`, `rw [interior_Icc] at hx`, `rw [h.deriv]` (R15–R21). Milestone 5:
    `obtain ⟨t, ht0, ht1, hlt⟩ : ∃ t, … := by refine ⟨_, ?_, ?_, ?_⟩`, `Real.exp_lt_one_iff`,
    `Real.log_mul`, `Real.log_exp`, `Real.log_nonpos`, `sub_sub_cancel` (R25–R34). Main:
    `intermediate_value_Icc'`, `lt_of_le_of_ne`, `hanti.injOn`, `le_or_gt` (R39–R44).
H3. Milestone 2: `have h := ((hw.log hA.ne').const_mul p).fun_add ((hl.log hB.ne').const_mul
    (1 - p))`, `unfold growth`, `apply h.congr_deriv`, `unfold kellyFrac`, `field_simp`, `ring`.
    Main, existence: `obtain ⟨fc, ⟨hc1, hc2⟩, hfc⟩ := intermediate_value_Icc' hf1a.le hcont
    ⟨hg1.le, hpos.le⟩`, then `refine ⟨fc, ⟨⟨?_, by linarith⟩, hfc⟩, ?_⟩`; uniqueness:
    `rintro y ⟨⟨hy1, hy2⟩, hy⟩` and `hanti.injOn ⟨hy1.le, hy2⟩ ⟨hc1, by linarith⟩
    (hy.trans hfc.symm)`.
-/
