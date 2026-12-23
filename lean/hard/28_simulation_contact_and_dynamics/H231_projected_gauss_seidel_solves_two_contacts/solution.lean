/- H231 | Projected Gauss–Seidel solves a two-contact LCP | 1.5-2 h | contact, complementarity, LCP, max, ContractingWith, Banach fixed point, Function.iterate, Tendsto, mathlib
GOAL
  Two contacts act on one system of bodies. Contact `i` pushes with an impulse `zi ≥ 0` along its normal. Its
  separating velocity (positive: moving apart) was `qi` before the impulses and is, after them,
    `a * z1 + b * z2 + q1` at contact 1,   `b * z1 + d * z2 + q2` at contact 2.
  So `a` and `d` say how much a contact's impulse changes its own velocity, and `b` how much it changes the other
  one. `0 < a` and `0 < a * d - b ^ 2` say that the matrix [[a, b], [b, d]] is positive definite.
  `Comp z w` says `0 ≤ z`, `0 ≤ w` and `z * w = 0`: no pulling, no moving in, and no impulse at a contact that
  separates. `LCP2` asks for this at both contacts (a linear complementarity problem, LCP). Physics engines solve
  it by projected Gauss–Seidel: `pgs` solves contact 1 alone with the old `z2`, then contact 2 alone with the new
  `z1`; "projected" means that a negative impulse is replaced by 0. `(pgs …)^[k] z0` is the result of `k` sweeps
  from `z0`. Prove that some solution `z` of `LCP2` is the limit of the sweeps from every start `z0`.

GUIDE
  Entries R1–R33: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Filter Topology

namespace H231

-- BEGIN SPEC
/-- The impulse `z` is complementary to the separating velocity `w`. -/
def Comp (z w : ℝ) : Prop := 0 ≤ z ∧ 0 ≤ w ∧ z * w = 0

/-- The impulses `z = (z1, z2)` solve the contact problem: each contact is complementary to its own
velocity after both impulses. -/
def LCP2 (a b d q1 q2 : ℝ) (z : ℝ × ℝ) : Prop :=
  Comp z.1 (a * z.1 + b * z.2 + q1) ∧ Comp z.2 (b * z.1 + d * z.2 + q2)

/-- One sweep of projected Gauss–Seidel: solve contact 1 with the old `z.2`, then contact 2 with the
new `z1`. The old `z.1` is not used. -/
noncomputable def pgs (a b d q1 q2 : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let z1 := max 0 (-(q1 + b * z.2) / a)
  (z1, max 0 (-(q2 + b * z1) / d))
-- END SPEC

/- SKELETON · comp_iff_max   (milestone 1: one contact is solved by one projection; used by milestone 2)
  Replace the `sorry` by tactics.
  1. Replace `Comp` by its definition, then split the `↔`:                          R1, R2
  2. First goal. Name the three facts, then split on which factor is 0:             R3, R4
       z = 0:            put it into `0 ≤ a * z + w`, so `-w ≤ 0`; the `max` is `0`  `rw … at`, R10, R7, R6
            hv : 0 ≤ a * 0 + w
       a * z + w = 0:    solve for `z`, then the `max` is `z` itself                 R8, R10, R6
            hz' : z = -w / a
  3. Second goal. Name the equation `h`, then split on the sign of `w`:             `intro`, R5
       w ≤ 0:            `0 ≤ -w / a`, so h : z = -w / a, and                        R7, R6
            h0 : a * z + w = 0                                                       `rw`, R9
       0 ≤ w:            `-w / a ≤ 0`, so h : z = 0                                  R7, R6
     In each case put these equations into the goal (`h0` before `h`). Of the three parts, the two
     inequalities are linear, and the product is an identity:                       `rw`, R10, `ring`
-/
-- MILESTONE (optional: change or delete)
theorem comp_iff_max {a : ℝ} (ha : 0 < a) (z w : ℝ) : Comp z (a * z + w) ↔ z = max 0 (-w / a) := by
  unfold Comp
  constructor
  · rintro ⟨hz, hv, h⟩
    rcases mul_eq_zero.mp h with h0 | h0
    · rw [h0] at hv
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)]
      exact h0
    · have hz' : z = -w / a := by
        rw [eq_div_iff ha.ne']
        linarith
      rw [← hz', max_eq_right hz]
  · intro h
    rcases le_total w 0 with hw | hw
    · have hq : 0 ≤ -w / a := div_nonneg (by linarith) ha.le
      rw [max_eq_right hq] at h
      have h0 : a * z + w = 0 := by
        rw [h]
        field_simp
        ring
      rw [h0, h]
      exact ⟨hq, by linarith, by ring⟩
    · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)] at h
      rw [h]
      exact ⟨by linarith, by linarith, by ring⟩

/- SKELETON · pgs_fixed_iff   (milestone 2: "a sweep changes nothing" means "solved"; used by `pgs_converges`)
  1. Open `LCP2`. Regroup both velocities as "own impulse + rest", the shape of milestone 1:   R1, R11
       e1 : a * z.1 + b * z.2 + q1 = a * z.1 + (q1 + b * z.2)
       e2 : b * z.1 + d * z.2 + q2 = d * z.2 + (q2 + b * z.1)
  2. Use milestone 1 at both contacts:                                              R12
       ⊢ pgs a b d q1 q2 z = z ↔ z.1 = max 0 (-(q1 + b * z.2) / a) ∧ z.2 = max 0 (-(q2 + b * z.1) / d)
  3. Turn the equation of pairs into two equations:                                 R13
  4. Split the `↔`, name the equations `h1`, `h2`. The two sides now differ in two ways: each equation is reversed
     (`h.symm`), and `pgs` has the NEW first impulse where the right side has `z.1`. In each direction `h1`
     removes that difference:                                                       R2, R3
       →: `h1 : max … = z.1`. Rewrite `h2` with it:                                 `rw … at`
            h2 : max 0 (-(q2 + b * z.1) / d) = z.2
       ←: `h1 : z.1 = max …`, and the `max` is in the goal. Rewrite from right to left:   `rw [← …]`
            ⊢ z.1 = z.1 ∧ max 0 (-(q2 + b * z.1) / d) = z.2
-/
-- MILESTONE (optional: change or delete)
theorem pgs_fixed_iff {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (b q1 q2 : ℝ) (z : ℝ × ℝ) :
    pgs a b d q1 q2 z = z ↔ LCP2 a b d q1 q2 z := by
  unfold LCP2
  have e1 : a * z.1 + b * z.2 + q1 = a * z.1 + (q1 + b * z.2) := by ring
  have e2 : b * z.1 + d * z.2 + q2 = d * z.2 + (q2 + b * z.1) := by ring
  rw [e1, e2, comp_iff_max ha, comp_iff_max hd]
  simp only [pgs, Prod.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    -- WHY: `pgs` uses the new first impulse and `LCP2` uses `z.1`; `h1` says that they are equal.
    rw [h1] at h2
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩
    rw [← h1]
    exact ⟨rfl, h2.symm⟩

/-- The impulse at a contact with diagonal entry `m` and offset `q`, when the other contact's impulse is `y`. -/
noncomputable def respond (m b q y : ℝ) : ℝ := max 0 (-(q + b * y) / m)

/-- What one sweep does to the second impulse: contact 1 responds to `y`, then contact 2 to contact 1. -/
noncomputable def sweep (a b d q1 q2 y : ℝ) : ℝ := respond d b q2 (respond a b q1 y)

/- SKELETON · respond_close   (milestone 3: one projection is Lipschitz; used by milestone 4)
  1. Open `respond` and move both `0` to the right side of `max`:                   R1, R15
  2. The projection does not increase distances:                                    R16
       ⊢ |-(q + b * x) / m - -(q + b * y) / m| ≤ |b| / m * |x - y|
  3. `q` cancels. Write the difference as a number times `x - y`. To find the number, put `x = 1` and `y = 0`
     into the difference; write it as `-(… / m)`, the shape that R17 needs:         R11
  4. Take the absolute value of each factor:                                        R17
-/
-- MILESTONE (optional: change or delete)
theorem respond_close {m : ℝ} (hm : 0 < m) (b q x y : ℝ) :
    |respond m b q x - respond m b q y| ≤ |b| / m * |x - y| := by
  unfold respond
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have e : -(q + b * x) / m - -(q + b * y) / m = -(b / m) * (x - y) := by ring
  rw [e, abs_mul, abs_neg, abs_div, abs_of_pos hm]

/- SKELETON · sweep_contracting   (milestone 4: a sweep is a contraction; used by `pgs_converges`)
  1. Split the contraction:                                                         R22
  2. The constant is below 1. This is where `hdet` is used:                         R23, R10
       ⊢ b ^ 2 < a * d
  3. Lipschitz → two points `x y` → plain numbers:                                  R24, R25, R21
       ⊢ |sweep a b d q1 q2 x - sweep a b d q1 q2 y| ≤ b ^ 2 / (a * d) * |x - y|
  4. Three links:                                                                   R18
       … ≤ |b| / d * |respond a b q1 x - respond a b q1 y|     milestone 3 at contact 2
       … ≤ |b| / d * (|b| / a * |x - y|)                       milestone 3 at contact 1, R19, R21
       … = b ^ 2 / (a * d) * |x - y|                           R20, R9 (without `ring`)
-/
-- MILESTONE (optional: change or delete)
theorem sweep_contracting {a b d : ℝ} (ha : 0 < a) (hd : 0 < d) (hdet : 0 < a * d - b ^ 2)
    (q1 q2 : ℝ) : ContractingWith (Real.toNNReal (b ^ 2 / (a * d))) (sweep a b d q1 q2) := by
  constructor
  · rw [Real.toNNReal_lt_one, div_lt_one (by positivity)]
    linarith
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
    calc |sweep a b d q1 q2 x - sweep a b d q1 q2 y|
        ≤ |b| / d * |respond a b q1 x - respond a b q1 y| := respond_close hd _ _ _ _
      _ ≤ |b| / d * (|b| / a * |x - y|) :=
          mul_le_mul_of_nonneg_left (respond_close ha _ _ _ _) (by positivity)
      _ = b ^ 2 / (a * d) * |x - y| := by
          rw [← sq_abs b]
          field_simp

/- SKELETON · iterate_snd   (milestone 5: the second impulse evolves by itself; used by `pgs_converges`)
  1. Induction on `k`; `k = 0` is `rfl`:                                            R27
  2. For `k + 1`, bring the last sweep to the front on both sides, then use `ih` from right to left:   R28, `rw`
       ⊢ (pgs a b d q1 q2 ((pgs a b d q1 q2)^[k] z0)).2 = sweep a b d q1 q2 ((pgs a b d q1 q2)^[k] z0).2
     Both sides are the same formula by definition.                                 `rfl`
-/
-- MILESTONE (optional: change or delete)
theorem iterate_snd (a b d q1 q2 : ℝ) (z0 : ℝ × ℝ) (k : ℕ) :
    ((pgs a b d q1 q2)^[k] z0).2 = (sweep a b d q1 q2)^[k] z0.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

/- SKELETON · pgs_converges   (after milestones 2, 4 and 5)
  Replace the `sorry` by `by` and indented tactics.
  1. `0 < a * d`, because `b ^ 2 ≥ 0`. So `hd : 0 < d`:                             R10, R29
  2. Milestone 4 and Banach's theorem give the limit of the second impulse:         R26
       hy : sweep a b d q1 q2 y = y
       hlim : ∀ (y0 : ℝ), Tendsto (fun k => (sweep a b d q1 q2)^[k] y0) atTop (𝓝 y)
  3. Offer the pair `(respond a b q1 y, y)`: contact 1 responds to `y`.             `refine ⟨_, ?_, ?_⟩`
  4. It solves the LCP: milestone 2 from right to left, then one equation per part. `rw [← …]`, R14
       ⊢ pgs a b d q1 q2 (respond a b q1 y, y) = (respond a b q1 y, y)
  5. The sweeps tend to it. Introduce `z0`. Second impulse:                         milestone 5, `hlim`
       h2 : Tendsto (fun k => ((pgs a b d q1 q2)^[k] z0).2) atTop (𝓝 y)
  6. First impulse. After a sweep it is `respond a b q1` of the OLD second impulse, so it follows `h2` one
     step later, and `respond a b q1` is continuous (prove `hc` first):             R30, R28, R31
       hc : Continuous (respond a b q1)
       h1 : Tendsto (fun k => ((pgs a b d q1 q2)^[k + 1] z0).1) atTop (𝓝 (respond a b q1 y))
     In the proof of `h1`, R28 gives the goal below. Its sequence is `respond a b q1` of the one in `h2` by
     definition, so R31 closes it, and you need not unfold `pgs`:
       ⊢ Tendsto (fun k => (pgs a b d q1 q2 ((pgs a b d q1 q2)^[k] z0)).1) atTop (𝓝 (respond a b q1 y))
  7. Shift the goal by one sweep, shift `h2` too, and combine the two limits:       R32, R33
-/
-- BEGIN SPEC
theorem pgs_converges (a b d q1 q2 : ℝ) (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    ∃ z, LCP2 a b d q1 q2 z ∧
      ∀ z0, Tendsto (fun k => (pgs a b d q1 q2)^[k] z0) atTop (𝓝 z) :=
-- END SPEC
  by
    have hd : 0 < d := pos_of_mul_pos_right (by linarith [sq_nonneg b] : 0 < a * d) ha.le
    have hG := sweep_contracting ha hd hdet q1 q2
    obtain ⟨y, hy, hlim⟩ : ∃ y, sweep a b d q1 q2 y = y ∧
        ∀ y0, Tendsto (fun k => (sweep a b d q1 q2)^[k] y0) atTop (𝓝 y) :=
      ⟨hG.fixedPoint, hG.fixedPoint_isFixedPt, hG.tendsto_iterate_fixedPoint⟩
    refine ⟨(respond a b q1 y, y), ?_, ?_⟩
    · rw [← pgs_fixed_iff ha hd]
      exact Prod.ext rfl hy
    · intro z0
      have h2 : Tendsto (fun k => ((pgs a b d q1 q2)^[k] z0).2) atTop (𝓝 y) := by
        simp only [iterate_snd]
        exact hlim z0.2
      have hc : Continuous (respond a b q1) := by
        unfold respond
        fun_prop
      have h1 : Tendsto (fun k => ((pgs a b d q1 q2)^[k + 1] z0).1) atTop
          (𝓝 (respond a b q1 y)) := by
        simp only [Function.iterate_succ_apply']
        exact (hc.tendsto y).comp h2
      -- WHY: the first impulse of `z0` is arbitrary, so `h1` starts after one sweep; shift the rest too.
      rw [← tendsto_add_atTop_iff_nat 1]
      exact h1.prodMk_nhds ((tendsto_add_atTop_iff_nat 1).mpr h2)

end H231

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `pgs` does not read the old `z.1`, so everything is decided by the second impulse: one sweep turns it from `y`
    into `sweep a b d q1 q2 y`. Show that this function of one number is a contraction (positive definiteness
    gives the constant `b ^ 2 / (a * d) < 1`). Banach's theorem (R26) then gives its limit, and the first impulse
    follows the second. That the limit solves the LCP is a separate fact: an impulse pair that a sweep does not
    change is a solution, because one contact alone is solved exactly by its `max`.
H2. Milestone 1: R4 in one direction, R5 in the other; the sign of `-w / a` (R7) decides the `max` (R6). Milestone 2:
    regroup with R11, then `rw` with milestone 1 (R12). Milestone 3: R15 and R16, then the difference is
    `-(b / m) * (x - y)`. Milestone 4: use milestone 3 twice in a `calc` (R18, R19). Milestone 5: R27, R28.
    `pgs_converges`: prove the two limits `h2` and `h1` as `have`s, then R32 and R33.
H3. Milestone 1, case `a * z + w = 0`: `rw [← hz', max_eq_right hz]`, where `hz : 0 ≤ z`.
    Milestone 2: after `rw [e1, e2, comp_iff_max ha, comp_iff_max hd]`, use `simp only [pgs, Prod.ext_iff]`; then
    `rw [h1] at h2` in the first direction and `rw [← h1]` in the second.
    Milestone 4, last link: `rw [← sq_abs b]`, then `field_simp`.
    `pgs_converges`: `hd` is `pos_of_mul_pos_right (by linarith [sq_nonneg b] : 0 < a * d) ha.le`; `h2` is
    `simp only [iterate_snd]`, then `exact hlim z0.2`; `hc` is `unfold respond`, then `fun_prop`; `h1` is
    `simp only [Function.iterate_succ_apply']`, then `exact (hc.tendsto y).comp h2`; the end is
    `exact h1.prodMk_nhds ((tendsto_add_atTop_iff_nat 1).mpr h2)`.
-/
