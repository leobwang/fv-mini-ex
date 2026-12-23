/- H218 | Workspace and closed-form inverse kinematics of a 2-link planar arm | 1-1.5 h | Complex.arg, Real.arccos, cos_arccos, Complex.exp_add, norm_mul_exp_arg_mul_I, Complex.normSq, sin_add, nlinarith, linear_combination, mathlib
GOAL
  A planar arm has two rigid links of lengths `l1`, `l2` and two rotating joints. `θ1` is the angle of link 1
  from the x-axis, and `θ2` is the angle of link 2 measured from link 1. `fk` (forward kinematics) is the
  position `(x, y)` of the arm's tip. For links of positive length, prove:
  (a) workspace: the tip always lies in the ring `(l1 - l2)² ≤ x² + y² ≤ (l1 + l2)²` around the base;
  (b) inverse kinematics: for every target `(x, y)` in that ring, the joint angles `θ1 = shoulder l1 l2 x y` and
      `θ2 = elbow l1 l2 x y` put the tip exactly on the target.
  `elbow` comes from the law of cosines and lies in `[0, π]`; the mirrored solution `-elbow` is not built.
  `shoulder` is the direction of the target minus the direction of the tip when `θ1 = 0`. Both directions use
  `Complex.arg`, the angle of a complex number in `(-π, π]` with `arg 0 = 0` (it plays the role of atan2), and
  the plane point `(x, y)` is written as `x + y * I`. Angles are real numbers, not reduced mod 2π. Joint limits,
  obstacles and rounding are not modeled.

GUIDE
  Entries R1–R27: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H218

-- BEGIN SPEC
noncomputable def fk (l1 l2 θ1 θ2 : ℝ) : ℝ × ℝ :=
  (l1 * Real.cos θ1 + l2 * Real.cos (θ1 + θ2), l1 * Real.sin θ1 + l2 * Real.sin (θ1 + θ2))
-- END SPEC

-- BEGIN SPEC
/-- joint angle `θ2` for the target `(x, y)`, from the law of cosines -/
noncomputable def elbow (l1 l2 x y : ℝ) : ℝ :=
  Real.arccos ((x ^ 2 + y ^ 2 - l1 ^ 2 - l2 ^ 2) / (2 * l1 * l2))

/-- joint angle `θ1` for the target `(x, y)`: direction of the target minus direction of the tip at `θ1 = 0` -/
noncomputable def shoulder (l1 l2 x y : ℝ) : ℝ :=
  Complex.arg (x + y * Complex.I) -
    Complex.arg (l1 + l2 * Complex.exp (elbow l1 l2 x y * Complex.I))
-- END SPEC

/- SKELETON · fk_sq   (milestone 1; `workspace` uses it)
  1. Write `θ2` as `(θ1 + θ2) - θ1`, so that only the two angles in `fk` occur:
       h : Real.cos θ2 = Real.cos (θ1 + θ2) * Real.cos θ1
             + Real.sin (θ1 + θ2) * Real.sin θ1                            R1 → R2
  2. Unfold `fk`, then rw [h]:                                              R3
  3. What is left needs `sin² + cos² = 1` for `θ1` and for `θ1 + θ2`. Find the
     multiple of each on paper, then close the goal:                       R5 with R4, R4 (W1)
-/
-- MILESTONE (optional: change or delete)
-- law of cosines: the squared distance of the tip from the base depends on `θ2` only
theorem fk_sq (l1 l2 θ1 θ2 : ℝ) :
    (fk l1 l2 θ1 θ2).1 ^ 2 + (fk l1 l2 θ1 θ2).2 ^ 2 =
      l1 ^ 2 + l2 ^ 2 + 2 * l1 * l2 * Real.cos θ2 := by
  have h : Real.cos θ2 = Real.cos (θ1 + θ2) * Real.cos θ1 + Real.sin (θ1 + θ2) * Real.sin θ1 := by
    rw [← Real.cos_sub, add_sub_cancel_left]
  simp only [fk]
  rw [h]
  linear_combination l1 ^ 2 * Real.sin_sq_add_cos_sq θ1 +
    l2 ^ 2 * Real.sin_sq_add_cos_sq (θ1 + θ2)

/- SKELETON · workspace
  1. Replace the squared distance on both sides of `∧`:                     rw [fk_sq]
  2. hp : 0 < l1 * l2                                                      R6
  3. Split the `∧`:                                                        constructor
       ⊢ (l1 - l2) ^ 2 ≤ l1 ^ 2 + l2 ^ 2 + 2 * l1 * l2 * Real.cos θ2
       ⊢ l1 ^ 2 + l2 ^ 2 + 2 * l1 * l2 * Real.cos θ2 ≤ (l1 + l2) ^ 2
     Each side is `hp` times one bound on the cosine:                      R9 with R7 (W2)
-/
-- BEGIN SPEC
theorem workspace (l1 l2 θ1 θ2 : ℝ) (hl1 : 0 < l1) (hl2 : 0 < l2) :
    (l1 - l2) ^ 2 ≤ (fk l1 l2 θ1 θ2).1 ^ 2 + (fk l1 l2 θ1 θ2).2 ^ 2 ∧
      (fk l1 l2 θ1 θ2).1 ^ 2 + (fk l1 l2 θ1 θ2).2 ^ 2 ≤ (l1 + l2) ^ 2 :=
-- END SPEC
  by
    rw [fk_sq]
    have hp : 0 < l1 * l2 := mul_pos hl1 hl2
    constructor
    · nlinarith [Real.neg_one_le_cos θ2]
    · nlinarith [Real.cos_le_one θ2]

/- SKELETON · fk_complex   (milestone 2; independent of 1)
  1. One goal for the real parts, one for the imaginary parts:             R10
  2. In each goal: evaluate `.re` and `.im` down to real sines and cosines.
     Leave `fk` folded for now:                                            R11
       ⊢ (fk l1 l2 θ1 θ2).1 = Real.cos θ1 * (l1 + l2 * Real.cos θ2) - Real.sin θ1 * (l2 * Real.sin θ2)
  3. Unfold `fk`, expand the angle sum, compare:                           R3 → R12 → R13 (W3)
-/
-- MILESTONE (optional: change or delete)
-- as a complex number, the tip is the tip at `θ1 = 0`, rotated by `θ1`
theorem fk_complex (l1 l2 θ1 θ2 : ℝ) :
    ((fk l1 l2 θ1 θ2).1 : ℂ) + (fk l1 l2 θ1 θ2).2 * Complex.I =
      Complex.exp (θ1 * Complex.I) * (l1 + l2 * Complex.exp (θ2 * Complex.I)) := by
  refine Complex.ext ?_ ?_
  -- WHY: `fk` stays folded in `simp`, or `simp` turns the cast of `Real.cos` into `Complex.cos`
  · simp
    simp only [fk]
    rw [Real.cos_add]
    ring
  · simp
    simp only [fk]
    rw [Real.sin_add]
    ring

/- SKELETON · rotate_onto   (milestone 3; independent of 1 and 2)
  1. Split the exponent into two terms:                                    R14 → R15
       ⊢ Complex.exp (↑z.arg * Complex.I - ↑w.arg * Complex.I) * w = z
  2. Write the factor `w`, but not the `w` inside `arg`, in polar form:    R16 backwards, by R17
  3. Bring the two exponentials together and merge them:                   R18 → R19 → R20
       ⊢ ↑‖w‖ * Complex.exp (↑z.arg * Complex.I) = z
  4. Change `‖w‖` into `‖z‖` and read the polar form of `z`:                rw [h], R16 (W4)
  No case split on `z = 0` is needed: R16 holds there too.
-/
-- MILESTONE (optional: change or delete)
-- if `w` and `z` are equally long, rotating `w` by the difference of the angles gives `z`
theorem rotate_onto (z w : ℂ) (h : ‖w‖ = ‖z‖) :
    Complex.exp (((Complex.arg z - Complex.arg w : ℝ) : ℂ) * Complex.I) * w = z := by
  rw [Complex.ofReal_sub, sub_mul]
  nth_rewrite 2 [← Complex.norm_mul_exp_arg_mul_I w]  -- WHY: the first `w` is the one inside `arg w`
  rw [mul_left_comm, ← Complex.exp_add, sub_add_cancel, h, Complex.norm_mul_exp_arg_mul_I]

/- SKELETON · cos_elbow   (milestone 4; independent of 1–3, the only place that opens `elbow`)
  1. hp : 0 < 2 * l1 * l2                                                  R6
  2. Unfold `elbow` and remove `cos (arccos …)`. Three goals:              rw [elbow], R21
       the equation: cancel the denominator                                R22
       -1 ≤ … / (2 * l1 * l2) and … / (2 * l1 * l2) ≤ 1: move the
       denominator to the other side, then use `hlo` or `hhi`              R23 → R8 (W5)
-/
-- MILESTONE (optional: change or delete)
-- for a target in the ring the arccos argument lies in [-1, 1], so `elbow` solves the law of cosines
theorem cos_elbow (l1 l2 x y : ℝ) (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hlo : (l1 - l2) ^ 2 ≤ x ^ 2 + y ^ 2) (hhi : x ^ 2 + y ^ 2 ≤ (l1 + l2) ^ 2) :
    2 * l1 * l2 * Real.cos (elbow l1 l2 x y) = x ^ 2 + y ^ 2 - l1 ^ 2 - l2 ^ 2 := by
  have hp : 0 < 2 * l1 * l2 := mul_pos (mul_pos two_pos hl1) hl2
  rw [elbow, Real.cos_arccos]
  · field_simp
  · rw [le_div_iff₀ hp]
    linarith
  · rw [div_le_iff₀ hp]
    linarith

/- SKELETON · norm_reach   (milestone 5; uses milestone 4)
  1. hc := milestone 4 for this target:                                    have hc := cos_elbow …
  2. Two lengths are equal when their squares are. Then no root is left:   R24 → R25 (both sides)
  3. Evaluate `.re` and `.im`:                                             R11
       ⊢ (l1 + l2 * Real.cos (elbow l1 l2 x y)) * (l1 + l2 * Real.cos (elbow l1 l2 x y)) +
           l2 * Real.sin (elbow l1 l2 x y) * (l2 * Real.sin (elbow l1 l2 x y)) = x * x + y * y
  4. Combine `sin² + cos² = 1` for the elbow angle with `hc`:              R5 with R4 (W6)
-/
-- MILESTONE (optional: change or delete)
-- with the elbow at `elbow l1 l2 x y`, the tip is as far from the base as the target
theorem norm_reach (l1 l2 x y : ℝ) (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hlo : (l1 - l2) ^ 2 ≤ x ^ 2 + y ^ 2) (hhi : x ^ 2 + y ^ 2 ≤ (l1 + l2) ^ 2) :
    ‖(l1 + l2 * Complex.exp (elbow l1 l2 x y * Complex.I) : ℂ)‖ = ‖(x + y * Complex.I : ℂ)‖ := by
  have hc := cos_elbow l1 l2 x y hl1 hl2 hlo hhi
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp
  linear_combination l2 ^ 2 * Real.sin_sq_add_cos_sq (elbow l1 l2 x y) + hc

/- SKELETON · fk_ik
  Milestones 2, 3 and 5 are used here (5 needs 4).
  1. hrot := milestone 3 with `z` the target, `w` the tip at `θ1 = 0`, and
     milestone 5 as the proof that they are equally long:                  have hrot := rotate_onto …
  2. h : the tip, as a complex number, is `↑x + ↑y * Complex.I`:
     milestone 2 at the two angles, chained with `hrot`:                   R26
  3. A pair equation is two equations. Each is one part (`re`, `im`) of h:  R27 (W7)
-/
-- BEGIN SPEC
theorem fk_ik (l1 l2 x y : ℝ) (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hlo : (l1 - l2) ^ 2 ≤ x ^ 2 + y ^ 2) (hhi : x ^ 2 + y ^ 2 ≤ (l1 + l2) ^ 2) :
    fk l1 l2 (shoulder l1 l2 x y) (elbow l1 l2 x y) = (x, y) :=
-- END SPEC
  by
    have hrot := rotate_onto (x + y * Complex.I)
      (l1 + l2 * Complex.exp (elbow l1 l2 x y * Complex.I)) (norm_reach l1 l2 x y hl1 hl2 hlo hhi)
    have h := (fk_complex l1 l2 (shoulder l1 l2 x y) (elbow l1 l2 x y)).trans hrot
    refine Prod.ext ?_ ?_
    · simpa using congrArg Complex.re h
    · simpa using congrArg Complex.im h

end H218

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (a) The distance of the tip from the base does not depend on `θ1`; it is the law of cosines in `θ2`, and a
    cosine lies in [-1, 1]. (b) Think of the tip as a complex number. The elbow angle makes it as long as the
    target, and the shoulder angle then only has to rotate it onto the target.
H2. (a) `fk_sq` with R1–R5, then `nlinarith` with `hp` and a cosine bound (R6, R7, R9). (b) `fk_complex` (R10–R13)
    says "tip = e^(iθ1) · w" with `w` the tip at `θ1 = 0`. `rotate_onto` (R14–R20) says that the difference of
    the args rotates `w` onto `z` when the norms agree. `cos_elbow` (R21–R23, R8) and `norm_reach` (R24, R25, R5)
    prove that they agree; this is where the ring is used. Chain the facts with `.trans` (R26), then compare
    real and imaginary parts (R27).
H3. fk_sq: `linear_combination l1 ^ 2 * Real.sin_sq_add_cos_sq θ1 + l2 ^ 2 * Real.sin_sq_add_cos_sq (θ1 + θ2)`.
    workspace: `nlinarith [Real.neg_one_le_cos θ2]` and `nlinarith [Real.cos_le_one θ2]`, with `hp` in context.
    rotate_onto: `nth_rewrite 2 [← Complex.norm_mul_exp_arg_mul_I w]`, then
      `rw [mul_left_comm, ← Complex.exp_add, sub_add_cancel, h, Complex.norm_mul_exp_arg_mul_I]`.
    norm_reach: `rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]`, and at the end
      `linear_combination l2 ^ 2 * Real.sin_sq_add_cos_sq (elbow l1 l2 x y) + hc`.
    fk_ik: `have h := (fk_complex l1 l2 (shoulder l1 l2 x y) (elbow l1 l2 x y)).trans hrot`, then
      `refine Prod.ext ?_ ?_` and `simpa using congrArg Complex.re h` (the second goal with `Complex.im`).
-/
