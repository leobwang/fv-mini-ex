/- M374 | Differential-drive arc odometry solves the unicycle model | 15-20 min | HasDerivAt, chain rule, congr_deriv, field_simp, linear_combination, sin and cos, mathlib
GOAL
  A differential-drive robot has two wheels of radius `r`, a distance `b` (the track width) apart, that
  spin at `ωR` (right) and `ωL` (left). Its forward speed is `linVel = r(ωR + ωL)/2` and its turn rate is
  `angVel = r(ωR - ωL)/b`. Arc odometry holds a speed `v` and a turn rate `ω` constant for a time `s`,
  starts at position `(x0, y0)` with heading `θ0` (radians, counterclockwise from the x axis), and
  predicts the pose `(arcX, arcY, arcθ)`. Prove:
  (1) the arc satisfies the unicycle equations `x' = v cos θ`, `y' = v sin θ`, `θ' = ω` at every time `t`;
  (2) it stays on the circle of squared radius `(v/ω)²` about the turning centre
      `(x0 - (v/ω) sin θ0, y0 + (v/ω) cos θ0)`;
  (3) for any motion with those equations at time `t`, for `v = linVel` and `ω = angVel`, the ground
      contact points of the wheels, `b/2` to the right and to the left of `(x, y)`, move along the heading
      at speeds `r ωR` and `r ωL`: the wheels roll without slipping. So the pair `(v, ω)`, called the
      twist, determines both ground speeds `r ωR` and `r ωL`.
  Excluded: straight-line driving (`ω = 0`) in the arc formulas; that the arc is the only solution;
  masses and forces.

GUIDE
  Entries R1–R18: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Real

namespace M374

-- BEGIN SPEC
noncomputable def linVel (r ωR ωL : ℝ) : ℝ := r * (ωR + ωL) / 2
noncomputable def angVel (r b ωR ωL : ℝ) : ℝ := r * (ωR - ωL) / b

def arcθ (θ0 ω s : ℝ) : ℝ := θ0 + ω * s
noncomputable def arcX (x0 θ0 v ω s : ℝ) : ℝ := x0 + v / ω * (sin (arcθ θ0 ω s) - sin θ0)
noncomputable def arcY (y0 θ0 v ω s : ℝ) : ℝ := y0 - v / ω * (cos (arcθ θ0 ω s) - cos θ0)
-- END SPEC

/- SKELETON · arc_solves_unicycle
  1. The heading first, because x and y are built from it:                  R1
       hθ : HasDerivAt (arcθ θ0 ω) ω t
       proof: build `h : HasDerivAt (fun x => θ0 + ω * x) (ω * 1) t`         R3 → R4 → R5
              hand it to the goal; `ω * 1 = ω` is left                      R10, R11, R14
  2. Split the three claims; the third one is `hθ`:                         R2
  3. x: extend `hθ` step by step to the formula of `arcX`:                  R8 → R6 → R4 → R5
       hand it to the goal; an equation between the two derivatives is left R10, R11
         v / ω * (cos (arcθ θ0 ω t) * ω) = v * cos (arcθ θ0 ω t)
       cancel `ω` (this closes it)                                          R12
  4. y: the same with `cos`; the outer step is now `y0 - …`:                R9 → R6 → R4 → R7
       then as in step 3                                                    R10, R11, R12
-/
-- BEGIN SPEC
theorem arc_solves_unicycle (x0 y0 θ0 v ω t : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (arcX x0 θ0 v ω) (v * cos (arcθ θ0 ω t)) t ∧
    HasDerivAt (arcY y0 θ0 v ω) (v * sin (arcθ θ0 ω t)) t ∧
    HasDerivAt (arcθ θ0 ω) ω t :=
-- END SPEC
  by
    have hθ : HasDerivAt (arcθ θ0 ω) ω t := by
      have h := ((hasDerivAt_id' t).const_mul ω).const_add θ0
      refine h.congr_deriv ?_
      ring
    refine ⟨?_, ?_, hθ⟩
    · have h := ((hθ.sin.sub_const (sin θ0)).const_mul (v / ω)).const_add x0
      refine h.congr_deriv ?_
      field_simp
    · have h := ((hθ.cos.sub_const (cos θ0)).const_mul (v / ω)).const_sub y0
      refine h.congr_deriv ?_
      field_simp

/- SKELETON · arc_on_turning_circle
  1. The x offset from the centre is one product:                           R1
       hx : arcX x0 θ0 v ω s - (x0 - v / ω * sin θ0) = v / ω * sin (arcθ θ0 ω s)
       proof: unfold only `arcX`, then algebra                              R13 → R14
  2. The y offset likewise, with `cos` and a minus sign:                    R1, R13 → R14
       hy : arcY y0 θ0 v ω s - (y0 + v / ω * cos θ0) = -(v / ω * cos (arcθ θ0 ω s))
  3. Substitute both offsets:                                               rw [hx, hy]
  4. What is left is a multiple of `sin² + cos² = 1`:                       R16, R15
-/
-- BEGIN SPEC
theorem arc_on_turning_circle (x0 y0 θ0 v ω s : ℝ) :
    (arcX x0 θ0 v ω s - (x0 - v / ω * sin θ0)) ^ 2 +
      (arcY y0 θ0 v ω s - (y0 + v / ω * cos θ0)) ^ 2 = (v / ω) ^ 2 :=
-- END SPEC
  by
    have hx : arcX x0 θ0 v ω s - (x0 - v / ω * sin θ0) = v / ω * sin (arcθ θ0 ω s) := by
      simp only [arcX]
      ring
    have hy : arcY y0 θ0 v ω s - (y0 + v / ω * cos θ0) = -(v / ω * cos (arcθ θ0 ω s)) := by
      simp only [arcY]
      ring
    rw [hx, hy]
    linear_combination (v / ω) ^ 2 * sin_sq_add_cos_sq (arcθ θ0 ω s)

/- SKELETON · wheels_roll
  1. Get both ground speeds from the twist, before any calculus:            R1, R1
       hR : linVel r ωR ωL + b / 2 * angVel r b ωR ωL = r * ωR
       hL : linVel r ωR ωL - b / 2 * angVel r b ωR ωL = r * ωL
       proof of each: unfold, clear the denominators, algebra               R13 → R12 → R14
  2. Differentiate the two offset terms once (all four claims use them):    R1, R1
       hs, for `b / 2 * sin (θ s)`:                                         R8 → R4
       hc, for `b / 2 * cos (θ s)`:                                         R9 → R4
  3. Split into four claims:                                                R2
  4. In each: add or subtract `hx` or `hy` with `hs` or `hc`:               R17 or R18
       hand it to the goal; an equation between derivatives is left         R10
       it is a multiple of `hR` (right wheel) or `hL` (left wheel)          R15
-/
-- BEGIN SPEC
theorem wheels_roll (r b ωR ωL t : ℝ) (hb : 0 < b) (x y θ : ℝ → ℝ)
    (hx : HasDerivAt x (linVel r ωR ωL * cos (θ t)) t)
    (hy : HasDerivAt y (linVel r ωR ωL * sin (θ t)) t)
    (hθ : HasDerivAt θ (angVel r b ωR ωL) t) :
    HasDerivAt (fun s => x s + b / 2 * sin (θ s)) (r * ωR * cos (θ t)) t ∧
    HasDerivAt (fun s => y s - b / 2 * cos (θ s)) (r * ωR * sin (θ t)) t ∧
    HasDerivAt (fun s => x s - b / 2 * sin (θ s)) (r * ωL * cos (θ t)) t ∧
    HasDerivAt (fun s => y s + b / 2 * cos (θ s)) (r * ωL * sin (θ t)) t :=
-- END SPEC
  by
    have hR : linVel r ωR ωL + b / 2 * angVel r b ωR ωL = r * ωR := by
      simp only [linVel, angVel]
      field_simp
      ring
    have hL : linVel r ωR ωL - b / 2 * angVel r b ωR ωL = r * ωL := by
      simp only [linVel, angVel]
      field_simp
      ring
    have hs := hθ.sin.const_mul (b / 2)
    have hc := hθ.cos.const_mul (b / 2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (hx.add hs).congr_deriv ?_
      linear_combination cos (θ t) * hR
    · refine (hy.sub hc).congr_deriv ?_
      linear_combination sin (θ t) * hR
    · refine (hx.sub hs).congr_deriv ?_
      linear_combination cos (θ t) * hL
    · refine (hy.add hc).congr_deriv ?_
      linear_combination sin (θ t) * hL

end M374

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not attack `HasDerivAt` goals from the goal side. Build the derivative fact forward, from the
    inside of the formula outwards (R3–R9, R17, R18). It has the right function but an unsimplified
    derivative, and R10 turns that mismatch into an ordinary equation between real numbers.
H2. Arc: heading first, then `hθ.sin…` for x and `hθ.cos…` for y; R12 cancels `ω`. Circle: simplify each
    offset with its own `have`, and only then square. Wheels: prove `v + (b/2) ω = r ωR` and
    `v - (b/2) ω = r ωL` first; each derivative equation is one of them times a sine or cosine.
H3. x: `have h := ((hθ.sin.sub_const (sin θ0)).const_mul (v / ω)).const_add x0`, then
    `refine h.congr_deriv ?_`, then `field_simp`. For y use `hθ.cos`, `cos θ0` and `.const_sub y0`.
    Circle, last line: `linear_combination (v / ω) ^ 2 * sin_sq_add_cos_sq (arcθ θ0 ω s)`.
    Wheels, first claim: `refine (hx.add hs).congr_deriv ?_`, then `linear_combination cos (θ t) * hR`.
-/
