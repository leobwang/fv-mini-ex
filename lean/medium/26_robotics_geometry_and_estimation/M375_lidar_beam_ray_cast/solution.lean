/- M375 | A simulated LiDAR beam returns the first hit | 20 min | ray casting, Option, if-then-else, split_ifs, Real.sqrt, complex norm, linear_combination, linarith, mathlib
GOAL
  A LiDAR at `p : ℂ` sends a beam along `u : ℂ` with `‖u‖ = 1`: its point at range `s ≥ 0` is `p + s * u`. Prove
  its distance formula, then that `castCircle p u c r` returns `some d` for the first hit (at range `d`) on the circle
  with centre `c` and radius `r > 0`, and `none` for a miss. The sensor is outside; noise and range limits are excluded.

GUIDE
  Entries R1–R28: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open ComplexConjugate

namespace M375

-- `closest`: the range at which the beam's line passes nearest to `c`.
-- `disc`: `r²` minus the squared distance from `c` to that line.
-- BEGIN SPEC
noncomputable def closest (p u c : ℂ) : ℝ := (conj u * (c - p)).re

noncomputable def disc (p u c : ℂ) (r : ℝ) : ℝ := closest p u c ^ 2 - (‖p - c‖ ^ 2 - r ^ 2)

noncomputable def castCircle (p u c : ℂ) (r : ℝ) : Option ℝ :=
  if 0 ≤ disc p u c r ∧ 0 < closest p u c then
    some (closest p u c - Real.sqrt (disc p u c r))
  else none
-- END SPEC

/- SKELETON · beam_dist_sq
  1. Write `‖u‖ = 1` in coordinates:                                        R1
       hu2 : u.re * u.re + u.im * u.im = 1        proof: R2 → R3 → rw [hu], R4
  2. Unfold `closest` and turn both squared norms into coordinates:         R5
  3. Compute the real and imaginary parts of the sums and products:         R6
       left: an equation in the coordinates of p, u, c and in s. The two sides differ
       by s² · (u.re * u.re + u.im * u.im - 1)
  4. Close it with that multiple of hu2:                                    R7
-/
-- BEGIN SPEC
theorem beam_dist_sq (p u c : ℂ) (s : ℝ) (hu : ‖u‖ = 1) :
    ‖p + s * u - c‖ ^ 2 = s ^ 2 - 2 * s * closest p u c + ‖p - c‖ ^ 2 :=
-- END SPEC
  by
    have hu2 : u.re * u.re + u.im * u.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hu, one_pow]
    simp only [closest, Complex.sq_norm, Complex.normSq_apply]
    simp
    linear_combination s ^ 2 * hu2

/- SKELETON · castCircle_sound
  Below, b is `closest p u c`, D is `disc p u c r`, w is `√D` (write them out in Lean).
  1. Prepare two facts:
       hq : r ^ 2 < ‖p - c‖ ^ 2                   the sensor is outside      R8
       hdef : D = b ^ 2 - (‖p - c‖ ^ 2 - r ^ 2)   the definition of disc     R9
  2. Unfold `castCircle` in `h` and split its `if`. One goal is left:       R10 → R11
  3. Take the condition apart (hD : 0 ≤ D, hb : 0 < b), then turn `h` into
     `b - w = d` and replace `d` everywhere:                                R12, R13 → R14
  4. Two facts about the root, h0 : 0 ≤ w and h2 : w ^ 2 = D:               R15, R16
  5. Split the three claims:                                                R17
       0 < b - w           turn it into D < b ^ 2, then use hdef and hq     R18 → R19 → R20
       the hit             square both sides, use beam_dist_sq, then h2
                           and hdef                                         R21 → R22 → R20
       nothing before it   take s; square, use beam_dist_sq                 R23, R24 → R22
                           left: ⊢ r ^ 2 < s ^ 2 - 2 * s * b + ‖p - c‖ ^ 2
                           By h2 and hdef this is 0 < (b - w - s) * (b + w - s):
                           prove hs2 : s < b + w (from h0), then use the
                           product                                           R1, R20 → R25
-/
-- BEGIN SPEC
theorem castCircle_sound (p u c : ℂ) (r d : ℝ) (hu : ‖u‖ = 1) (hr : 0 < r) (hout : r < ‖p - c‖)
    (h : castCircle p u c r = some d) :
    0 < d ∧ ‖p + d * u - c‖ = r ∧ ∀ s : ℝ, 0 ≤ s → s < d → r < ‖p + s * u - c‖ :=
-- END SPEC
  by
    have hq : r ^ 2 < ‖p - c‖ ^ 2 := (sq_lt_sq₀ hr.le (norm_nonneg _)).2 hout
    have hdef : disc p u c r = closest p u c ^ 2 - (‖p - c‖ ^ 2 - r ^ 2) := rfl
    simp only [castCircle] at h
    split_ifs at h with hc
    obtain ⟨hD, hb⟩ := hc
    rw [Option.some.injEq] at h
    subst h
    have h0 := Real.sqrt_nonneg (disc p u c r)
    have h2 := Real.sq_sqrt hD
    refine ⟨?_, ?_, ?_⟩
    · rw [sub_pos, Real.sqrt_lt' hb]
      linarith
    · rw [← sq_eq_sq₀ (norm_nonneg _) hr.le, beam_dist_sq _ _ _ _ hu]
      linarith
    · intro s hs hsd
      rw [← sq_lt_sq₀ hr.le (norm_nonneg _), beam_dist_sq _ _ _ _ hu]
      have hs2 : s < closest p u c + √(disc p u c r) := by linarith
      -- WHY: `linarith` does not multiply hypotheses, so hand it the product of the two factors.
      linarith [mul_pos (sub_pos.2 hsd) (sub_pos.2 hs2)]

/- SKELETON · castCircle_complete
  b and D are as above.
  1. The same facts hq and hdef (a `have` belongs to one proof only):       R8, R9
  2. Take the range s, square the goal, use beam_dist_sq:                   R23, R24 → R22
       left: ⊢ r ^ 2 < s ^ 2 - 2 * s * b + ‖p - c‖ ^ 2
  3. Unfold `castCircle` in `h`, split its `if`. One goal is left:          R10 → R11
  4. The condition failed: turn its negation into D < 0 ∨ b ≤ 0, split:     R26 → R27
  5. D < 0   the line misses the circle. The goal's difference is
             (s - b) ^ 2 - D: use that square, and hdef                     R28
     b ≤ 0   the circle is behind the sensor. Use hq, s ^ 2 ≥ 0 and
             s * -b ≥ 0                                                     R28
-/
-- BEGIN SPEC
theorem castCircle_complete (p u c : ℂ) (r : ℝ) (hu : ‖u‖ = 1) (hr : 0 < r) (hout : r < ‖p - c‖)
    (h : castCircle p u c r = none) :
    ∀ s : ℝ, 0 ≤ s → r < ‖p + s * u - c‖ :=
-- END SPEC
  by
    have hq : r ^ 2 < ‖p - c‖ ^ 2 := (sq_lt_sq₀ hr.le (norm_nonneg _)).2 hout
    have hdef : disc p u c r = closest p u c ^ 2 - (‖p - c‖ ^ 2 - r ^ 2) := rfl
    intro s hs
    rw [← sq_lt_sq₀ hr.le (norm_nonneg _), beam_dist_sq _ _ _ _ hu]
    simp only [castCircle] at h
    split_ifs at h with hc
    rw [not_and_or, not_le, not_lt] at hc
    rcases hc with hD | hb
    · linarith [sq_nonneg (s - closest p u c)]
    · linarith [mul_nonneg hs (neg_nonneg.2 hb), sq_nonneg s]

end M375

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Squared distance along the beam is a quadratic in the range: `s² - 2sb + ‖p - c‖²`, with `b` the
    closest range. Prove that first. Then both other theorems compare this quadratic with `r²`, and
    `castCircle` returns its smaller root.
H2. Formula: go to coordinates (R5, R6) and use `‖u‖ = 1` once (R7). Sound and complete: split the `if`
    in `h` (R10, R11), square the goal (R21 or R24), rewrite with `beam_dist_sq` (R22), and give `linarith`
    the one product or square it needs (R25, R28).
H3. Formula: after `simp only [closest, Complex.sq_norm, Complex.normSq_apply]` and `simp`, finish with
    `linear_combination s ^ 2 * hu2`. First hit: `linarith [mul_pos (sub_pos.2 hsd) (sub_pos.2 hs2)]`.
    Miss: `linarith [sq_nonneg (s - closest p u c)]`, and when `b ≤ 0`:
    `linarith [mul_nonneg hs (neg_nonneg.2 hb), sq_nonneg s]`.
-/
