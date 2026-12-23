/- E190 | Newton's restitution law for a 1-D impulse collision | 2-3 min | noncomputable def, let, Prod projections, simp only, field_simp, ring, mathlib
GOAL
  Two bodies on a line, with masses `m1, m2 > 0` and velocities `v1, v2`, collide. The collision is an
  impulse `j` (an instantaneous change of momentum): body 1 loses `j`, body 2 gains `j`. `collide` returns the
  two velocities just after it, as a pair. It uses `j = (1 + e) * μ * (v1 - v2)`, where
  `μ = m1 * m2 / (m1 + m2)` is the reduced mass and `e` is the coefficient of restitution (`e = 0`: the bodies
  move on together; `e = 1`: elastic, no energy lost). Prove Newton's restitution law: the relative velocity
  (body 2 minus body 1) after the impact is `-e` times the relative velocity before it.

GUIDE
  Entries R1–R4: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E190

-- BEGIN SPEC
noncomputable def collide (m1 m2 e v1 v2 : ℝ) : ℝ × ℝ :=
  let j := (1 + e) * (m1 * m2 / (m1 + m2)) * (v1 - v2)
  (v1 - j / m1, v2 + j / m2)
-- END SPEC

/- SKELETON · restitution_law
  1. Unfold `collide`; the same step puts `j` in place and reads `.1`, `.2`:   R1, R2
       v2 + (1 + e) * (m1 * m2 / (m1 + m2)) * (v1 - v2) / m2 -
         (v1 - (1 + e) * (m1 * m2 / (m1 + m2)) * (v1 - v2) / m1) = -e * (v2 - v1)
  2. Clear the denominators `m1`, `m2`, `m1 + m2`; `h1`, `h2` allow it:        R3
       v2 * (m1 + m2) + (1 + e) * m1 * (v1 - v2) -
         ((m1 + m2) * v1 - (1 + e) * m2 * (v1 - v2)) = -(e * (m1 + m2) * (v2 - v1))
  3. No fraction is left, so this is a polynomial identity:                    R4
-/
-- BEGIN SPEC
theorem restitution_law (m1 m2 e v1 v2 : ℝ) (h1 : 0 < m1) (h2 : 0 < m2) :
    (collide m1 m2 e v1 v2).2 - (collide m1 m2 e v1 v2).1 = -e * (v2 - v1) :=
-- END SPEC
  by
    simp only [collide]
    field_simp
    ring

end E190

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The physics is all inside `collide`. Once it is unfolded (R1, R2), only algebra with fractions is left.
H2. Do not expand by hand. Clear the denominators first (R3), which needs the masses to be positive, then
    prove the polynomial identity that is left (R4).
H3. The first step is `simp only [collide]`. R3 and R4 are one bare tactic call each.
-/
