/- M395 | Impulse collisions conserve momentum and never create energy | 10-15 min | impulse collision, restitution, field_simp, positivity, nlinarith, mul_eq_zero, mathlib [R62]
GOAL
  Two bodies on a line (masses `m1, m2 > 0`, velocities `v1, v2`) collide with restitution `e` (0: they stick,
  1: perfect bounce); `collide` applies the impulse `j`, and `KE` is kinetic energy. Prove: momentum is unchanged;
  for `0 ≤ e ≤ 1` energy never grows; for `0 ≤ e` it is conserved exactly when `e = 1` or `v1 = v2`.

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M395

-- BEGIN SPEC
noncomputable def collide (m1 m2 e v1 v2 : ℝ) : ℝ × ℝ :=
  let j := (1 + e) * (m1 * m2 / (m1 + m2)) * (v1 - v2)
  (v1 - j / m1, v2 + j / m2)

noncomputable def KE (m1 m2 : ℝ) (p : ℝ × ℝ) : ℝ :=
  m1 * p.1 ^ 2 / 2 + m2 * p.2 ^ 2 / 2
-- END SPEC

/- SKELETON · collide_momentum
  1. Unfold `collide`, so that both velocities are formulas:               R1
  2. Clear the denominators `m1`, `m2`, `m1 + m2`:                         R2
  3. Close the polynomial identity:                                        `ring`
-/
-- BEGIN SPEC
theorem collide_momentum (m1 m2 e v1 v2 : ℝ) (h1 : 0 < m1) (h2 : 0 < m2) :
    m1 * (collide m1 m2 e v1 v2).1 + m2 * (collide m1 m2 e v1 v2).2 = m1 * v1 + m2 * v2 :=
-- END SPEC
  by
    simp only [collide]
    field_simp
    ring

/-- The energy lost in the impact, in closed form. -/
theorem energy_loss (m1 m2 e v1 v2 : ℝ) (h1 : 0 < m1) (h2 : 0 < m2) :
    KE m1 m2 (v1, v2) - KE m1 m2 (collide m1 m2 e v1 v2)
      = (1 - e ^ 2) / 2 * (m1 * m2 / (m1 + m2)) * (v1 - v2) ^ 2 := by
  simp only [KE, collide]
  field_simp
  ring

/- SKELETON · collide_energy_le
  1. State your own lemma ABOVE this theorem (the next theorem needs it too). It is an equation:
       energy before - energy after
         = (a factor in `e` only) * (m1 * m2 / (m1 + m2)) * (v1 - v2) ^ 2
     Find the factor: it is quadratic in `e`, 1/2 at `e = 0`, and 0 at both `e = 1` and `e = -1`
     (at `e = -1` the impulse `j` is 0).
       proof: unfold `KE` and `collide`, then as in `collide_momentum`      R1 → R2 → `ring`
  2. Add the lemma, applied to this theorem's variables, as a fact:         `have`
  3. Prove that the factor in `e` is ≥ 0, as a fact of its own:             R3
  4. Prove that the whole right side is ≥ 0:                                R4
  5. Combine the facts of steps 2 and 4:                                    R5
-/
-- BEGIN SPEC
theorem collide_energy_le (m1 m2 e v1 v2 : ℝ) (h1 : 0 < m1) (h2 : 0 < m2)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    KE m1 m2 (collide m1 m2 e v1 v2) ≤ KE m1 m2 (v1, v2) :=
-- END SPEC
  by
    have hl := energy_loss m1 m2 e v1 v2 h1 h2
    -- WHY: `positivity` cannot see through a subtraction; it needs this fact in the context.
    have he : 0 ≤ 1 - e ^ 2 := by nlinarith
    have hn : 0 ≤ (1 - e ^ 2) / 2 * (m1 * m2 / (m1 + m2)) * (v1 - v2) ^ 2 := by positivity
    linarith

/- SKELETON · collide_energy_eq_iff
  1. Add your lemma from `collide_energy_le` as a fact:                     `have`
  2. Split the `↔` into two implications:                                   R6
  3. (→) Equal energies: the right side of your lemma is 0:                 `have`, R5
       a product is 0 → one of its factors is 0, one goal per factor       R7 → R8
         the factor in `e`:       choose `e = 1`; it needs `0 ≤ e`          R12 (`left`) → R3
         the reduced mass:        it is not 0, a contradiction              R9
         `(v1 - v2) ^ 2`:         choose `v1 = v2`                          R12 (`right`) → R10 → R11
  4. (←) Substitute each case into your lemma; its right side becomes 0:    R13, then R5
-/
-- BEGIN SPEC
theorem collide_energy_eq_iff (m1 m2 e v1 v2 : ℝ) (h1 : 0 < m1) (h2 : 0 < m2)
    (he0 : 0 ≤ e) :
    KE m1 m2 (collide m1 m2 e v1 v2) = KE m1 m2 (v1, v2) ↔ e = 1 ∨ v1 = v2 :=
-- END SPEC
  by
    have hl := energy_loss m1 m2 e v1 v2 h1 h2
    constructor
    · intro h
      have h0 : (1 - e ^ 2) / 2 * (m1 * m2 / (m1 + m2)) * (v1 - v2) ^ 2 = 0 := by linarith
      rw [mul_eq_zero, mul_eq_zero] at h0
      rcases h0 with (he | hm) | hv
      · left
        nlinarith  -- WHY: `e ^ 2 = 1` alone also allows `e = -1`; `he0` rules it out.
      · have hm' : m1 * m2 / (m1 + m2) ≠ 0 := by positivity
        exact absurd hm hm'
      · right
        rw [sq_eq_zero_iff] at hv
        rw [sub_eq_zero] at hv
        exact hv
    · rintro (rfl | rfl)
      · linarith
      · linarith

end M395

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not attack the inequality directly: compute the energy that is lost. A loss written as a product
    of nonnegative factors gives both `≤` and the equality case.
H2. The factor in `e` is `(1 - e ^ 2) / 2`. The lemma is
    `KE m1 m2 (v1, v2) - KE m1 m2 (collide m1 m2 e v1 v2)`
    `  = (1 - e ^ 2) / 2 * (m1 * m2 / (m1 + m2)) * (v1 - v2) ^ 2`, for `0 < m1` and `0 < m2` (R1, R2, `ring`).
H3. Lemma: `simp only [KE, collide]; field_simp; ring`.
    `≤`: `have he : 0 ≤ 1 - e ^ 2 := by nlinarith` (R3), then `positivity` (R4) proves that the loss is
    ≥ 0, and `linarith` (R5) finishes.
    `↔`: with `h0 : loss = 0`, `rw [mul_eq_zero, mul_eq_zero] at h0` and
    `rcases h0 with (he | hm) | hv` (R7, R8); then `left; nlinarith` in the first case (R12, R3).
-/
