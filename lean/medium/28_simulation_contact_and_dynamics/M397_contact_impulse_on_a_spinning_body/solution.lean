/- M397 | Contact impulse on a spinning planar body: effective mass | 15-20 min | rigid body, contact impulse, effective mass, structure, field_simp, linear_combination, positivity, div_nonneg, nlinarith, mathlib
GOAL
  A rigid body moves in the plane: mass `m > 0`, moment of inertia `I > 0`, and a `Twist` `t` (velocity `vx, vy`
  of the center of mass, angular velocity `ω`). It hits a fixed frictionless surface at the point `(rx, ry)`,
  measured from the center of mass; `(nx, ny)` is the unit normal, pointing away from the surface. `vn` is the
  normal velocity of that point (`< 0`: moving in), `impulse` the normal impulse for restitution `e`, `hit` the
  twist after the impact, `KE` the kinetic energy. Prove: the angular momentum about the contact point is
  unchanged; `vn` becomes `-e * vn`; for `0 ≤ e` a body that moves in is pushed, never pulled; for `0 ≤ e ≤ 1`
  the energy never grows.
BANNED: grind, try?

GUIDE
  Entries R1–R7: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M397

-- BEGIN SPEC
/-- Planar velocity state: velocity of the center of mass, and angular velocity (counterclockwise). -/
structure Twist where
  vx : ℝ
  vy : ℝ
  ω : ℝ

/-- The 2-D cross product `r × n`: the lever arm of a force along `n` applied at `r`. -/
def cross2 (rx ry nx ny : ℝ) : ℝ :=
  rx * ny - ry * nx

/-- Normal velocity of the body's contact point; the spin adds `(-ω * ry, ω * rx)` to its velocity. -/
def vn (rx ry nx ny : ℝ) (t : Twist) : ℝ :=
  (t.vx - t.ω * ry) * nx + (t.vy + t.ω * rx) * ny

/-- Inverse effective mass: how much `vn` changes per unit of normal impulse. -/
noncomputable def invMass (m I rx ry nx ny : ℝ) : ℝ :=
  1 / m + cross2 rx ry nx ny ^ 2 / I

/-- The normal impulse that the surface applies to the body. -/
noncomputable def impulse (m I e rx ry nx ny : ℝ) (t : Twist) : ℝ :=
  -(1 + e) * vn rx ry nx ny t / invMass m I rx ry nx ny

/-- The twist after the impact. -/
noncomputable def hit (m I e rx ry nx ny : ℝ) (t : Twist) : Twist :=
  let j := impulse m I e rx ry nx ny t
  ⟨t.vx + j / m * nx, t.vy + j / m * ny, t.ω + j / I * cross2 rx ry nx ny⟩

/-- Kinetic energy: translation plus rotation. -/
noncomputable def KE (m I : ℝ) (t : Twist) : ℝ :=
  m * (t.vx ^ 2 + t.vy ^ 2) / 2 + I * t.ω ^ 2 / 2
-- END SPEC

/- SKELETON · contact_moment_unchanged
  1. Unfold `hit` and `cross2`. Leave `impulse` folded: its value does not matter here.   R1
  2. Clear the denominators `m` and `I`:                                                  R2
  3. Close the polynomial identity:                                                       `ring`
-/
-- BEGIN SPEC
theorem contact_moment_unchanged (m I e rx ry nx ny : ℝ) (t : Twist) (hm : 0 < m) (hI : 0 < I) :
    I * (hit m I e rx ry nx ny t).ω
        - m * cross2 rx ry (hit m I e rx ry nx ny t).vx (hit m I e rx ry nx ny t).vy
      = I * t.ω - m * cross2 rx ry t.vx t.vy :=
-- END SPEC
  by
    simp only [hit, cross2]
    field_simp
    ring

/-- (i) The inverse effective mass is positive, even when the lever arm is 0. -/
theorem invMass_pos (m I rx ry nx ny : ℝ) (hm : 0 < m) (hI : 0 < I) :
    0 < invMass m I rx ry nx ny := by
  simp only [invMass]
  positivity

/-- (ii) The impulse changes the normal contact velocity by `impulse * invMass`. -/
theorem vn_hit (m I e rx ry nx ny : ℝ) (t : Twist) (hn : nx ^ 2 + ny ^ 2 = 1) :
    vn rx ry nx ny (hit m I e rx ry nx ny t)
      = vn rx ry nx ny t + impulse m I e rx ry nx ny t * invMass m I rx ry nx ny := by
  simp only [hit, vn, invMass, cross2]
  -- WHY: `ring` cannot use `hn`. The sides differ by `j / m * (nx ^ 2 + ny ^ 2 - 1)`.
  linear_combination (impulse m I e rx ry nx ny t / m) * hn

/-- (iii) The defining property of the impulse. -/
theorem impulse_mul_invMass (m I e rx ry nx ny : ℝ) (t : Twist) (hm : 0 < m) (hI : 0 < I) :
    impulse m I e rx ry nx ny t * invMass m I rx ry nx ny = -(1 + e) * vn rx ry nx ny t := by
  have hk := invMass_pos m I rx ry nx ny hm hI
  simp only [impulse]
  field_simp

/- SKELETON · restitution_law
  1. Prove three lemmas ABOVE this theorem, in the same namespace (the later theorems need (i) too).
     Copy these statements:
       (i)   theorem invMass_pos (m I rx ry nx ny : ℝ) (hm : 0 < m) (hI : 0 < I) :
                 0 < invMass m I rx ry nx ny                                              R1 → R4
       (ii)  theorem vn_hit (m I e rx ry nx ny : ℝ) (t : Twist) (hn : nx ^ 2 + ny ^ 2 = 1) :
                 vn rx ry nx ny (hit m I e rx ry nx ny t)
                   = vn rx ry nx ny t + impulse m I e rx ry nx ny t * invMass m I rx ry nx ny
             unfold everything except `impulse`                                           R1
             the two sides differ by a multiple of `nx ^ 2 + ny ^ 2 - 1`: find the multiplier   R3
       (iii) theorem impulse_mul_invMass (m I e rx ry nx ny : ℝ) (t : Twist) (hm : 0 < m) (hI : 0 < I) :
                 impulse m I e rx ry nx ny t * invMass m I rx ry nx ny = -(1 + e) * vn rx ry nx ny t
             add (i) as a fact (`have`), unfold only `impulse`, then cancel               R1 → R2
  2. Rewrite with (ii), then with (iii):                                                  `rw`
       ⊢ vn rx ry nx ny t + -(1 + e) * vn rx ry nx ny t = -e * vn rx ry nx ny t
  3. Close it:                                                                            `ring`
-/
-- BEGIN SPEC
theorem restitution_law (m I e rx ry nx ny : ℝ) (t : Twist) (hm : 0 < m) (hI : 0 < I)
    (hn : nx ^ 2 + ny ^ 2 = 1) :
    vn rx ry nx ny (hit m I e rx ry nx ny t) = -e * vn rx ry nx ny t :=
-- END SPEC
  by
    rw [vn_hit m I e rx ry nx ny t hn, impulse_mul_invMass m I e rx ry nx ny t hm hI]
    ring

/- SKELETON · impulse_nonneg
  1. Add your lemma (i) as a fact:                                                        `have`
  2. Unfold only `impulse`, so that the goal is `0 ≤ (a product) / invMass …`:            R1
  3. Split the quotient into numerator and denominator:                                   R5
       ⊢ 0 ≤ -(1 + e) * vn rx ry nx ny t                                                  R6
       ⊢ 0 ≤ invMass m I rx ry nx ny                                                      R4
-/
-- BEGIN SPEC
theorem impulse_nonneg (m I e rx ry nx ny : ℝ) (t : Twist) (hm : 0 < m) (hI : 0 < I)
    (he0 : 0 ≤ e) (hv : vn rx ry nx ny t ≤ 0) :
    0 ≤ impulse m I e rx ry nx ny t :=
-- END SPEC
  by
    have hk := invMass_pos m I rx ry nx ny hm hI
    simp only [impulse]
    apply div_nonneg
    · nlinarith
    · positivity

/-- The change of energy, as a quadratic in the impulse. -/
theorem energy_change (m I e rx ry nx ny : ℝ) (t : Twist) (hm : 0 < m) (hI : 0 < I)
    (hn : nx ^ 2 + ny ^ 2 = 1) :
    KE m I (hit m I e rx ry nx ny t) - KE m I t
      = impulse m I e rx ry nx ny t * vn rx ry nx ny t
        + impulse m I e rx ry nx ny t ^ 2 * invMass m I rx ry nx ny / 2 := by
  simp only [KE, hit, vn, invMass, cross2]
  field_simp
  linear_combination (impulse m I e rx ry nx ny t ^ 2 * I) * hn

/- SKELETON · hit_energy_le
  1. Prove one more lemma ABOVE this theorem, an equation for the change of energy:
       theorem energy_change (m I e rx ry nx ny : ℝ) (t : Twist) (hm : 0 < m) (hI : 0 < I)
           (hn : nx ^ 2 + ny ^ 2 = 1) :
           KE m I (hit m I e rx ry nx ny t) - KE m I t
             = impulse m I e rx ry nx ny t * vn rx ry nx ny t
               + impulse m I e rx ry nx ny t ^ 2 * invMass m I rx ry nx ny / (a number)
     Find the number: at `e = 1` the energy does not change, and there `impulse * invMass = -2 * (vn before)`.
       unfold everything except `impulse`, and clear the denominators                     R1 → R2
       again a multiple of `nx ^ 2 + ny ^ 2 - 1` is left over                             R3
  2. In the theorem, add lemma (i) and the energy lemma as facts:                         `have`
  3. Rewrite the right side of the energy lemma, as a second equation (a `have`):
       … = -((1 - e ^ 2) * vn rx ry nx ny t ^ 2 / (2 * invMass m I rx ry nx ny))
       unfold only `impulse`                                                              R1 → R2 → `ring`
  4. Prove `0 ≤ 1 - e ^ 2`, then that the whole quotient is ≥ 0:                          R6, then R4
  5. Combine the two equations and the sign:                                              R7
-/
-- BEGIN SPEC
theorem hit_energy_le (m I e rx ry nx ny : ℝ) (t : Twist) (hm : 0 < m) (hI : 0 < I)
    (hn : nx ^ 2 + ny ^ 2 = 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    KE m I (hit m I e rx ry nx ny t) ≤ KE m I t :=
-- END SPEC
  by
    have hk := invMass_pos m I rx ry nx ny hm hI
    have hd := energy_change m I e rx ry nx ny t hm hI hn
    have hl : impulse m I e rx ry nx ny t * vn rx ry nx ny t
          + impulse m I e rx ry nx ny t ^ 2 * invMass m I rx ry nx ny / 2
        = -((1 - e ^ 2) * vn rx ry nx ny t ^ 2 / (2 * invMass m I rx ry nx ny)) := by
      simp only [impulse]
      field_simp
      ring
    -- WHY: `positivity` cannot see through a subtraction; it needs this fact in the context.
    have he : 0 ≤ 1 - e ^ 2 := by nlinarith
    have hs : 0 ≤ (1 - e ^ 2) * vn rx ry nx ny t ^ 2 / (2 * invMass m I rx ry nx ny) := by positivity
    linarith

end M397

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep `impulse` folded as long as you can: call it `j`. Everything the impact does is linear or quadratic
    in `j`, and `hn` is needed only to replace `nx ^ 2 + ny ^ 2` by 1. The value of `j` enters through one
    fact, `j * invMass = -(1 + e) * vn`.
H2. With `j := impulse m I e rx ry nx ny t` and `k := invMass m I rx ry nx ny`, the lemmas are
    `0 < k`;  `vn … (hit …) = vn … t + j * k`;  `j * k = -(1 + e) * vn … t`;  and
    `KE m I (hit …) - KE m I t = j * vn … t + j ^ 2 * k / 2`, whose right side equals
    `-((1 - e ^ 2) * vn … t ^ 2 / (2 * k))`.
    To find a multiplier, run `linear_combination 0 * hn` and factor the leftover that Lean prints (R3).
H3. `vn` lemma: `simp only [hit, vn, invMass, cross2]`, then `linear_combination (j / m) * hn`, `j` written out.
    Energy lemma: `simp only [KE, hit, vn, invMass, cross2]; field_simp`, then
    `linear_combination (j ^ 2 * I) * hn`: the denominators are cleared, so the multiplier changed.
    Second equation: `simp only [impulse]; field_simp; ring`. Signs: `have he : 0 ≤ 1 - e ^ 2 := by nlinarith`,
    then `positivity` for the quotient, then `linarith`.
-/
