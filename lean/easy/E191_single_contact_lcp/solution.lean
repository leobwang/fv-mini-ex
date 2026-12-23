/- E191 | A single contact is a complementarity problem solved by a projection | 2-3 min | contact, complementarity, iff, max, mul_eq_zero, le_total, mathlib
GOAL
  A body of mass 1 touches the ground. Along the contact normal (pointing away from the ground) its velocity
  is `a : ℝ`, so `a < 0` means it is moving into the ground. The ground gives it an impulse `z : ℝ`, and its
  velocity becomes `w = a + z`. Contact asks for `Comp z w`: the ground only pushes (`0 ≤ z`), the body does
  not move into it (`0 ≤ w`), and `z * w = 0`: either there is no impulse, or the body does not separate.
  Prove that exactly one impulse does this, `z = max 0 (-a)`: the projection of `-a` onto `[0, ∞)`.

GUIDE
  Entries R1–R8: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E191

-- BEGIN SPEC
/-- The impulse `z` is complementary to the separating velocity `w`. -/
def Comp (z w : ℝ) : Prop := 0 ≤ z ∧ 0 ≤ w ∧ z * w = 0
-- END SPEC

/- SKELETON · contact_iff_projection
  1. Replace `Comp` by its definition, then split the `↔`:                R1, R2
       0 ≤ z ∧ 0 ≤ a + z ∧ z * (a + z) = 0 → z = max 0 (-a)
       z = max 0 (-a) → 0 ≤ z ∧ 0 ≤ a + z ∧ z * (a + z) = 0
  2. First goal. Name the three facts, then split on which factor is 0:   R3, R4
       z = 0, or a + z = 0
     In each case, find out which side the `max` is, and finish:          R5 or R6, R8
  3. Second goal. Name the equation `h`, then split on the sign of `a`:   R3, R7
       a ≤ 0, or 0 ≤ a
     In each case, evaluate the `max` in `h` (`rw [...] at h`):           R6 or R5, R8
       h : z = -a, or h : z = 0
     Put that value into the goal and prove the three parts:              rw [h], R8, ring
-/
-- BEGIN SPEC
theorem contact_iff_projection (a z : ℝ) : Comp z (a + z) ↔ z = max 0 (-a) :=
-- END SPEC
  by
    unfold Comp
    constructor
    · rintro ⟨hz, hw, h⟩
      rcases mul_eq_zero.mp h with h0 | h0
      · rw [max_eq_left (by linarith)]
        exact h0
      · rw [max_eq_right (by linarith)]
        linarith
    · intro h
      rcases le_total a 0 with ha | ha
      · rw [max_eq_right (by linarith)] at h
        rw [h]
        exact ⟨by linarith, by linarith, by ring⟩
      · rw [max_eq_left (by linarith)] at h
        rw [h]
        exact ⟨by linarith, by linarith, by ring⟩

end E191

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two questions drive the proof: which factor of `z * (a + z)` is 0 (R4), and which sign `a` has (R7).
H2. After either split the `max` has a known value. R5 and R6 replace it once you prove `-a ≤ 0` or
    `0 ≤ -a`, and `linarith` (R8) proves both from the hypotheses of the case.
H3. First goal: `rcases mul_eq_zero.mp h with h0 | h0`; the case `h0 : z = 0` starts with
    `rw [max_eq_left (by linarith)]`. Second goal: `rcases le_total a 0 with ha | ha`; the case `ha : a ≤ 0`
    starts with `rw [max_eq_right (by linarith)] at h`, then `rw [h]`.
-/
