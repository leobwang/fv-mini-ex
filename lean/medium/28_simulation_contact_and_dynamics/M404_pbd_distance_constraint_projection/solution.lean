/- M404 | Position-based dynamics: projecting a distance constraint | 15-20 min | position-based dynamics, EuclideanSpace, norm, match_scalars, module, field_simp, smul_eq_zero, mathlib
GOAL
  Position-based dynamics (PBD) simulates cloth and ropes by moving particles until each constraint holds.
  Here a rod of rest length `L ≥ 0` joins two particles at the positions `p1`, `p2` in space (`V3`). `w1`, `w2`
  are their inverse masses (1 / mass); `w = 0` means pinned: infinitely heavy. `pbd` moves both particles along
  the rod to correct the length error `‖p1 - p2‖ - L`, the lighter one further. For `p1 ≠ p2` and
  `0 < w1 + w2` prove: after one projection the distance is exactly `L`; the mass-weighted center does not move
  (this holds always); particle 1 stays where it was exactly when it is pinned or the rod already had length `L`.
BANNED: grind, try?

GUIDE
  Entries R1–R19: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M404

-- BEGIN SPEC
abbrev V3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The positions of the two particles after one projection of the constraint `‖p1 - p2‖ = L`.
`C` is the length error and `u` the unit vector from particle 2 to particle 1. -/
noncomputable def pbd (w1 w2 L : ℝ) (p1 p2 : V3) : V3 × V3 :=
  let d := p1 - p2
  let C := ‖d‖ - L
  let u := (1 / ‖d‖) • d
  (p1 - (w1 / (w1 + w2) * C) • u, p2 + (w2 / (w1 + w2) * C) • u)
-- END SPEC

/- SKELETON · pbd_satisfies_constraint
  1. Prove once that the particles are apart (the third theorem needs it too):   `have`
       hd : 0 < ‖p1 - p2‖                                                        R1 → R2
  2. Prove a second fact, an equation between vectors:                           `have`
       (new position 1) - (new position 2) = (a number) • (p1 - p2)
     Find the number: the right side must have length `L`.
       proof: unfold `pbd`                                                       R3
              one equation between numbers for `p1`, one for `p2`                R4
              close both                                                         R5, `ring`
  3. Rewrite the goal with that equation. Pull the number out of the norm:       R6
     It is ≥ 0, so its absolute value is the number itself:                      R7 → R8 (with R9)
  4. Cancel `‖p1 - p2‖`:                                                         R5
-/
-- BEGIN SPEC
theorem pbd_satisfies_constraint (w1 w2 L : ℝ) (p1 p2 : V3) (hw : 0 < w1 + w2) (hL : 0 ≤ L)
    (hp : p1 ≠ p2) :
    ‖(pbd w1 w2 L p1 p2).1 - (pbd w1 w2 L p1 p2).2‖ = L :=
-- END SPEC
  by
    have hd : 0 < ‖p1 - p2‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      exact hp
    -- WHY: expanding the norm of the unfolded difference leads nowhere; a multiple of `p1 - p2` is easy.
    have h : (pbd w1 w2 L p1 p2).1 - (pbd w1 w2 L p1 p2).2 = (L / ‖p1 - p2‖) • (p1 - p2) := by
      simp only [pbd]
      match_scalars
      all_goals field_simp
      all_goals ring
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    field_simp

/- SKELETON · pbd_weighted_center
  1. Unfold `pbd`:                                                               R3
  2. Both sides are combinations of `p1` and `p2`, and the corrections cancel
     without clearing any denominator:                                           R10
-/
-- BEGIN SPEC
theorem pbd_weighted_center (w1 w2 L : ℝ) (p1 p2 : V3) :
    w2 • (pbd w1 w2 L p1 p2).1 + w1 • (pbd w1 w2 L p1 p2).2 = w2 • p1 + w1 • p2 :=
-- END SPEC
  by
    simp only [pbd]
    module

/- SKELETON · pbd_fixed_iff
  1. The fact `hd : 0 < ‖p1 - p2‖` again:                                        R1 → R2
  2. Unfold `pbd`. "Unchanged" means that the correction is 0:                   R3 → R11
       ⊢ (w1 / (w1 + w2) * (‖p1 - p2‖ - L)) • (1 / ‖p1 - p2‖) • (p1 - p2) = 0 ↔ w1 = 0 ∨ ‖p1 - p2‖ = L
  3. Ask which factor is 0, once for each `•`, then clean up `p1 - p2 = 0`:      R12, R12, R13
       ⊢ w1 / (w1 + w2) * (‖p1 - p2‖ - L) = 0 ∨ 1 / ‖p1 - p2‖ = 0 ∨ p1 = p2 ↔ w1 = 0 ∨ ‖p1 - p2‖ = L
  4. Split the `↔`:                                                              `constructor`
  5. (→) One goal per case:                                                      R14
       the first factor:  split it further, down to `w1`, `w1 + w2`
                          and the length error; decide what each case gives      R15 → R16, then R17, R18
       `1 / ‖p1 - p2‖`:   it is not 0, a contradiction                           R9, R19
       `p1 = p2`:         a contradiction                                        R19
  6. (←) One goal per case. Which of the three factors is 0?                     R14, R17
       substitute the case, then evaluate                                        `rw`, `simp`
  This is the manual proof. One `simp` with the right facts is also accepted. After the proof by hand,
  read "The short route" in Part 3 of the cheatsheet.
-/
-- BEGIN SPEC
theorem pbd_fixed_iff (w1 w2 L : ℝ) (p1 p2 : V3) (hw : 0 < w1 + w2) (hp : p1 ≠ p2) :
    (pbd w1 w2 L p1 p2).1 = p1 ↔ w1 = 0 ∨ ‖p1 - p2‖ = L :=
-- END SPEC
  by
    have hd : 0 < ‖p1 - p2‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      exact hp
    simp only [pbd]
    rw [sub_eq_self, smul_eq_zero, smul_eq_zero, sub_eq_zero]
    constructor
    · rintro (h | h | h)
      · rw [mul_eq_zero, div_eq_zero_iff] at h
        rcases h with (h | h) | h
        · left
          exact h
        · linarith -- WHY: `w1 + w2 = 0` contradicts `hw`
        · right
          linarith
      · have h' : 1 / ‖p1 - p2‖ ≠ 0 := by positivity
        exact absurd h h'
      · exact absurd h hp
    · rintro (h | h)
      · left
        rw [h]
        simp
      · left
        rw [h]
        simp

end M404

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not compute the norm of the unfolded formula. The new difference still points along `p1 - p2`, so
    write it as a number times `p1 - p2` first. For the `↔`: a particle stays put when its correction is the
    zero vector, and a product is zero when one of its factors is.
H2. The number is `L / ‖p1 - p2‖`. Prove the vector equation with R3, R4, R5 and `ring`, then take norms
    with R6, R7, R8. The center needs only R3 and R10. For the `↔`, rewrite with R11, R12 (twice) and R13
    before you split anything.
H3. Vector equation: `simp only [pbd]; match_scalars`, then `all_goals field_simp`, then `all_goals ring`.
    Norm: `rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]`, then `field_simp`.
    `↔`: `rw [sub_eq_self, smul_eq_zero, smul_eq_zero, sub_eq_zero]`, `constructor`, `rintro (h | h | h)`;
    in the first case `rw [mul_eq_zero, div_eq_zero_iff] at h` and `rcases h with (h | h) | h`.
-/
