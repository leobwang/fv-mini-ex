/- M400 | Coulomb friction as projection onto the friction disk | 15-20 min | Coulomb friction, EuclideanSpace, norm_smul, split_ifs, match_scalars, reverse triangle inequality, mathlib
GOAL
  A body of mass `m > 0` slides on a surface with tangential velocity `v`, a vector in the plane `V2`. Friction
  applies an impulse (a change of momentum) of length at most `c ≥ 0`: it lies in the friction disk of radius `c`.
  `fric m c v` is `-(m • v)`, the impulse that stops the body, if that lies in the disk; otherwise it is the
  impulse of length `c` against `v`. `post m c v` is the velocity afterwards. Prove: the impulse lies in the
  disk; the body stops (sticks) exactly when `m * ‖v‖ ≤ c`; and no impulse `g` in the disk leaves a smaller speed.

GUIDE
  Entries R1–R24: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M400

-- BEGIN SPEC
abbrev V2 : Type := EuclideanSpace ℝ (Fin 2)

noncomputable def fric (m c : ℝ) (v : V2) : V2 :=
  if m * ‖v‖ ≤ c then -(m • v) else -((c / ‖v‖) • v)

noncomputable def post (m c : ℝ) (v : V2) : V2 := v + (1 / m) • fric m c v
-- END SPEC

/- SKELETON · speed_pos   (all three theorems use it: a sliding body moves)
  1. Turn the `¬ ≤` into `<`, so the product `m * ‖v‖` is > 0:              R7 → R20
  2. A positive product with a factor ≥ 0: the other factor is > 0:         R8, R10
-/
-- MILESTONE (optional: change or delete)
theorem speed_pos {m c : ℝ} {v : V2} (hm : 0 < m) (hc : 0 ≤ c) (h : ¬ m * ‖v‖ ≤ c) : 0 < ‖v‖ :=
  by
  -- WHY: this needs `0 ≤ c`. For `c < 0` the hypothesis `h` also holds at `v = 0`.
  have h' := not_le.mp h
  have h1 : 0 < m * ‖v‖ := by linarith
  exact pos_of_mul_pos_right h1 hm.le

/- SKELETON · fric_norm_le
  1. Unfold `fric` and split the `if` into two goals:                       R1 → R2
  2. Sticking case: take the norm apart; the case hypothesis is left:       R3 → R4 → R5
  3. Sliding case: add `speed_pos` as a fact, then take the norm apart:     R3 → R4
       ‖c / ‖v‖‖ * ‖v‖ ≤ c
     The number inside the outer norm is ≥ 0; then `‖v‖` cancels:           R5 with R6 → R9
-/
-- BEGIN SPEC
theorem fric_norm_le (m c : ℝ) (v : V2) (hm : 0 < m) (hc : 0 ≤ c) : ‖fric m c v‖ ≤ c :=
-- END SPEC
  by
  unfold fric
  split_ifs with h
  · rw [norm_neg, norm_smul, Real.norm_of_nonneg hm.le]
    exact h
  · have hv := speed_pos hm hc h
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ c hv.ne']

-- WHY: with `hm` and `hv`, `field_simp` clears every quotient, so other ways to write the number work too.
theorem post_slide {m c : ℝ} {v : V2} (hm : 0 < m) (hc : 0 ≤ c) (h : ¬ m * ‖v‖ ≤ c) :
    post m c v = (1 - c / (m * ‖v‖)) • v := by
  have hv := speed_pos hm hc h
  unfold post fric
  rw [if_neg h]
  match_scalars
  field_simp
  ring

/- SKELETON · post_eq_zero_iff
  1. State your own lemma ABOVE this theorem (the next theorem needs it too). While sliding, friction only
     rescales the velocity:  post m c v = (a number) • v.  Give it the three hypotheses of `speed_pos`.
     Find the number: it is linear in `c`, 1 at `c = 0`, and 0 at `c = m * ‖v‖`. Write it as `1 - (a quotient)`.
       proof: add `speed_pos` as a fact, so that `‖v‖` can be cancelled
              unfold both definitions, choose the `if` branch               R1 → R12
              compare the coefficients of `v`                               R13 → R14 → `ring`
  2. Split the `↔` into two implications:                                   R11
  3. (→) Suppose the body stopped although `¬ m * ‖v‖ ≤ c`:                 R15
       rewrite with your lemma; a product `r • v` is 0, so a factor is 0    `rw … at` → R16 → R17
         the number is 0:   first prove `c / (m * ‖v‖) < 1`                 R19 with R6 → R7, then R20
         `v = 0`:           contradicts `0 < ‖v‖`                           R18
  4. (←) Unfold, choose the branch, compare the coefficients of `v`:        R1 → R12 → R13
       1 + 1 / m * -(m * 1) = 0
     Clear the denominator and finish:                                      R14 → `ring`
-/
-- BEGIN SPEC
theorem post_eq_zero_iff (m c : ℝ) (v : V2) (hm : 0 < m) (hc : 0 ≤ c) :
    post m c v = 0 ↔ m * ‖v‖ ≤ c :=
-- END SPEC
  by
  constructor
  · intro h0
    by_contra h
    have hv := speed_pos hm hc h
    rw [post_slide hm hc h, smul_eq_zero] at h0
    rcases h0 with hs | hz
    · have ht : c / (m * ‖v‖) < 1 := (div_lt_one (by positivity)).mpr (not_le.mp h)
      linarith
    · exact norm_pos_iff.mp hv hz
  · intro h
    unfold post fric
    rw [if_pos h]
    match_scalars
    field_simp
    ring

/- SKELETON · post_norm_le
  1. Split on whether the body sticks:                                      R21
  2. Sticking: the previous theorem gives `post m c v = 0`:                 `rw` → R22
  3. Sliding: how much speed can an impulse of length ≤ `c` remove? Prove three facts about lengths:
       the exact speed `‖post m c v‖`, as `‖v‖` minus an amount             your lemma, R4 → R5 → R14
         (R5 asks for a sign: `c / (m * ‖v‖) < 1` again, then R20)
       `‖(1 / m) • g‖` is at most the same amount                           R4 → R5 → R23
       adding a vector `b` removes at most `‖b‖` from a length              R24
  4. Combine the three facts:                                               R20
-/
-- BEGIN SPEC
theorem post_norm_le (m c : ℝ) (v g : V2) (hm : 0 < m) (hc : 0 ≤ c) (hg : ‖g‖ ≤ c) :
    ‖post m c v‖ ≤ ‖v + (1 / m) • g‖ :=
-- END SPEC
  by
  by_cases h : m * ‖v‖ ≤ c
  · rw [(post_eq_zero_iff m c v hm hc).mpr h, norm_zero]
    exact norm_nonneg _
  · have hv := speed_pos hm hc h
    have ht : c / (m * ‖v‖) < 1 := (div_lt_one (by positivity)).mpr (not_le.mp h)
    -- WHY: writing the amount as `1 / m * c` lets `gcongr` below match both sides factor by factor.
    have h1 : ‖post m c v‖ = ‖v‖ - 1 / m * c := by
      rw [post_slide hm hc h, norm_smul, Real.norm_of_nonneg (by linarith)]
      field_simp
    have h2 : ‖(1 / m) • g‖ ≤ 1 / m * c := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      gcongr
    have h3 := norm_sub_le_norm_add v ((1 / m) • g)
    linarith

end M400

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Handle sticking and sliding separately. While sliding, the friction impulse and the new velocity are both
    a number times `v`. Find that number, and the vector problem becomes one about real numbers. For the last
    theorem compare how much speed friction removes with how much `g` can remove.
H2. While sliding, `post m c v = (1 - c / (m * ‖v‖)) • v`. Friction removes exactly `1 / m * c` from the
    speed: `‖post m c v‖ = ‖v‖ - 1 / m * c` (R4, R5, R14). The impulse `g` removes at most `‖(1 / m) • g‖`
    (R24), which is at most `1 / m * c` (R4, R5, R23).
H3. `speed_pos`: from `have h' := not_le.mp h` get `h1 : 0 < m * ‖v‖` by `linarith`, then
    `pos_of_mul_pos_right h1 hm.le`.
    Your lemma: `have hv := speed_pos hm hc h`, then
    `unfold post fric; rw [if_neg h]; match_scalars; field_simp; ring`.
    The number is positive: `(div_lt_one (by positivity)).mpr (not_le.mp h) : c / (m * ‖v‖) < 1`.
    Last theorem: `have h3 := norm_sub_le_norm_add v ((1 / m) • g)`, then `linarith` with the two other facts.
-/
