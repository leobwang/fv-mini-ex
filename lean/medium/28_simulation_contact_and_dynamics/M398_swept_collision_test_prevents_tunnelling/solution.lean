/- M398 | Swept collision detection: continuous-time overlap and tunnelling | 20 min | existential witness, min/max, div_le_iff₀, abs, case analysis, mathlib
GOAL
  In one time step of length `h` a particle moves in a straight line from `x` to `x + h * v` (`v`: velocity). A wall
  fills the interval `[a, b]`. `Swept`: at some time `s` in `[0, h]` the particle is in the wall. `InSlab a b p`: the
  point `p` is in the wall. Tunnelling: the particle meets the wall, but neither endpoint of the step is in it. Prove:
  `Swept` holds exactly when the interval between the endpoints overlaps `[a, b]`; a step no longer than the wall is
  thick (`h * |v| ≤ b - a`) cannot tunnel; a longer step can.

GUIDE
  Entries R1–R19: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M398

-- BEGIN SPEC
def Swept (x v h a b : ℝ) : Prop :=
  ∃ s, 0 ≤ s ∧ s ≤ h ∧ a ≤ x + s * v ∧ x + s * v ≤ b

def InSlab (a b p : ℝ) : Prop := a ≤ p ∧ p ≤ b
-- END SPEC

/- SKELETON · swept_iff_overlap
  1. Unfold `Swept`; turn `min … ≤ b` and `a ≤ max …` into `∨`:            R1, R2, R3
     The goal is now
       (∃ s, 0 ≤ s ∧ s ≤ h ∧ a ≤ x + s * v ∧ x + s * v ≤ b) ↔
         (x ≤ b ∨ x + h * v ≤ b) ∧ (a ≤ x ∨ a ≤ x + h * v)
  2. Split the `↔`:                                                         R4
  3. (→) Take the time `s` and its four facts out of the `∃`:               R5
       split on the sign of `v`:                                            R6
       in each case compare `s * v` with `0` and with `h * v`:              R7, R8
       split the `∧`:                                                       R4
       prove each `∨` by the endpoint that these facts favour:              R9 → R10
  4. (←) Take the two `∨` facts out of the `∧`:                             R5
       Where does the particle start: before the wall, in it, or beyond it? R6, twice
       In each case name a time `s` at which it is in the wall:             R11
         started in the wall:   an obvious `s`; then                        R10
         started outside:       the time at which it reaches the near face.
           Before you name it, prove which `∨` side holds:                  R6 (on the `∨`) → R10
           then the sign of `v`:                                            R12
           The formula for `s` divides by `v`. Add `s * v = …` as a fact:   R13
           the four goals: `0 ≤ s`                                          R14 → R10
                           `s ≤ h`                                          R15 → R10
                           the two wall bounds                              R10
-/
-- BEGIN SPEC
theorem swept_iff_overlap (x v h a b : ℝ) (hh : 0 ≤ h) (hab : a ≤ b) :
    Swept x v h a b ↔ min x (x + h * v) ≤ b ∧ a ≤ max x (x + h * v) :=
-- END SPEC
  by
    unfold Swept
    rw [min_le_iff, le_max_iff]
    constructor
    · rintro ⟨s, h0, h1, ha, hb⟩
      rcases le_total 0 v with hv | hv
      · have e0 : 0 ≤ s * v := mul_nonneg h0 hv
        have e1 : s * v ≤ h * v := mul_le_mul_of_nonneg_right h1 hv
        exact ⟨by left; linarith, by right; linarith⟩
      · have e0 : s * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 hv
        have e1 : h * v ≤ s * v := mul_le_mul_of_nonpos_right h1 hv
        exact ⟨by right; linarith, by left; linarith⟩
    · rintro ⟨hb, ha⟩
      rcases lt_or_ge x a with hx | hx
      · -- starts before the wall: it must move right, and it reaches the face `a` first
        have hend : a ≤ x + h * v := by rcases ha with h' | h' <;> linarith
        have hv : 0 < v := by nlinarith
        -- WHY: `linarith` treats `(a - x) / v * v` as an unknown, so give it the value
        have hs : (a - x) / v * v = a - x := div_mul_cancel₀ _ hv.ne'
        refine ⟨(a - x) / v, div_nonneg (by linarith) hv.le, ?_, ?_, ?_⟩
        · rw [div_le_iff₀ hv]; linarith
        · linarith
        · linarith
      · rcases le_or_gt x b with hx' | hx'
        · exact ⟨0, le_rfl, hh, by linarith, by linarith⟩
        · -- starts beyond the wall: the mirror image, with the face `b` and `v < 0`
          have hend : x + h * v ≤ b := by rcases hb with h' | h' <;> linarith
          have hv : v < 0 := by nlinarith
          have hs : (b - x) / v * v = b - x := div_mul_cancel₀ _ hv.ne
          refine ⟨(b - x) / v, div_nonneg_of_nonpos (by linarith) hv.le, ?_, ?_, ?_⟩
          · rw [div_le_iff_of_neg hv]; linarith
          · linarith
          · linarith

/- SKELETON · short_step_no_tunnel
  1. Take the time `s` and its four facts out of `hs`:                      R16
  2. Where does the particle start? The same three cases as before:         R6, twice
       in the wall: the first endpoint is the answer                        R9 → R18 → R10
       before it, or beyond it: the second endpoint is the answer
         the sign of `v`, this time from the facts about `s * v`:           R12
         compare `s * v` with `h * v`:                                      R8
         remove `|v|` from `hstep`:                                         R17
         choose the side, split the `∧`, combine the facts:                 R9 → R18 → R10
     After R17, if the particle started before the wall, the context has
       hx : x < a        ha : a ≤ x + s * v        hstep : h * v ≤ b - a
-/
-- BEGIN SPEC
theorem short_step_no_tunnel (x v h a b : ℝ) (hstep : h * |v| ≤ b - a)
    (hs : Swept x v h a b) :
    InSlab a b x ∨ InSlab a b (x + h * v) :=
-- END SPEC
  by
    obtain ⟨s, h0, h1, ha, hb⟩ := hs
    rcases lt_or_ge x a with hx | hx
    · have hv : 0 < v := by nlinarith
      have e1 : s * v ≤ h * v := mul_le_mul_of_nonneg_right h1 hv.le
      rw [abs_of_pos hv] at hstep
      right
      constructor <;> linarith
    · rcases le_or_gt x b with hx' | hx'
      · left
        exact ⟨hx, hx'⟩
      · have hv : v < 0 := by nlinarith
        have e1 : h * v ≤ s * v := mul_le_mul_of_nonpos_right h1 hv.le
        rw [abs_of_neg hv] at hstep
        right
        constructor <;> linarith

/- SKELETON · long_step_tunnels
  1. Choose numbers: a start before the wall `[0, 1]`, a velocity that jumps over it in one unit of time,
     and a time `s` at which the particle is in the wall. Leave the rest as goals:  R11
  2. Each goal is about numbers:                                            R19
-/
-- BEGIN SPEC
theorem long_step_tunnels :
    ∃ x v : ℝ, Swept x v 1 0 1 ∧ ¬ InSlab 0 1 x ∧ ¬ InSlab 0 1 (x + v) :=
-- END SPEC
  by
    refine ⟨-1, 3, ⟨1 / 2, ?_⟩, ?_, ?_⟩ <;> norm_num [InSlab]

end M398

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compare the start `x` with the wall: `x < a`, `a ≤ x ≤ b`, or `b < x`. If the particle starts outside and the
    wall is met, the case tells you the direction of motion. The first contact is at the near face.
H2. The time is `0` if it starts in the wall, `(a - x) / v` if it starts before it (then `0 < v`), and `(b - x) / v`
    if it starts beyond it (then `v < 0`). The sign of `v` follows by `nlinarith` (R12): for `swept_iff_overlap` from
    `a ≤ x + h * v`, for `short_step_no_tunnel` from `a ≤ x + s * v`.
H3. Before the wall: `have hs : (a - x) / v * v = a - x := div_mul_cancel₀ _ hv.ne'` (R13), then
    `refine ⟨(a - x) / v, div_nonneg (by linarith) hv.le, ?_, ?_, ?_⟩`; the first goal left is
    `rw [div_le_iff₀ hv]; linarith` (R15), the others are `linarith`.
    Short step: `rw [abs_of_pos hv] at hstep`, then `right; constructor <;> linarith`.
    Long step: `refine ⟨-1, 3, ⟨1 / 2, ?_⟩, ?_, ?_⟩ <;> norm_num [InSlab]`.
-/
