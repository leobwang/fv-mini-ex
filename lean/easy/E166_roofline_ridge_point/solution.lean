/- E166 | Roofline: the ridge point | 2-3 min | roofline model, Real, min, min_eq_left, min_eq_right, div_le_iff₀, le_div_iff₀, rw at, mathlib
GOAL
  Roofline model over ℝ: a machine with peak compute P (flop/s) and memory bandwidth β (byte/s)
  runs a kernel of arithmetic intensity I (flop per byte moved) at the attainable throughput
  `attainable P β I = min P (β * I)` (compute and transfer overlap; nothing else costs time).
  The ridge point `ridge P β = P / β` is the intensity where the two roofs meet. For 0 < β prove:
  at or above the ridge the kernel is compute-bound (`= P`); at or below it, bandwidth-bound (`= β * I`).

GUIDE
  Entries R1–R7: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E166

-- BEGIN SPEC
-- Roofline model: peak P flop/s, bandwidth β byte/s, intensity I flop/byte (all real numbers).
-- Attainable throughput in flop/s: the lower of the compute roof P and the memory roof β * I.
def attainable (P β I : ℝ) : ℝ := min P (β * I)

-- The ridge point: the intensity at which the two roofs meet (β * I = P when 0 < β).
noncomputable def ridge (P β : ℝ) : ℝ := P / β
-- END SPEC

/- SKELETON · compute_bound
  1. Rewrite the hypothesis until it compares P with the memory roof:
       unfold `ridge` in h                                                R2
       clear the division (uses hβ)                                       R3
       turn `I * β` into `β * I`                                           R5
     checkpoint   h : P ≤ β * I
  2. Unfold `attainable` in the goal:                                     R1
     checkpoint   ⊢ min P (β * I) = P
  3. Pick the left side of the `min` with h:                              R6
-/
-- BEGIN SPEC
theorem compute_bound (P β I : ℝ) (hβ : 0 < β) (h : ridge P β ≤ I) :
    attainable P β I = P :=
-- END SPEC
  by
    rw [ridge, div_le_iff₀ hβ, mul_comm] at h
    rw [attainable]
    exact min_eq_left h

/- SKELETON · bandwidth_bound
  1. Rewrite the hypothesis until it compares the memory roof with P:
       unfold `ridge` in h                                                R2
       clear the division (uses hβ)                                       R4
       turn `I * β` into `β * I`                                           R5
     checkpoint   h : β * I ≤ P
  2. Unfold `attainable` in the goal:                                     R1
     checkpoint   ⊢ min P (β * I) = β * I
  3. Pick the right side of the `min` with h:                             R7
-/
-- BEGIN SPEC
theorem bandwidth_bound (P β I : ℝ) (hβ : 0 < β) (h : I ≤ ridge P β) :
    attainable P β I = β * I :=
-- END SPEC
  by
    rw [ridge, le_div_iff₀ hβ, mul_comm] at h
    rw [attainable]
    exact min_eq_right h

end E166

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The hypothesis is about the division `P / β`, the goal about `min P (β * I)`. No tactic links
    the two by itself: turn `h` into a comparison of P with `β * I`, then say which side the `min` takes.
H2. In `h`: unfold `ridge` (R2), multiply out β with `div_le_iff₀ hβ` (R3) or `le_div_iff₀ hβ` (R4),
    and fix the factor order with `mul_comm` (R5). In the goal: unfold `attainable` (R1), then
    `min_eq_left` (R6) or `min_eq_right` (R7).
H3. `rw [ridge, div_le_iff₀ hβ, mul_comm] at h` leaves `h : P ≤ β * I`, and `min_eq_left h` proves
    `min P (β * I) = P`. The second theorem mirrors it with `le_div_iff₀ hβ` and `min_eq_right`.
-/
