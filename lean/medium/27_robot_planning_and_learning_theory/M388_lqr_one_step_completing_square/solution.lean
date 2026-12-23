/- M388 | Scalar LQR, one step: completing the square gives the Riccati update | 15-20 min | field_simp, positivity, linarith, mul_eq_zero, LQR, optimal control, mathlib
GOAL
  A robot on a line has position `x` relative to its target: a real number, negative on one side, 0 at the target.
  A command `u` (a real number) moves it to `a * x + b * u`. The constants `a` and `b` describe the robot: `a` says
  how the position carries over, `b` how strongly the command acts. This step costs `q * x ^ 2 + r * u ^ 2`, and all
  later steps cost `p * (next position) ^ 2`, with constant weights `q`, `r`, `p`. Let `0 < r` and `0 ≤ p`.
  Prove that the total is `riccati … * x ^ 2` plus a square that is 0 at `u = -gain … * x`. Conclude that
  `riccati … * x ^ 2` is the least total, that only this `u` reaches it, and that `0 ≤ riccati …` if `0 ≤ q`.
BANNED: grind, try?

GUIDE
  Entries R1–R11: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M388

-- BEGIN SPEC
/-- One Riccati step: the new cost weight, computed from the weight `p` of the next state. -/
noncomputable def riccati (a b q r p : ℝ) : ℝ :=
  q + a ^ 2 * p - (a * b * p) ^ 2 / (r + b ^ 2 * p)

/-- The feedback gain: the best command is `u = -gain a b r p * x`. -/
noncomputable def gain (a b r p : ℝ) : ℝ :=
  a * b * p / (r + b ^ 2 * p)
-- END SPEC

/- SKELETON · cost_eq_square
  On paper first: expand the left side as a polynomial in `u`. The factor of `u ^ 2` is `r + b ^ 2 * p`,
  the denominator in `riccati` and `gain`.
  1. Replace both names by their formulas:                                  R3
  2. Clear the denominator (`hr` and `hp` must be in the context):          R4
     Checkpoint: no `/` is left in the goal
  3. Finish the polynomial identity:                                        R5
-/
-- BEGIN SPEC
theorem cost_eq_square {a b q r p : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (x u : ℝ) :
    q * x ^ 2 + r * u ^ 2 + p * (a * x + b * u) ^ 2 =
      riccati a b q r p * x ^ 2 + (r + b ^ 2 * p) * (u + gain a b r p * x) ^ 2 :=
-- END SPEC
  by
    unfold riccati gain
    field_simp
    ring

/- SKELETON · riccati_le_cost
  1. Rewrite the cost with `cost_eq_square hr hp`:                          R6
     Checkpoint:
       ⊢ riccati a b q r p * x ^ 2 ≤
           riccati a b q r p * x ^ 2 + (r + b ^ 2 * p) * (u + gain a b r p * x) ^ 2
  2. Add the sign of the last summand to the context:                       R2
       hsq : 0 ≤ (r + b ^ 2 * p) * (u + gain a b r p * x) ^ 2
  3. The rest is linear:                                                    R7
-/
-- BEGIN SPEC
theorem riccati_le_cost {a b q r p : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (x u : ℝ) :
    riccati a b q r p * x ^ 2 ≤ q * x ^ 2 + r * u ^ 2 + p * (a * x + b * u) ^ 2 :=
-- END SPEC
  by
    rw [cost_eq_square hr hp]
    have hsq : 0 ≤ (r + b ^ 2 * p) * (u + gain a b r p * x) ^ 2 := by positivity
    linarith

/- SKELETON · cost_eq_riccati_iff
  1. hD : 0 < r + b ^ 2 * p                                                 R2
  2. Rewrite the cost as in `riccati_le_cost`, then split the `↔`:          R6, R8
  3. Left to right. Call the assumed equation `h`:
       h0 : (r + b ^ 2 * p) * (u + gain a b r p * x) ^ 2 = 0                R7
       one factor is 0, and `hD` rules out the first:                       R9 → R10
       the square is 0, so its base is 0:                                   R11
     Checkpoint:   h1 : u + gain a b r p * x = 0 ⊢ u = -gain a b r p * x
       solve for `u`:                                                       R7
  4. Right to left. Put the formula for `u` into the goal, then finish:     rw [h], R5
-/
-- BEGIN SPEC
theorem cost_eq_riccati_iff {a b q r p : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (x u : ℝ) :
    q * x ^ 2 + r * u ^ 2 + p * (a * x + b * u) ^ 2 = riccati a b q r p * x ^ 2 ↔
      u = -gain a b r p * x :=
-- END SPEC
  by
    have hD : 0 < r + b ^ 2 * p := by positivity
    rw [cost_eq_square hr hp]
    constructor
    · intro h
      have h0 : (r + b ^ 2 * p) * (u + gain a b r p * x) ^ 2 = 0 := by linarith
      rw [mul_eq_zero] at h0
      have h1 := h0.resolve_left hD.ne'
      rw [sq_eq_zero_iff] at h1
      linarith
    · intro h
      rw [h]
      ring

/- SKELETON · riccati_nonneg
  `riccati` is defined with a `-`, so its sign cannot be read off. Write it without `-` first (W3).
  1. hform : riccati a b q r p = q + a ^ 2 * p * r / (r + b ^ 2 * p)        R3, R4, R5
  2. Replace `riccati a b q r p` by the new formula:                        rw [hform]
     Checkpoint:   ⊢ 0 ≤ q + a ^ 2 * p * r / (r + b ^ 2 * p)
  3. Now every part has a visible sign:                                     R1
-/
-- BEGIN SPEC
theorem riccati_nonneg {a b q r p : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hp : 0 ≤ p) :
    0 ≤ riccati a b q r p :=
-- END SPEC
  by
    -- WHY: `positivity` cannot see the sign of a difference, so remove the `-` first.
    have hform : riccati a b q r p = q + a ^ 2 * p * r / (r + b ^ 2 * p) := by
      unfold riccati
      field_simp
      ring
    rw [hform]
    positivity

end M388

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do the algebra once, in `cost_eq_square`. After that the cost is a constant plus `(positive) * (square)`,
    and the next two theorems only talk about that square: it is `≥ 0`, and it is 0 for one `u` only.
    `riccati_nonneg` needs different algebra: put `a ^ 2 * p` over the denominator and see what cancels.
H2. `cost_eq_square`: R3, R4, R5 and nothing else. `riccati_le_cost`: R6, then R2 and R7. The `↔`: R6, R8;
    forward R7 → R9 → R10 → R11 → R7, backward `rw [h]` and R5. `riccati_nonneg`: `positivity` (R1) refuses a
    `-`, so prove `hform` with R3–R5 first.
H3. `unfold riccati gain; field_simp; ring` proves the identity. `rw [cost_eq_square hr hp]` starts the next two.
    Forward: `have h0 : (r + b ^ 2 * p) * (u + gain a b r p * x) ^ 2 = 0 := by linarith`, `rw [mul_eq_zero] at h0`,
    `have h1 := h0.resolve_left hD.ne'`, `rw [sq_eq_zero_iff] at h1`.
    `hform` has the proof `by unfold riccati; field_simp; ring`.
-/
