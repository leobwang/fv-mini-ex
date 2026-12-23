/- M389 | A discrete control barrier function keeps a robot off the wall | 15-20 min | control barrier function, safety filter, induction, min, le_div_iff₀, abs, mathlib
GOAL
  A control barrier function `h : X → ℝ` measures safety: a state `x` is safe when `0 ≤ h x`. With a rate
  `α ≤ 1`, the discrete barrier condition says that one step keeps at least the fraction `1 - α` of `h`.
  (a) Prove that along any run `x 0, x 1, …` with this condition and `0 ≤ h (x 0)`:
      `(1 - α)^k * h (x 0) ≤ h (x k)`, so every `x k` is safe.
  (b) A robot on a line has position `x`, a wall at `d`, and moves by `velocity * dt` per step, where `dt > 0` is
      the length of one time step. For a requested velocity `u`, the safety filter passes on
      `min u (α * (d - x) / dt)`. Prove that its output always satisfies the barrier condition for `h x = d - x`.
  (c) The planner asks for any velocities `unom 0, unom 1, …`. Prove that the filtered run never crosses the
      wall, by using (a) with `h x = d - x`, and (b).
  (d) Prove that the filter changes a request `u` as little as possible: not at all when `u` is under the cap
      `α * (d - x) / dt`, and never by more than any other velocity `v` that satisfies the barrier condition.
  The model is exact: real numbers, no rounding, no disturbance.

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M389

-- BEGIN SPEC
/-- Safety filter for a wall at `d`: the requested velocity `u`, capped at `α * (d - x) / dt`. -/
noncomputable def filt (d α dt x u : ℝ) : ℝ := min u (α * (d - x) / dt)

/-- Position after `k` steps from `x0`, when every requested velocity `unom k` goes through the filter. -/
noncomputable def run (d α dt : ℝ) (unom : ℕ → ℝ) (x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | k + 1 => run d α dt unom x0 k + filt d α dt (run d α dt unom x0 k) (unom k) * dt
-- END SPEC

/- SKELETON · barrier_lower_bound
  1. The factor is nonnegative:  hr : 0 ≤ 1 - α                                R1
  2. Prove the lower bound for every k first, as its own fact:
       hlow : ∀ k, (1 - α) ^ k * h (x 0) ≤ h (x k)            `intro k`, then R2
     zero: the power disappears, and both sides are the same                   R3
     succ: a chain of three links                                              R4
       (1 - α) ^ (k + 1) * h (x 0) = (1 - α) * ((1 - α) ^ k * h (x 0))         R5, R6
       … ≤ (1 - α) * h (x k)                                                   R7, then `ih`
       … ≤ h (x (k + 1))                                                       `hstep k`
  3. For a given k, the first half of the goal is `hlow k`.
  4. Second half: 0 ≤ (1 - α) ^ k * h (x 0) ≤ h (x k)                          R8, R9, R10
-/
-- BEGIN SPEC
theorem barrier_lower_bound {X : Type} (h : X → ℝ) (x : ℕ → X) {α : ℝ} (hα : α ≤ 1)
    (hstep : ∀ k, (1 - α) * h (x k) ≤ h (x (k + 1))) (h0 : 0 ≤ h (x 0)) :
    ∀ k, (1 - α) ^ k * h (x 0) ≤ h (x k) ∧ 0 ≤ h (x k) :=
-- END SPEC
  by
    have hr : 0 ≤ 1 - α := sub_nonneg.mpr hα
    have hlow : ∀ k, (1 - α) ^ k * h (x 0) ≤ h (x k) := by
      intro k
      induction k with
      | zero => rw [pow_zero, one_mul]
      | succ k ih =>
        calc (1 - α) ^ (k + 1) * h (x 0) = (1 - α) * ((1 - α) ^ k * h (x 0)) := by
              rw [pow_succ]; ring
          _ ≤ (1 - α) * h (x k) := mul_le_mul_of_nonneg_left ih hr
          _ ≤ h (x (k + 1)) := hstep k
    intro k
    exact ⟨hlow k, (mul_nonneg (pow_nonneg hr k) h0).trans (hlow k)⟩

/- SKELETON · filter_keeps_barrier
  1. The filter's output is at most the cap:                                   R11
       hcap : filt d α dt x u ≤ α * (d - x) / dt
  2. Clear the denominator in `hcap`:                                          R12 (at hcap)
       hcap : filt d α dt x u * dt ≤ α * (d - x)
  3. Finish:                                                                   R13
-/
-- BEGIN SPEC
theorem filter_keeps_barrier {d α dt : ℝ} (hdt : 0 < dt) (x u : ℝ) :
    (1 - α) * (d - x) ≤ d - (x + filt d α dt x u * dt) :=
-- END SPEC
  by
    have hcap : filt d α dt x u ≤ α * (d - x) / dt := min_le_right _ _
    -- WHY: `linarith` cannot use a division by the variable `dt`; it can use `filt … * dt ≤ …`.
    rw [le_div_iff₀ hdt] at hcap
    linarith

/- SKELETON · filtered_run_safe
  1. Prove the barrier condition for `h x = d - x` at every step:
       hstep : ∀ k, (1 - α) * (d - run d α dt unom x0 k) ≤ d - run d α dt unom x0 (k + 1)
     a. `intro k`, then unfold the last position by one step, to see the filter  R14
     b. This is `filter_keeps_barrier hdt _ _`; Lean finds the `x` and the `u`.
  2. Use `barrier_lower_bound` with `h := fun x => d - x`, and take `.2`:      R15, R1 for `0 ≤ d - x0`
       hk : 0 ≤ d - run d α dt unom x0 k
  3. Turn `hk` into the goal:                                                  R1
-/
-- BEGIN SPEC
theorem filtered_run_safe {d α dt x0 : ℝ} (hα : α ≤ 1) (hdt : 0 < dt) (unom : ℕ → ℝ)
    (hx0 : x0 ≤ d) : ∀ k, run d α dt unom x0 k ≤ d :=
-- END SPEC
  by
    have hstep : ∀ k, (1 - α) * (d - run d α dt unom x0 k) ≤ d - run d α dt unom x0 (k + 1) := by
      intro k
      rw [run]
      exact filter_keeps_barrier hdt _ _
    intro k
    have hk := (barrier_lower_bound (fun x => d - x) (run d α dt unom x0) hα hstep
      (sub_nonneg.mpr hx0) k).2
    exact sub_nonneg.mp hk

/- SKELETON · filter_least_change
  1. Split the conjunction and introduce the hypotheses:                       `constructor`, `intro`
  2. First half: the minimum is its left argument:                             R16, R17
  3. Second half: `v` is under the cap too:
       hvc : v ≤ α * (d - x) / dt                                              R12, R13 with `hv`
  4. Unfold the filter:                                                        R16
       ⊢ |min u (α * (d - x) / dt) - u| ≤ |v - u|
  5. Compare `u` with the cap:                                                 R18
     `u` under the cap: nothing changes, and the left side is 0                R17, R19
     `u` over the cap: the filter returns the cap                              R17
       ⊢ |α * (d - x) / dt - u| ≤ |v - u|
       both differences are ≤ 0, so remove both absolute values                R20 (twice)
       ⊢ -(α * (d - x) / dt - u) ≤ -(v - u)
       finish with `hvc`                                                       R13
-/
-- BEGIN SPEC
theorem filter_least_change {d α dt : ℝ} (hdt : 0 < dt) (x u : ℝ) :
    (u ≤ α * (d - x) / dt → filt d α dt x u = u) ∧
      ∀ v, (1 - α) * (d - x) ≤ d - (x + v * dt) → |filt d α dt x u - u| ≤ |v - u| :=
-- END SPEC
  by
    constructor
    · intro hu
      unfold filt
      rw [min_eq_left hu]
    · intro v hv
      have hvc : v ≤ α * (d - x) / dt := by
        rw [le_div_iff₀ hdt]
        linarith
      unfold filt
      rcases le_total u (α * (d - x) / dt) with hu | hu
      · rw [min_eq_left hu, sub_self, abs_zero]
        exact abs_nonneg _
      · rw [min_eq_right hu]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith

end M389

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (a) Each step multiplies the guaranteed amount by `1 - α ≥ 0`, so use induction on `k`; safety then follows
    from the lower bound. (b) The cap is exactly the velocity at which the barrier condition holds with equality.
    (c) By (b), every step of the filtered run satisfies the condition that (a) needs.
    (d) Every allowed `v` is also under the cap, so if `u` is over it, then `v ≤ cap ≤ u`.
H2. (a) R2; in `succ`, a `calc` (R4) whose middle link multiplies `ih` by `1 - α` (R7).
    (b) R11, R12 at the new fact, R13.
    (c) `hstep` first: R14, then (b). Then R15.
    (d) `hvc` with R12; then cases with R18; R17 rewrites the `min` and R20 the absolute values.
H3. (a) first link: `by rw [pow_succ]; ring`; middle link: `mul_le_mul_of_nonneg_left ih hr`.
        Second half: `(mul_nonneg (pow_nonneg hr k) h0).trans (hlow k)`.
    (b) `have hcap : … := min_le_right _ _`; the denominator goes away with `le_div_iff₀ hdt`.
    (c) `hstep`: `rw [run]`, `exact filter_keeps_barrier hdt _ _`. Then
        `barrier_lower_bound (fun x => d - x) (run d α dt unom x0) hα hstep (sub_nonneg.mpr hx0) k`.
    (d) `rcases le_total u (α * (d - x) / dt) with hu | hu`; in the second case
        `rw [min_eq_right hu, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]`.
-/
