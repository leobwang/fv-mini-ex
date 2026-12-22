/- H180 | A saturated controller globally stabilizes the integrator | 45-75 min | control, saturation, integrator, abs, min, max, linarith, induction, Nat.ceil, Tendsto, tendsto_pow_atTop_nhds_zero_of_lt_one, mathlib
GOAL
  An integrator is a plant whose state `x : ℝ` changes by exactly the command it receives: the next state is `x + u`.
  Think of a tank: `x` is the level error, `u` the amount pumped in during one time step. The controller asks for
  `u = -K * x`, where the real number `K` is the gain, but the pump can deliver only values from -1 to 1. Saturation
  `sat lo hi u` cuts a command to the limits `lo` and `hi`. So one step is `x ↦ x + sat (-1) 1 (-K * x)`, and
  `loop K x0 k` is the state after `k` steps from the start `x0`. Assume `0 < K` and `K ≤ 1`.
  The linear region is the set of states with `|x| ≤ 1 / K`: there the pump delivers all that is asked.
  `enters_linear_region`: from any `x0`, the state is in the linear region at some step `N ≤ ⌈|x0|⌉₊`
  (`⌈r⌉₊` is the smallest natural number that is at least `r`).
  `converges_to_zero`: from any `x0`, however large, the state converges to 0.

GUIDE
  Entries R1–R30: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Filter Topology

namespace H180

-- BEGIN SPEC
/-- Saturation: the command `u` cut to the actuator limits `lo` (lowest) and `hi` (highest). -/
def sat (lo hi u : ℝ) : ℝ := max lo (min hi u)

/-- The state after `k` steps from `x0`: an integrator under the command `-K * x`, cut to `[-1, 1]`. -/
def loop (K x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | k + 1 => loop K x0 k + sat (-1) 1 (-K * loop K x0 k)
-- END SPEC

/- SKELETON · far_step   (milestone 1: outside the linear region; used by milestone 4)
  The pump runs at a limit, and the distance to 0 shrinks by exactly 1.
  Replace the `sorry` by tactics.
  1. `hy` without the division, and a bound on `1 / K` that keeps the step
     from jumping over 0:                                                      R1, R2
       h1 : 1 < |y| * K    h2 : 1 ≤ 1 / K
  2. Replace `sat` by its body:                                                R3
  3. Is `y` positive or negative?                                              R4
  4. `0 ≤ y`: remove `|y|` in `h1`, in `hy` and in the goal:                   R5
       checkpoint: ⊢ |y + max (-1) (min 1 (-K * y))| = y - 1
     decide the `min`, then the `max`:                                         R7, R8
       checkpoint: ⊢ |y + -1| = y - 1
     remove the last `|…|` and finish:                                         R5, `ring`
  5. `y ≤ 0`: the same steps with the other sign:                              R6, R7, R8, R6
       checkpoint after R7, R8: ⊢ |y + 1| = -y - 1
-/
-- MILESTONE (optional: change or delete)
theorem far_step {K y : ℝ} (hK0 : 0 < K) (hK1 : K ≤ 1) (hy : 1 / K < |y|) :
    |y + sat (-1) 1 (-K * y)| = |y| - 1 := by
  have h1 : 1 < |y| * K := (div_lt_iff₀ hK0).mp hy
  have h2 : 1 ≤ 1 / K := (one_le_div hK0).mpr hK1
  -- WHY: without `1 ≤ 1 / K` the step could jump over 0, and `|y - 1| = y - 1` would fail.
  unfold sat
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at h1 hy ⊢
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    rw [abs_of_nonneg (by linarith)]
    ring
  · rw [abs_of_nonpos h] at h1 hy ⊢
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    rw [abs_of_nonpos (by linarith)]
    ring

/- SKELETON · near_step   (milestone 2: inside the linear region; used by milestone 5)
  The pump delivers the whole command, and the step is linear.
  1. `hy` without the division:                                                R10
       h1 : |y| * K ≤ 1
  2. The size of the command:                                                  R11, R9
       h2 : |K * y| ≤ 1
  3. Two inequalities without `|…|`:                                           R12
       hl : -1 ≤ K * y    hr : K * y ≤ 1
  4. Replace `sat` by its body, decide the `min`, then the `max`:              R3, R7, R8
       checkpoint: ⊢ y + -K * y = (1 - K) * y
  5. Finish:                                                                   `ring`
-/
-- MILESTONE (optional: change or delete)
theorem near_step {K y : ℝ} (hK0 : 0 < K) (hy : |y| ≤ 1 / K) :
    y + sat (-1) 1 (-K * y) = (1 - K) * y := by
  have h1 : |y| * K ≤ 1 := (le_div_iff₀ hK0).mp hy
  have h2 : |K * y| ≤ 1 := by
    rw [abs_mul, abs_of_pos hK0]
    linarith
  obtain ⟨hl, hr⟩ := abs_le.mp h2
  unfold sat
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/- SKELETON · near_stays   (milestone 3: the linear region is never left; used by milestone 5)
  1. Split `|…|` of the product; `1 - K` is not negative:                      R11, R5
       checkpoint: ⊢ (1 - K) * |y| ≤ 1 / K
  2. The factor `1 - K` is at most 1 and `|y|` is not negative:                R13
-/
-- MILESTONE (optional: change or delete)
theorem near_stays {K y : ℝ} (hK0 : 0 < K) (hK1 : K ≤ 1) (hy : |y| ≤ 1 / K) :
    |(1 - K) * y| ≤ 1 / K := by
  rw [abs_mul, abs_of_nonneg (by linarith)]
  nlinarith [abs_nonneg y]

/- SKELETON · entered_or_closer   (milestone 4: used by `enters_linear_region`)
  After `m` steps, either the state has been in the linear region already, or
  every step so far was a far step, and each one took 1 off the distance.
  1. Induction on `m`:                                                         R14
  2. `m = 0`: no step was made. Choose the second side:                        R15, `simp [loop]`
  3. `m + 1`: split the induction hypothesis:                                  R16
     a. Already entered at some `N ≤ m`. The same `N` still works:             R15, R17
     b. `h : |loop K x0 m| = |x0| - ↑m`. Is the state at step `m` in the
        linear region?                                                         R18
        Yes: this is the entry.                                                R15, R17
        No: one more far step. Unfold one step of `loop`, then rewrite
        with milestone 1 and with `h`:                                         R15, R19, `rw`
          checkpoint: ⊢ |x0| - ↑m - 1 = |x0| - ↑(m + 1)
        move the cast inside and finish:                                       R20, `ring`
-/
-- MILESTONE (optional: change or delete)
theorem entered_or_closer {K : ℝ} (hK0 : 0 < K) (hK1 : K ≤ 1) (x0 : ℝ) (m : ℕ) :
    (∃ N ≤ m, |loop K x0 N| ≤ 1 / K) ∨ |loop K x0 m| = |x0| - m := by
  induction m with
  | zero =>
    right
    simp [loop]
  | succ m ih =>
    rcases ih with ⟨N, hN, h⟩ | h
    · left
      exact ⟨N, by omega, h⟩
    · by_cases hy : |loop K x0 m| ≤ 1 / K
      · left
        exact ⟨m, by omega, hy⟩
      · right
        push Not at hy
        rw [loop, far_step hK0 hK1 hy, h]
        push_cast
        ring

/- SKELETON · enters_linear_region   (after milestone 4)
  Replace the `sorry` by `by` and indented tactics.
  1. Milestone 4 at a well chosen `m`, split into its two sides:               R16
  2. First side: this is the goal.                                             `exact`
  3. Second side: which step do you offer, and why is the state there small?   R17
     You need two facts: the rounded-up number is at least the number itself,
     and `1 / K` is positive:                                                  R21, R22
     Then only linear arithmetic is left:                                      R9
-/
-- BEGIN SPEC
theorem enters_linear_region (K x0 : ℝ) (hK0 : 0 < K) (hK1 : K ≤ 1) :
    ∃ N ≤ ⌈|x0|⌉₊, |loop K x0 N| ≤ 1 / K :=
-- END SPEC
  by
    rcases entered_or_closer hK0 hK1 x0 ⌈|x0|⌉₊ with h | h
    · exact h
    · refine ⟨⌈|x0|⌉₊, le_rfl, ?_⟩
      have hc := Nat.le_ceil |x0|
      have hp : 0 < 1 / K := one_div_pos.mpr hK0
      linarith

/- SKELETON · linear_after_entry   (milestone 5: used by `converges_to_zero`)
  The formula needs the state to be in the linear region at every later step,
  so both facts go through one induction.
  1. Induction on `j`:                                                         R14
  2. `j = 0`: both parts are trivial after simplification:                     R23
  3. `j + 1`: split the induction hypothesis:                                  R12
       he : loop K x0 (N + j) = (1 - K) ^ j * loop K x0 N
       hb : |loop K x0 (N + j)| ≤ 1 / K
  4. One step, as a fact for both parts:                                       R24, R19, milestone 2
       hs : loop K x0 (N + (j + 1)) = (1 - K) * loop K x0 (N + j)
  5. Split the `∧`. First part: rewrite with `hs` and `he`:                    `constructor`, `rw`, `ring`
     Second part: rewrite with `hs`; then it is milestone 3.                   `rw`, `exact`
-/
-- MILESTONE (optional: change or delete)
theorem linear_after_entry {K x0 : ℝ} (hK0 : 0 < K) (hK1 : K ≤ 1) {N : ℕ}
    (hN : |loop K x0 N| ≤ 1 / K) (j : ℕ) :
    loop K x0 (N + j) = (1 - K) ^ j * loop K x0 N ∧ |loop K x0 (N + j)| ≤ 1 / K := by
  induction j with
  | zero => simpa using hN
  | succ j ih =>
    -- WHY: `hb` lets the step be linear, so the formula alone is too weak an induction hypothesis.
    obtain ⟨he, hb⟩ := ih
    have hs : loop K x0 (N + (j + 1)) = (1 - K) * loop K x0 (N + j) := by
      rw [← Nat.add_assoc, loop, near_step hK0 hb]
    constructor
    · rw [hs, he]
      ring
    · rw [hs]
      exact near_stays hK0 hK1 hb

/- SKELETON · converges_to_zero   (after `enters_linear_region` and milestone 5)
  Replace the `sorry` by `by` and indented tactics.
  1. A step `N` in the linear region, from the first theorem:                  R25
  2. A limit does not depend on the first `N` steps. Drop them:                R26
       checkpoint: ⊢ Tendsto (fun n => loop K x0 (n + N)) atTop (𝓝 0)
  3. Milestone 5 as an equation between sequences; mind `n + N` and `N + n`:   R27, R28
       hf : (fun n => loop K x0 (n + N)) = fun n => (1 - K) ^ n * loop K x0 N
     rewrite the goal with it.                                                 `rw [hf]`
  4. Powers of `1 - K` go to 0. Check the two bounds on `1 - K`:               R29
       hp : Tendsto (fun n => (1 - K) ^ n) atTop (𝓝 0)
  5. Multiply this limit by the constant `loop K x0 N`:                        R30, R23
-/
-- BEGIN SPEC
theorem converges_to_zero (K x0 : ℝ) (hK0 : 0 < K) (hK1 : K ≤ 1) :
    Tendsto (loop K x0) atTop (𝓝 0) :=
-- END SPEC
  by
    obtain ⟨N, _, hN⟩ := enters_linear_region K x0 hK0 hK1
    rw [← tendsto_add_atTop_iff_nat N]
    have hf : (fun n => loop K x0 (n + N)) = fun n => (1 - K) ^ n * loop K x0 N := by
      funext n
      rw [Nat.add_comm]
      exact (linear_after_entry hK0 hK1 hN n).1
    rw [hf]
    have hp : Tendsto (fun n : ℕ => (1 - K) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    simpa using hp.mul_const (loop K x0 N)

end H180

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The formula `(1 - K) ^ k * x0` is wrong while the pump runs at a limit, so split the run into two phases. Far
    from 0 each step takes exactly 1 off `|x|`, and this can go on for at most `⌈|x0|⌉₊` steps. From then on the
    loop is linear and stays linear. `K ≤ 1` is what stops a step from jumping over 0, in both phases.
H2. Milestone 1: R1, R2, then a case split on the sign of `y` (R4); each case is R5 or R6, R7, R8, and once more
    R5 or R6. Milestone 2: turn `hy` into `-1 ≤ K * y ∧ K * y ≤ 1` (R10, R11, R12), then R7, R8. Milestones 4 and 5
    are inductions; W4 and W5 have the same shape. `enters_linear_region` is milestone 4 at the bound of the goal.
    `converges_to_zero` drops the first `N` steps (R26); W6 has the same shape.
H3. Milestone 1, case `0 ≤ y`: `rw [abs_of_nonneg h] at h1 hy ⊢`, then
    `rw [min_eq_right (by linarith), max_eq_left (by linarith)]`, `rw [abs_of_nonneg (by linarith)]`, `ring`.
    Milestone 4, last case: `rw [loop, far_step hK0 hK1 hy, h]`.
    `enters_linear_region`: `rcases entered_or_closer hK0 hK1 x0 ⌈|x0|⌉₊ with h | h`; in the second case offer
    `⌈|x0|⌉₊` itself and use `Nat.le_ceil |x0|`.
    Milestone 5: `rw [← Nat.add_assoc, loop, near_step hK0 hb]` proves `hs`.
    `converges_to_zero`: `rw [← tendsto_add_atTop_iff_nat N]`; at the end `simpa using hp.mul_const (loop K x0 N)`.
-/
