/- M390 | A braking-distance shield for a double integrator | 15-20 min | structure, if-then-else, split_ifs, field_simp, induction over a run, safety shield, runtime assurance, robotics, mathlib [R68]
GOAL
  A robot on a line has position `p` and velocity `v`. An obstacle stands at position `o`. In one step of length
  `dt` the acceleration is a constant `a`; `kin` gives the motion (exact for `0 ≤ v` and `0 < dt`), and a robot
  that reaches speed 0 inside the step stays stopped. Full braking is `a = -b`, with `0 < b`. A state is `Safe`
  if `0 ≤ v` and the robot can still stop in time: `v ^ 2 / (2 * b)` is the braking distance. An untrusted
  controller proposes `anom`. The shield keeps it if the next state is `Safe`, and brakes fully otherwise. Prove
  that braking keeps `Safe`, that the shield does too and changes no harmless proposal, and that a shielded run
  never passes `o`. Then find a state that shows that checking only the position is not enough.
BANNED: grind, try?

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M390

-- BEGIN SPEC
/-- State of the robot: position `p` and velocity `v`. -/
structure PV where
  p : ℝ
  v : ℝ

/-- Motion for one step of length `dt` under the constant acceleration `a`; exact for `0 ≤ s.v` and `0 < dt`.
Second branch: the velocity reaches 0 inside the step, and the robot stays where it stopped. -/
noncomputable def kin (dt : ℝ) (s : PV) (a : ℝ) : PV :=
  if 0 ≤ s.v + a * dt then ⟨s.p + s.v * dt + a * dt ^ 2 / 2, s.v + a * dt⟩
  else ⟨s.p - s.v ^ 2 / (2 * a), 0⟩

/-- The robot does not move backward, and braking with `-b` stops it at or before `o`. -/
def Safe (o b : ℝ) (s : PV) : Prop :=
  0 ≤ s.v ∧ s.p + s.v ^ 2 / (2 * b) ≤ o

open Classical in
/-- Keep the proposal `anom` if it leads to a `Safe` state; otherwise brake fully. -/
noncomputable def shield (o b dt : ℝ) (s : PV) (anom : ℝ) : ℝ :=
  if Safe o b (kin dt s anom) then anom else -b

/-- The state after `k` shielded steps from `s0`; `anom k` is the proposal in step `k`. -/
noncomputable def run (o b dt : ℝ) (anom : ℕ → ℝ) (s0 : PV) : ℕ → PV
  | 0 => s0
  | k + 1 => kin dt (run o b dt anom s0 k) (shield o b dt (run o b dt anom s0 k) (anom k))
-- END SPEC

/- SKELETON · brake_safe
  On paper first: compute `p + v ^ 2 / (2 * b)` after a braking step that does not reach speed 0.
  1. Split the hypothesis into `hv : 0 ≤ s.v` and `hp : s.p + s.v ^ 2 / (2 * b) ≤ o`:    R1
  2. Open `kin` and make one goal per branch, with the condition as `hc`:                R2, R3
  3. Branch "still moving". The new velocity is `≥ 0` by `hc`; keep the other half:      R4, R5
     Checkpoint:
       ⊢ s.p + s.v * dt + -b * dt ^ 2 / 2 + (s.v + -b * dt) ^ 2 / (2 * b) ≤ o
     The left side has not changed since before the step:                                R6, R7
       key : s.p + s.v * dt + -b * dt ^ 2 / 2 + (s.v + -b * dt) ^ 2 / (2 * b)
               = s.p + s.v ^ 2 / (2 * b)
     Use `key`, then `hp`:                                                               rw [key]
  4. Branch "stopped". The same steps; the new velocity is 0, so `0 ≤ 0` is `le_refl 0`: R4–R7
     Checkpoint:   ⊢ s.p - s.v ^ 2 / (2 * -b) + 0 ^ 2 / (2 * b) ≤ o
-/
-- BEGIN SPEC
theorem brake_safe {o b dt : ℝ} (hb : 0 < b) {s : PV} (h : Safe o b s) :
    Safe o b (kin dt s (-b)) :=
-- END SPEC
  by
    obtain ⟨hv, hp⟩ := h
    unfold kin
    split_ifs with hc
    · refine ⟨hc, ?_⟩
      dsimp only
      have key : s.p + s.v * dt + -b * dt ^ 2 / 2 + (s.v + -b * dt) ^ 2 / (2 * b)
          = s.p + s.v ^ 2 / (2 * b) := by
        field_simp
        ring
      rw [key]
      exact hp
    · refine ⟨le_refl 0, ?_⟩
      dsimp only
      have key : s.p - s.v ^ 2 / (2 * -b) + 0 ^ 2 / (2 * b) = s.p + s.v ^ 2 / (2 * b) := by
        field_simp
        ring
      rw [key]
      exact hp

/- SKELETON · shield_step
  1. Open `shield` only, and split on its condition `hs`:                                R2, R3
  2. Proposal kept.
     Checkpoint:   ⊢ Safe o b (kin dt s anom) ∧ (Safe o b (kin dt s anom) → anom = anom)
       the first half is `hs`; the second half is `x = x` behind an arrow:               R8
  3. Proposal replaced.
     Checkpoint:   ⊢ Safe o b (kin dt s (-b)) ∧ (Safe o b (kin dt s anom) → -b = anom)
       first half: the theorem you just proved:                                          R9
       second half: its assumption contradicts `hs`:                                     R10
-/
-- BEGIN SPEC
theorem shield_step {o b dt : ℝ} (hb : 0 < b) {s : PV} (h : Safe o b s) (anom : ℝ) :
    Safe o b (kin dt s (shield o b dt s anom)) ∧
      (Safe o b (kin dt s anom) → shield o b dt s anom = anom) :=
-- END SPEC
  by
    unfold shield
    split_ifs with hs
    · exact ⟨hs, fun _ => rfl⟩
    · exact ⟨brake_safe hb h, fun h' => absurd h' hs⟩

/- SKELETON · run_stays_short
  "`p ≤ o` after `k` steps" does not follow from "`p ≤ o` after `k - 1` steps". Prove more, for all steps:
  1. hsafe : ∀ n, Safe o b (run o b dt anom s0 n)                          by induction:  R11
       n = 0: the start state is `Safe`
       n + 1: Checkpoint:
         ih : Safe o b (run o b dt anom s0 n) ⊢ Safe o b (run o b dt anom s0 (n + 1))
         one shielded step from a `Safe` state, first half of `shield_step`:             R12
  2. Split `hsafe k` into `hv` and `hp`:                                                 R1
  3. The braking distance is not negative:                                               R13
       hd : 0 ≤ (run o b dt anom s0 k).v ^ 2 / (2 * b)
  4. The rest is linear in `hp` and `hd`:                                                R14
-/
-- BEGIN SPEC
theorem run_stays_short {o b dt : ℝ} (hb : 0 < b) {s0 : PV} (h : Safe o b s0)
    (anom : ℕ → ℝ) (k : ℕ) : (run o b dt anom s0 k).p ≤ o :=
-- END SPEC
  by
    -- WHY: `p ≤ o` is not inductive (see `position_check_fails`), so carry all of `Safe` through the run.
    have hsafe : ∀ n, Safe o b (run o b dt anom s0 n) := by
      intro n
      induction n with
      | zero => exact h
      | succ n ih => exact (shield_step hb ih (anom n)).1
    obtain ⟨hv, hp⟩ := hsafe k
    have hd : 0 ≤ (run o b dt anom s0 k).v ^ 2 / (2 * b) := by positivity
    linarith

/- SKELETON · position_check_fails
  Here `o = 0`, `b = 1` and `dt = 1`. On paper first: put the robot at the obstacle, `p = 0`. Which `v` makes
  the new position positive even under full braking?
  1. Give your state, and keep one goal per condition:                                   R15
  2. Each goal is about numbers. Open `kin` where it occurs:                             R16
-/
-- BEGIN SPEC
theorem position_check_fails :
    ∃ s : PV, 0 ≤ s.v ∧ s.p ≤ 0 ∧ 0 < (kin 1 s (-1)).p :=
-- END SPEC
  by
    refine ⟨⟨0, 2⟩, ?_, ?_, ?_⟩
    all_goals norm_num [kin]

end M390

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. While the robot brakes, `p + v ^ 2 / (2 * b)` is the point where it will stop, and that point does not move.
    So in both branches of `kin` the new value of this sum equals the old one. `Safe` is what stays true from
    step to step; `p ≤ o` alone does not.
H2. `brake_safe`: R1, R2, R3, then in each branch R4, R5, `key` by R6 and R7, `rw [key]`. `shield_step`: R2, R3,
    then R8 in one branch and R9 with R10 in the other. `run_stays_short`: `hsafe` by R11 and R12, then R1, R13,
    R14. `position_check_fails`: R15 with `p = 0` and any velocity above 0 (the new position is positive
    in both branches of `kin`; `v = 2` keeps the numbers simple), then R16.
H3. Still moving: `refine ⟨hc, ?_⟩`, `dsimp only`, `have key : … := by field_simp; ring`, `rw [key]`, `exact hp`.
    Stopped: the same with `refine ⟨le_refl 0, ?_⟩` and
    `key : s.p - s.v ^ 2 / (2 * -b) + 0 ^ 2 / (2 * b) = s.p + s.v ^ 2 / (2 * b)`.
    Shield: `exact ⟨hs, fun _ => rfl⟩` and `exact ⟨brake_safe hb h, fun h' => absurd h' hs⟩`.
    Run: the case `n + 1` is `exact (shield_step hb ih (anom n)).1`. State: `refine ⟨⟨0, 2⟩, ?_, ?_, ?_⟩`.
-/
