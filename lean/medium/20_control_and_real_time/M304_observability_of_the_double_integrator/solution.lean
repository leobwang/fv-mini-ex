/- M304 | Position measurements are enough; velocity measurements are not | 10-15 min | def hole, Matrix, mulVec, induction, congrFun, observability, mathlib
GOAL
  A cart rolls along a line with no force on it. Its state is `x : Fin 2 → ℝ`: `x 0` is the position and
  `x 1` the velocity. In one time step the position grows by the velocity and the velocity stays the same,
  so the state moves to `A *ᵥ x`, where `A` is the 2x2 matrix below and `*ᵥ` is matrix times vector (this
  system is the *double integrator* with zero input, that is, with no force). `traj A x k` is the state after
  `k` steps from the start `x`. A sensor shows one coordinate of the state, without error.
  1. Write `recon`, which computes the start `x` from the position readings `y0`, `y1` at times 0 and 1.
  2. Prove that `recon` is right for every start: a position sensor determines the state (the system is
     *observable* from position).
  3. Prove that a velocity sensor does not: two different starts give the same velocity reading at every time.

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace M304

-- BEGIN SPEC
/-- one time step: the position gains the velocity, and the velocity is unchanged -/
def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]

/-- the state after `k` steps of `x ↦ A *ᵥ x` from the start `x0` -/
def traj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x0 : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x0
  | k + 1 => A *ᵥ traj A x0 k
-- END SPEC

/- SKELETON · recon
  1. On paper: write `y0` and `y1` in terms of the start's position `x 0` and velocity `x 1`.
  2. Solve these two equations for `x 0` and `x 1`.
  3. Return the vector of the two solutions, position first:               R1
-/
-- BEGIN SPEC
/-- the start, computed from the positions `y0` at time 0 and `y1` at time 1 -/
def recon (y0 y1 : ℝ) : Fin 2 → ℝ :=
-- END SPEC
  ![y0, y1 - y0]

/- SKELETON · state_from_two_positions
  1. Unfold `traj` until it is gone (three rewrites):                      R2
       recon (x 0) ((A *ᵥ x) 0) = x
  2. hy : (A *ᵥ x) 0 = …      the formula for `y1` you found on paper:      R3–R7 in one `simp`
     and put it into the goal:                                             rw [hy]
  3. Vector equation → two goals, one per coordinate:                      R8, R9
  4. In both goals, unfold `recon` and read off the entry:                 R3, R1 in one `simp`
     Only if an equation between numbers is left:                          R10
-/
-- BEGIN SPEC
/-- two position readings determine the start -/
theorem state_from_two_positions (x : Fin 2 → ℝ) : recon (traj A x 0 0) (traj A x 1 0) = x :=
-- END SPEC
  by
    rw [traj, traj, traj]
    have hy : (A *ᵥ x) 0 = x 0 + x 1 := by
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hy]
    ext i
    fin_cases i <;> simp [recon]

/- SKELETON · velocity_hides_position
  1. On paper: compute the velocity after 1 and 2 steps from a start `x`. What does it depend on?
  2. hstep : ∀ v : Fin 2 → ℝ, (A *ᵥ v) 1 = …      one step, any state `v`:  R3–R7 in one `simp`
  3. hvel : ∀ (x : Fin 2 → ℝ) (k : ℕ), traj A x k 1 = …      all times:     R15
       case zero:                                                          R2
       case succ:                                                          R2 → rw [hstep] → rw [ih]
  4. Choose two different starts that the formula in `hvel` cannot tell apart:  R11
  5. The starts differ:                                                    R12 → R13 → R14 (or see W4)
  6. The readings agree at every time: `intro k` first, then             rw [hvel, hvel], R1
-/
-- BEGIN SPEC
/-- two different starts can have the same velocity reading at every time -/
theorem velocity_hides_position :
    ∃ x x' : Fin 2 → ℝ, x ≠ x' ∧ ∀ k : ℕ, traj A x k 1 = traj A x' k 1 :=
-- END SPEC
  by
    have hstep : ∀ v : Fin 2 → ℝ, (A *ᵥ v) 1 = v 1 := by
      intro v
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    -- WHY: stated for every start `x`, so that one induction serves both starts below.
    have hvel : ∀ (x : Fin 2 → ℝ) (k : ℕ), traj A x k 1 = x 1 := by
      intro x k
      induction k with
      | zero => rw [traj]
      | succ k ih => rw [traj, hstep, ih]
    refine ⟨![0, 0], ![1, 0], ?_, ?_⟩
    · intro h
      -- WHY: index 0, where the two starts differ; index 1 gives only `0 = 0`.
      have h0 := congrFun h 0
      simp at h0
    · intro k
      rw [hvel, hvel]
      simp

end M304

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Position: `y0` is the position itself, and `y1` is the position plus one step of velocity. Velocity: with no
    force it never changes, so its readings say nothing about where the cart is.
H2. Position: remove `traj` (R2), compute the one matrix product (R3–R7), then compare coordinates (R8, R9).
    Velocity: prove for all starts and all times that the velocity is the starting velocity, by induction (R15).
    Then name two starts with equal velocity and different positions (R11), and tell them apart at index 0 (R13).
H3. `recon y0 y1 = ![y0, y1 - y0]`. The products: `simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]`
    proves `(A *ᵥ x) 0 = x 0 + x 1` and `(A *ᵥ v) 1 = v 1`. The induction shows `traj A x k 1 = x 1`; its case
    `succ` is `rw [traj, hstep, ih]`. The starts: `refine ⟨![0, 0], ![1, 0], ?_, ?_⟩`, and for `≠`:
    `intro h; have h0 := congrFun h 0; simp at h0`.
-/
