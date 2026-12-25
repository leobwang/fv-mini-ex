/- E163 | Trajectory of a linear state-space system | 3 min | structural recursion, induction, Matrix.mulVec, mulVec_mulVec, pow_succ', mathlib
GOAL
  A linear plant without input moves in discrete steps `k = 0, 1, 2, …`. Its state is a vector
  `x : Fin n → ℝ` of `n` real numbers, and one step multiplies it by a fixed real `n × n` matrix `A`
  (`A *ᵥ x` is matrix times vector). `traj A x0 k` is the state after `k` steps from the start `x0`.
  Prove the closed form `traj A x0 k = (A ^ k) *ᵥ x0`, and time invariance: running `j + k` steps from
  `x0` is the same as running `k` steps from the state reached after `j`.
  Two sittings are possible: finish the closed form (`traj_eq_pow`) first; time invariance (`traj_add`) is a
  second induction that does not use it.

GUIDE
  Entries R1–R9: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace E163

-- BEGIN SPEC
def traj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x0 : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x0
  | k + 1 => A *ᵥ traj A x0 k
-- END SPEC

/- SKELETON · traj_eq_pow
  1. Induction on the number of steps `k`:                                  R1
  2. Case zero. Unfold `traj` at 0:                                         R2
       x0 = A ^ 0 *ᵥ x0
     The zeroth power is the identity matrix, which changes no vector:      R3 → R4
  3. Case succ. Unfold `traj` at `k + 1`, then use the hypothesis:          R2, rw [ih]
       A *ᵥ A ^ k *ᵥ x0 = A ^ (k + 1) *ᵥ x0
     Two matrices applied in turn → their product applied once:             R5
       (A * A ^ k) *ᵥ x0 = A ^ (k + 1) *ᵥ x0
     Split the power with the new factor on the LEFT:                       R6 (not R7)
-/
-- BEGIN SPEC
theorem traj_eq_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x0 : Fin n → ℝ) (k : ℕ) :
    traj A x0 k = (A ^ k) *ᵥ x0 :=
-- END SPEC
  by
    induction k with
    | zero => rw [traj, pow_zero, one_mulVec]
    | succ k ih =>
      -- WHY: `pow_succ'` puts the new `A` on the left, where `traj` puts it; `pow_succ` leaves `A ^ k * A`.
      rw [traj, ih, mulVec_mulVec, pow_succ']

/- SKELETON · traj_add
  1. Induction on `k`, the steps run AFTER the restart; `j` stays fixed:    R1
  2. Case zero. Clean up `j + 0`, then unfold `traj` at 0:                  R8, R2
  3. Case succ. Regroup so that the time has the form `… + 1`:              R9
       traj A x0 (j + k + 1) = traj A (traj A x0 j) (k + 1)
     Unfold `traj` once on each side:                                       R2, R2
       A *ᵥ traj A x0 (j + k) = A *ᵥ traj A (traj A x0 j) k
     Use the hypothesis:                                                    rw [ih]
-/
-- BEGIN SPEC
theorem traj_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x0 : Fin n → ℝ) (j k : ℕ) :
    traj A x0 (j + k) = traj A (traj A x0 j) k :=
-- END SPEC
  by
    induction k with
    | zero => rw [Nat.add_zero, traj]
    | succ k ih => rw [← Nat.add_assoc, traj, traj, ih]

end E163

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `traj` is defined by recursion on the time, so both proofs are inductions on `k` (R1). `rw [traj]` (R2)
    applies one defining equation.
H2. Closed form, case succ: after unfolding and `rw [ih]` the left side applies `A` to `A ^ k *ᵥ x0`. Merge the
    two matrices (R5), then split `A ^ (k + 1)` in the matching order (R6).
    Time invariance, case succ: `j + (k + 1)` must become `j + k + 1` (R9) before `traj` unfolds on the left.
H3. Closed form: `rw [traj, ih, mulVec_mulVec, pow_succ']`.
    Time invariance: `rw [← Nat.add_assoc, traj, traj, ih]`.
-/
