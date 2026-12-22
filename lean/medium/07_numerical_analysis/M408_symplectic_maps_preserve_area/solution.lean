/- M408 | Symplectic maps preserve area | 15-20 min | Matrix, mulVec, det_fin_two_of, volume, addHaar_image_linearMap, ENNReal, mathlib
GOAL
  Harmonic oscillator q' = p, p' = -ω²q (`q` position, `p` momentum, `ω` angular frequency), integrated with
  step `h`. Show that one step of explicit Euler, symplectic Euler and Störmer–Verlet (leapfrog) is a 2×2
  matrix acting on the state (q, p), compute the three determinants, and conclude: the last two methods keep
  the area `volume S` of every set `S` of states, while explicit Euler strictly enlarges it whenever it is
  neither 0 nor infinite (and `ω`, `h` are nonzero).

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix MeasureTheory

namespace M408

-- BEGIN SPEC
/-- explicit Euler; a state `x : Fin 2 → ℝ` holds the position `x 0` and the momentum `x 1` -/
def eulerStep (ω h : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 + h * x 1, x 1 - h * ω ^ 2 * x 0]

/-- symplectic Euler: new momentum first, then the position moves with the new momentum -/
def sympStep (ω h : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let p' := x 1 - h * ω ^ 2 * x 0
  ![x 0 + h * p', p']

/-- Störmer–Verlet: half a step of momentum, a full step of position, half a step of momentum -/
noncomputable def verletStep (ω h : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  let pHalf := x 1 - h / 2 * ω ^ 2 * x 0
  let q' := x 0 + h * pHalf
  ![q', pHalf - h / 2 * ω ^ 2 * q']

def eulerMat (ω h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, h; -(h * ω ^ 2), 1]

def sympMat (ω h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - h ^ 2 * ω ^ 2, h; -(h * ω ^ 2), 1]

noncomputable def verletMat (ω h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - h ^ 2 * ω ^ 2 / 2, h; -(h * ω ^ 2) * (1 - h ^ 2 * ω ^ 2 / 4), 1 - h ^ 2 * ω ^ 2 / 2]
-- END SPEC

/- SKELETON · steps_are_matrices
  1. Split the three equations:                                             refine ⟨?_, ?_, ?_⟩
  2. Equation between functions → one goal per component (six in all):      R1, then fin_cases i
  3. In each goal, unfold the step and the matrix, and expand the product:  one `simp` with R2–R6
       (name R4, R5, R6 yourself, or `simp` stops at `vecHead x`: W1)
  4. Finish the polynomial identities that are left:                        ring
-/
-- BEGIN SPEC
theorem steps_are_matrices (ω h : ℝ) :
    eulerStep ω h = (fun x => eulerMat ω h *ᵥ x) ∧
    sympStep ω h = (fun x => sympMat ω h *ᵥ x) ∧
    verletStep ω h = (fun x => verletMat ω h *ᵥ x) :=
-- END SPEC
  by
    refine ⟨?_, ?_, ?_⟩ <;> ext x i <;> fin_cases i <;>
      simp [eulerStep, eulerMat, sympStep, sympMat, verletStep, verletMat, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;>
      ring

/- SKELETON · step_dets
  1. Split the three equations:                                             refine ⟨?_, ?_, ?_⟩
  2. In each: replace the matrix name by its literal, take the determinant: rw [name], R7
  3. Finish the polynomial identity:                                        ring
-/
-- BEGIN SPEC
theorem step_dets (ω h : ℝ) :
    (eulerMat ω h).det = 1 + h ^ 2 * ω ^ 2 ∧ (sympMat ω h).det = 1 ∧ (verletMat ω h).det = 1 :=
-- END SPEC
  by
    refine ⟨?_, ?_, ?_⟩
    · rw [eulerMat, Matrix.det_fin_two_of]; ring
    · rw [sympMat, Matrix.det_fin_two_of]; ring
    · rw [verletMat, Matrix.det_fin_two_of]; ring

/- SKELETON · area_image_mulVec
  1. Write `M.det` as the determinant of the linear map `toLin' M`:         R8
  2. The goal is now Mathlib's scaling theorem for that linear map:         R9 with R10
-/
-- BEGIN SPEC
theorem area_image_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (S : Set (Fin 2 → ℝ)) :
    volume ((fun x => M *ᵥ x) '' S) = ENNReal.ofReal |M.det| * volume S :=
-- END SPEC
  by
    rw [← LinearMap.det_toLin' M]
    -- WHY: `⇑(toLin' M)` unfolds to `fun x => M *ᵥ x`, so `exact` accepts the library statement
    exact Measure.addHaar_image_linearMap volume (Matrix.toLin' M) S

/- SKELETON · symplectic_steps_preserve_area
  1. Split the two equations:                                               constructor
  2. In each: step → matrix, area → |det|, det → 1, by `rw` with the three
     theorems above (take the conjunct you need as in R11):                 R11
  3. Remove the factor `ENNReal.ofReal |1|`:                                R12
-/
-- BEGIN SPEC
theorem symplectic_steps_preserve_area (ω h : ℝ) (S : Set (Fin 2 → ℝ)) :
    volume (sympStep ω h '' S) = volume S ∧ volume (verletStep ω h '' S) = volume S :=
-- END SPEC
  by
    constructor
    · rw [(steps_are_matrices ω h).2.1, area_image_mulVec, (step_dets ω h).2.1, abs_one,
        ENNReal.ofReal_one, one_mul]
    · rw [(steps_are_matrices ω h).2.2, area_image_mulVec, (step_dets ω h).2.2, abs_one,
        ENNReal.ofReal_one, one_mul]

/- SKELETON · euler_step_inflates_area
  1. hpos : 0 < h ^ 2 * ω ^ 2                                               R13
  2. Rewrite the right side as in the previous theorem, and drop the |·|:   R11, R14
  3. h1 : 1 < ENNReal.ofReal (1 + h ^ 2 * ω ^ 2)                            R15, then linarith (uses hpos)
  4. Multiply `h1` by `volume S`, which is neither 0 nor ∞; tidy `1 * _`:   R16
-/
-- BEGIN SPEC
theorem euler_step_inflates_area (ω h : ℝ) (hω : ω ≠ 0) (hh : h ≠ 0) (S : Set (Fin 2 → ℝ))
    (h0 : volume S ≠ 0) (hfin : volume S ≠ ⊤) :
    volume S < volume (eulerStep ω h '' S) :=
-- END SPEC
  by
    have hpos : 0 < h ^ 2 * ω ^ 2 := by positivity
    rw [(steps_are_matrices ω h).1, area_image_mulVec, (step_dets ω h).1, abs_of_pos (by linarith)]
    have h1 : 1 < ENNReal.ofReal (1 + h ^ 2 * ω ^ 2) := by
      rw [ENNReal.one_lt_ofReal]
      linarith
    have h2 := ENNReal.mul_lt_mul_left h0 hfin h1
    rw [one_mul] at h2
    exact h2

end M408

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. All the calculus is in one library fact: a linear map multiplies area by |det| (R9). The rest turns each
    step into a matrix (R1–R6) and computes a 2×2 determinant (R7).
H2. Matrices: check both components of the vector equation, `simp` with the definitions and R4–R6, `ring`.
    Area: rewrite with `steps_are_matrices`, `area_image_mulVec`, `step_dets`, in that order (R11), then clean
    up the factor (R12). Euler: the factor is `1 + h²ω² > 1`; multiply that inequality by `volume S` (R16).
H3. Components: `ext x i`, `fin_cases i`, then `simp [<step>, <matrix>, Matrix.mulVec, dotProduct, Fin.sum_univ_two]`.
    Scaling: `rw [← LinearMap.det_toLin' M]`, then `Measure.addHaar_image_linearMap volume (Matrix.toLin' M) S`.
    Symplectic Euler: `rw [(steps_are_matrices ω h).2.1, area_image_mulVec, (step_dets ω h).2.1, abs_one, …]`.
    Explicit Euler, last step: `have h2 := ENNReal.mul_lt_mul_left h0 hfin h1`, then `rw [one_mul] at h2`.
-/
