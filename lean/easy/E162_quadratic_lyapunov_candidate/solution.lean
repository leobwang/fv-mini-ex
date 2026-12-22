/- E162 | A quadratic Lyapunov candidate | 2-3 min | Matrix, mulVec, dotProduct, Fin.sum_univ_two, ring, mathlib
GOAL
  A plant in discrete time has a state `x : Fin 2 → ℝ`, two real numbers `x 0` and `x 1`. A Lyapunov function
  `V` gives each nonzero state a positive "energy" that every step lowers, which proves the plant stable. The
  usual candidate is the quadratic form `V x = xᵀPx` with a symmetric matrix `P`, written `x ⬝ᵥ (P *ᵥ x)` in
  Mathlib (`*ᵥ` is matrix times vector, `⬝ᵥ` is the dot product). For `P = [[2, 1], [1, 3]]`, write `V x` out
  as a polynomial.

GUIDE
  Entries R1–R6: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace E162

-- BEGIN SPEC
def P : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 3]

def V (x : Fin 2 → ℝ) : ℝ := x ⬝ᵥ (P *ᵥ x)
-- END SPEC

/- SKELETON · V_eq
  1. One `simp` with the names `V` and `P` and the three expansions:        R1, R2 → R3 → R4
     (`simp` itself reads the entries of the literal `P`)                   R5
     It leaves the two rows, each multiplied by its coordinate of `x`:
       x 0 * (2 * x 0 + x 1) + x 1 * (x 0 + 3 * x 1) = 2 * x 0 ^ 2 + 2 * x 0 * x 1 + 3 * x 1 ^ 2
  2. Multiply out and collect terms:                                        R6
-/
-- BEGIN SPEC
theorem V_eq (x : Fin 2 → ℝ) : V x = 2 * x 0 ^ 2 + 2 * x 0 * x 1 + 3 * x 1 ^ 2 :=
-- END SPEC
  by
    simp [V, P, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring

end E162

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Nothing here is specific to stability: `V x` is a finite sum hidden behind two names and two notations.
    Unfold the names (R1) and the notations (R2, R3).
H2. After unfolding, the sums run over `Fin 2`, so each has two terms (R4). One `simp` can do R1–R5; the
    polynomial identity that is left needs a different tactic (R6).
H3. `simp [V, P, dotProduct, Matrix.mulVec, Fin.sum_univ_two]`, then `ring`.
-/
