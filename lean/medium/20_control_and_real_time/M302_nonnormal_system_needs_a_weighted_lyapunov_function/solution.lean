/- M302 | A non-normal system needs a weighted Lyapunov function | 10-15 min | Matrix, mulVec, dotProduct, Lyapunov, nlinarith, positivity, mathlib
GOAL
  The state `x : Fin 2 → ℝ` moves to `A x` in one time step. Both eigenvalues of `A` are 1/2, but `A` is non-normal
  (`A Aᵀ ≠ Aᵀ A`). Prove three facts: the plain energy `x·x` can grow in a step; the weighted energy
  `V x = x·(P x)`, with weight matrix `P`, at least halves in every step; and `V x` is positive for `x ≠ 0`.

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace M302

-- BEGIN SPEC
/-- one time step of the system is `x ↦ A *ᵥ x` -/
noncomputable def A : Matrix (Fin 2) (Fin 2) ℝ := !![1/2, 1; 0, 1/2]

/-- the weight: the second coordinate counts 8 times as much as the first -/
def P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 8]

/-- the weighted energy `xᵀ P x` -/
def V (x : Fin 2 → ℝ) : ℝ := x ⬝ᵥ (P *ᵥ x)
-- END SPEC

/- SKELETON · energy_can_grow
  1. Choose a state whose energy grows (try the two unit vectors on paper): R1
  2. Evaluate both sides, in one `simp`:                                    R2–R6
  3. Only if an inequality between numbers is left (it depends on the state): W5
-/
-- BEGIN SPEC
theorem energy_can_grow : ∃ x : Fin 2 → ℝ, x ⬝ᵥ x < (A *ᵥ x) ⬝ᵥ (A *ᵥ x) :=
-- END SPEC
  by
    refine ⟨![0, 1], ?_⟩
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/- SKELETON · V_halves
  1. Turn the goal into a polynomial inequality in `x 0`, `x 1`, in one
     `simp` with the three definitions and the names in R3, R4, R5:         R2–R6
  2. On paper: write (right side) - (left side) as one square `e ^ 2`:      W4
  3. Give Lean the fact `0 ≤ e ^ 2`:                                        R7, R8
-/
-- BEGIN SPEC
theorem V_halves (x : Fin 2 → ℝ) : V (A *ᵥ x) ≤ (1/2) * V x :=
-- END SPEC
  by
    simp [V, A, P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    -- WHY: V x / 2 - V (A x) = (x 0 / 2 - x 1) ^ 2; `nlinarith` does not find this square by itself
    nlinarith [sq_nonneg (x 0 / 2 - x 1)]

/- SKELETON · V_pos
  1. hV : V x = x 0 ^ 2 + 8 * x 1 ^ 2          (`simp` as before, then R9)  R2–R6, R9
     and replace `V x` in the goal:                                         rw [hV]
  2. Is `x 0` zero?                                                         R11
  3. Case `x 0 = 0`:
       h1 : x 1 ≠ 0      because otherwise `x = 0`, against `hx`:           R12 → R13 → R14 → R15
       finish, with `h1` in the context:                                    R10
  4. Case `¬x 0 = 0`:                                                       R10
-/
-- BEGIN SPEC
theorem V_pos (x : Fin 2 → ℝ) (hx : x ≠ 0) : 0 < V x :=
-- END SPEC
  by
    have hV : V x = x 0 ^ 2 + 8 * x 1 ^ 2 := by
      simp [V, P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hV]
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := by
        intro h1
        apply hx
        ext i
        fin_cases i
        · exact h0
        · exact h1
      positivity
    · positivity

end M302

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything becomes a statement about the two real numbers `x 0` and `x 1` (R2–R6). For the growth, a state
    with first coordinate 0 works: `A` moves its second coordinate into the first at full size.
H2. Halving: `V x / 2 - V (A x)` is a perfect square in `x 0`, `x 1`; hand that square to `nlinarith` (R7, R8).
    Positivity: write `V x` with `^ 2`, split on `x 0 = 0` (R11); `positivity` (R10) needs one coordinate `≠ 0`.
H3. Growth: `refine ⟨![0, 1], ?_⟩`. The `simp` call: `simp [V, A, P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]`.
    Halving: `nlinarith [sq_nonneg (x 0 / 2 - x 1)]`.
    `h1`: `intro h1; apply hx; ext i; fin_cases i`, then `exact h0` and `exact h1`.
-/
