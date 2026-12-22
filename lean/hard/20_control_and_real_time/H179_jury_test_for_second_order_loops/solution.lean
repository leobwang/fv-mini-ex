/- H179 | Jury test for second-order loops | 45-75 min | control, Jury test, eigenvalues, Complex.re/im, normSq, norm, mulVec, nlinarith, linear_combination, mathlib
GOAL
  A double integrator is a cart on a line with position `x 0` and velocity `x 1`. In each time step the position
  gains the velocity, and the velocity gains the command `u`. The controller sets `u = -k1 * x 0 - k2 * x 1`, where
  the real numbers `k1`, `k2` are the gains. The controlled cart then moves from `x` to `M k1 k2 *ᵥ x` in one step
  (matrix times vector). A complex number `μ` is an eigenvalue of `M k1 k2` with eigenvector `v ≠ 0` when
  `M k1 k2 *ᵥ v = μ • v`: along `v` one step only multiplies by `μ`, so this motion dies out exactly when `‖μ‖ < 1`.
  `‖z‖` is the absolute value of the complex number `z`.
  `jury_test`: if the real coefficients satisfy `|a0| < 1` and `|a1| < 1 + a0`, then every complex root of
  `z ^ 2 + a1 * z + a0` has `‖z‖ < 1`. The test never computes a root. The two conditions are also necessary, but
  only this direction is proved here.
  `eigenvalue_is_root`: every eigenvalue of `M k1 k2` is a root of a quadratic with coefficients made from the gains.
  `loop_is_stable`: two inequalities on the gains put every eigenvalue inside the unit circle.

GUIDE
  Entries R1–R23: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace H179

-- BEGIN SPEC
/-- one step of the double integrator under `u = -k1 * x 0 - k2 * x 1`, with complex entries -/
def M (k1 k2 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; -(k1 : ℂ), 1 - (k2 : ℂ)]
-- END SPEC

/- SKELETON · re_im_parts   (milestone 1: used by milestone 2 and by `jury_test`)
  One complex equation is two real ones. Replace the `sorry` by tactics.
  1. Take the real part and the imaginary part of `hz`:                        R1, twice
  2. Evaluate both, with one `simp`:                                           R2
       hre : z.re * z.re - z.im * z.im + a1 * z.re + a0 = 0
       him : z.re * z.im + z.im * z.re + a1 * z.im = 0
  3. Split the `∧`. Both parts are `hre` and `him`, written differently:       `constructor`, R3
-/
-- MILESTONE (optional: change or delete)
theorem re_im_parts {a1 a0 : ℝ} {z : ℂ} (hz : z ^ 2 + a1 * z + a0 = 0) :
    z.re ^ 2 - z.im ^ 2 + a1 * z.re + a0 = 0 ∧ z.im * (2 * z.re + a1) = 0 := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp [pow_two] at hre him
  constructor <;> linarith

/- SKELETON · normSq_of_im_ne_zero   (milestone 2: the non-real roots, used by `jury_test`)
  `Complex.normSq z` is |z|². A non-real root comes with its conjugate, and the
  product of the two roots is `a0`. No root formula is needed:
  1. Both equations of milestone 1:                                            R4
  2. A product is 0 and its first factor is not:                               R5
       hx : 2 * z.re + a1 = 0
  3. Write |z|² with the two parts of `z`:                                     R6
       checkpoint: ⊢ z.re * z.re + z.im * z.im = a0
  4. The goal is a combination of `hre` and `hx`. Find the two factors
     on paper: how does `z.im ^ 2` get its sign, and what removes `a1`?        R7
-/
-- MILESTONE (optional: change or delete)
theorem normSq_of_im_ne_zero {a1 a0 : ℝ} {z : ℂ} (hz : z ^ 2 + a1 * z + a0 = 0) (hy : z.im ≠ 0) :
    Complex.normSq z = a0 := by
  obtain ⟨hre, him⟩ := re_im_parts hz
  have hx := (mul_eq_zero.mp him).resolve_left hy
  rw [Complex.normSq_apply]
  linear_combination (-1) * hre + z.re * hx

/- SKELETON · abs_real_root_lt_one   (milestone 3: the real roots, used by `jury_test`)
  On paper: `x ^ 2 + a1 * x + a0` is positive at 1 and at -1, and it stays
  positive further out, because `|a0| < 1`.
  1. Turn every `|…| < …` into two inequalities, and split them:               R8, R4
       h0l : -1 < a0    h0r : a0 < 1    h1l : -(1 + a0) < a1    h1r : a1 < 1 + a0
  2. Two goals, `-1 < x` and `x < 1`. In each, assume the opposite:            `constructor`, R9
       checkpoint (first goal): hc : x ≤ -1 ⊢ False
  3. Contradiction with `hx`, by multiplying inequalities:                     R10
-/
-- MILESTONE (optional: change or delete)
theorem abs_real_root_lt_one {a1 a0 x : ℝ} (h0 : |a0| < 1) (h1 : |a1| < 1 + a0)
    (hx : x ^ 2 + a1 * x + a0 = 0) : |x| < 1 := by
  rw [abs_lt] at *
  obtain ⟨h0l, h0r⟩ := h0
  obtain ⟨h1l, h1r⟩ := h1
  -- WHY: for x ≤ -1 the quadratic is above (x + 1) * (x + a0) ≥ 0, a product `nlinarith` finds.
  constructor
  · by_contra hc
    push Not at hc
    nlinarith
  · by_contra hc
    push Not at hc
    nlinarith

/- SKELETON · jury_test   (after milestones 1, 2, 3)
  Replace the `sorry` by `by` and indented tactics.
  1. Square the goal, then write ‖z‖² as `normSq`:                             R11 → R12
       checkpoint: ⊢ Complex.normSq z < 1
  2. Is `z.im = 0`?                                                            R13
  3. Yes (a real root):
       the real equation from milestone 1, with `z.im` replaced by 0           R4, R14
       milestone 3 for `z.re`; its equation is `hre`, written differently      R15, R3
         hx : |z.re| < 1
       write `normSq` with the two parts, and `z.im` as 0                      R6, R14
         checkpoint: ⊢ z.re * z.re + 0 * 0 < 1
       square `hx` as well, and finish                                         R16, R3
  4. No (a conjugate pair):
       milestone 2 turns the goal into an inequality on `a0`                   R14
         checkpoint: ⊢ a0 < 1
       this is one half of `h0`                                                R8
-/
-- BEGIN SPEC
theorem jury_test (a1 a0 : ℝ) (h0 : |a0| < 1) (h1 : |a1| < 1 + a0) (z : ℂ)
    (hz : z ^ 2 + a1 * z + a0 = 0) : ‖z‖ < 1 :=
-- END SPEC
  by
    rw [← sq_lt_one_iff₀ (norm_nonneg z), Complex.sq_norm]
    by_cases hy : z.im = 0
    · obtain ⟨hre, -⟩ := re_im_parts hz
      rw [hy] at hre
      have hx : |z.re| < 1 := abs_real_root_lt_one h0 h1 (by linarith)
      rw [Complex.normSq_apply, hy]
      rw [← sq_lt_one_iff_abs_lt_one] at hx
      linarith
    · rw [normSq_of_im_ne_zero hz hy]
      exact (abs_lt.mp h0).2

/- SKELETON · eigenvector_shape   (milestone 4: used by `eigenvalue_is_root`)
  1. Row 0 of the vector equation `h`, evaluated:                              R17 → R18
       hr : v 0 + v 1 = μ * v 0
  2. Solve it for `v 1`:                                                       R7
       hs : v 1 = (μ - 1) * v 0
  3. Split the `∧`. The second part is `hs`:                                   `constructor`, `exact`
  4. First part, `v 0 ≠ 0`: assume `v 0 = 0`.                                  `intro hz`
       checkpoint: hz : v 0 = 0 ⊢ False
     Then `v` is the zero vector, against `hv`. Show that entry by
     entry:                                                                    R19
       entry 0 is the assumption; entry 1 follows with `hs`                    R20
-/
-- MILESTONE (optional: change or delete)
theorem eigenvector_shape {k1 k2 : ℝ} {v : Fin 2 → ℂ} {μ : ℂ} (hv : v ≠ 0)
    (h : M k1 k2 *ᵥ v = μ • v) : v 0 ≠ 0 ∧ v 1 = (μ - 1) * v 0 := by
  have hr := congrFun h 0
  simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hr
  have hs : v 1 = (μ - 1) * v 0 := by linear_combination hr
  refine ⟨?_, hs⟩
  intro hz
  apply hv
  ext i
  fin_cases i
  · exact hz
  · simp [hs, hz]

/- SKELETON · eigenvalue_is_root   (after milestone 4)
  1. Both facts of milestone 4:                                                R4
  2. Row 1 of `h`, evaluated, with `v 1` replaced:                             R17 → R18 → R14
       hr : -(↑k1 * v 0) + (1 - ↑k2) * ((μ - 1) * v 0) = μ * ((μ - 1) * v 0)
  3. Every term has the factor `v 0`, which is not 0. Give the goal
     this factor too:                                                          R21
       checkpoint: ⊢ (μ ^ 2 + (↑k2 - 2) * μ + (1 - ↑k2 + ↑k1)) * v 0 = 0 * v 0
  4. The goal is now a multiple of `hr`:                                       R7
-/
-- BEGIN SPEC
theorem eigenvalue_is_root (k1 k2 : ℝ) (v : Fin 2 → ℂ) (μ : ℂ) (hv : v ≠ 0)
    (h : M k1 k2 *ᵥ v = μ • v) : μ ^ 2 + (k2 - 2) * μ + (1 - k2 + k1) = 0 :=
-- END SPEC
  by
    obtain ⟨hv0, hv1⟩ := eigenvector_shape hv h
    have hr := congrFun h 1
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hr
    rw [hv1] at hr
    -- WHY: `hr` carries a factor `v 0`; the goal needs it too before the two can match.
    apply mul_right_cancel₀ hv0
    linear_combination (-1) * hr

/- SKELETON · loop_is_stable   (after both theorems above)
  1. The quadratic for `μ`, from `eigenvalue_is_root`:                         R15
  2. Read off its coefficients `a1` and `a0`, and apply `jury_test` to them.
     The two inequalities are `h0` and, written differently, `h1`:             R22, R3
     The equation is left. Its coefficients are casts of real expressions
     such as `↑(k2 - 2)`.
  3. Move the casts inside; then it is the equation of step 1:                 R23, `exact`
-/
-- BEGIN SPEC
theorem loop_is_stable (k1 k2 : ℝ) (h0 : |1 - k2 + k1| < 1) (h1 : |k2 - 2| < 2 - k2 + k1)
    (v : Fin 2 → ℂ) (μ : ℂ) (hv : v ≠ 0) (h : M k1 k2 *ᵥ v = μ • v) : ‖μ‖ < 1 :=
-- END SPEC
  by
    have hc := eigenvalue_is_root k1 k2 v μ hv h
    apply jury_test (k2 - 2) (1 - k2 + k1) h0 (by linarith)
    push_cast
    exact hc

end H179

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The coefficients are real, so a root is either real or half of a conjugate pair, and you never need a root
    formula. For the pair, |z|² is the product of the roots. For a real root, compare the sign of the quadratic
    at 1 and at -1 with its sign further out. For the matrix, row 0 of `h` gives `v 1`, and row 1 the quadratic.
H2. Milestone 1 is R1, R2, R3. In milestone 2 the factors for `hre` and `hx` (R7) are a number and a part of `z`.
    Milestone 3, for `x ≤ -1`: `a1 * x ≥ (1 + a0) * x`, so the quadratic is at least `(x + 1) * (x + a0)`.
    `jury_test`: R11 → R12, then R13 and one milestone in each case. `eigenvalue_is_root`: row 1, then R21.
H3. Milestone 2 ends with `linear_combination (-1) * hre + z.re * hx`. Milestone 3: both goals are
    `by_contra hc`, `push Not at hc`, `nlinarith`. `jury_test` starts with
    `rw [← sq_lt_one_iff₀ (norm_nonneg z), Complex.sq_norm]`, `by_cases hy : z.im = 0`; its second case is
    `rw [normSq_of_im_ne_zero hz hy]`, `exact (abs_lt.mp h0).2`.
    Row `i`: `have hr := congrFun h i`, `simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hr`.
    `eigenvalue_is_root` ends with `apply mul_right_cancel₀ hv0`, `linear_combination (-1) * hr`.
    `loop_is_stable`: `apply jury_test (k2 - 2) (1 - k2 + k1) h0 (by linarith)`, then `push_cast`.
-/
