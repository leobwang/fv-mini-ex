/- M402 | Velocity-level constraints drift: the pendulum rod keeps growing | 15 min | EuclideanSpace, inner product, norm_add_sq_real, induction, Finset.sum_range_succ, mathlib
GOAL
  A pendulum bob at position `x` in the plane `V2` hangs from a pivot at the origin; the rod length is the norm
  `‖x‖`. `g` is the gravity vector, `v` the velocity, `h` the time step. A rigid rod allows no velocity along `x`,
  so each `step` adds `h • g` to `v`, removes the part along `x` (`proj x`), and then moves the bob in a straight
  line with the new velocity. `run … k` is the state `(position, velocity)` after `k` steps from `(x0, v0)`.
  Each new velocity is orthogonal to the rod as it was at the start of the step, yet the rod grows. Prove:
  one step adds exactly `h ^ 2 * ‖new velocity‖ ^ 2` to the squared length; after `k` steps the squared length is
  `‖x0‖ ^ 2` plus the sum of all these terms. So the error never shrinks, and it grows whenever the bob moves.

GUIDE
  Entries R1–R21: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open scoped InnerProductSpace

namespace M402

-- BEGIN SPEC
abbrev V2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The velocity `u` without its part along the rod `x`. -/
noncomputable def proj (x u : V2) : V2 := u - (⟪x, u⟫_ℝ / ‖x‖ ^ 2) • x

/-- One time step on a state `(position, velocity)`: gravity, projection, then a straight move. -/
noncomputable def step (h : ℝ) (g : V2) (s : V2 × V2) : V2 × V2 :=
  let u := proj s.1 (s.2 + h • g)
  (s.1 + h • u, u)

/-- The state `(position, velocity)` after `k` steps from `(x0, v0)`. -/
noncomputable def run (h : ℝ) (g x0 v0 : V2) : ℕ → V2 × V2
  | 0 => (x0, v0)
  | k + 1 => step h g (run h g x0 v0 k)
-- END SPEC

/- SKELETON · step_lengthens_rod
  1. Add two facts, each with its own proof:                               `have`
       hn : ‖x‖ ^ 2 ≠ 0                                                    R5
       ho : the projected velocity is orthogonal to `x`, as an inner product equal to 0
         unfold `proj`, expand the inner product over `-` and `•`          R1 → R2 → R3
         turn `⟪x, x⟫_ℝ` into a norm                                       R4
           ⟪x, u⟫_ℝ - ⟪x, u⟫_ℝ / ‖x‖ ^ 2 * ‖x‖ ^ 2 = 0
         cancel the division, then close                                   R6 → R7
  2. In the main goal, expand the squared norm of the sum on the left:     R8
       ‖x‖ ^ 2 + 2 * ⟪x, h • proj x u⟫_ℝ + ‖h • proj x u‖ ^ 2 = ‖x‖ ^ 2 + h ^ 2 * ‖proj x u‖ ^ 2
  3. The middle term: pull `h` out, then use `ho`:                         R3, rw [ho]
  4. The last term: pull `h` out of the norm and out of the square:        R9 → R10 → R11
       ‖x‖ ^ 2 + 2 * (h * 0) + h ^ 2 * ‖proj x u‖ ^ 2 = ‖x‖ ^ 2 + h ^ 2 * ‖proj x u‖ ^ 2
  5. Finish the algebra:                                                   R12
-/
-- BEGIN SPEC
theorem step_lengthens_rod (h : ℝ) (x u : V2) (hx : x ≠ 0) :
    ‖x + h • proj x u‖ ^ 2 = ‖x‖ ^ 2 + h ^ 2 * ‖proj x u‖ ^ 2 :=
-- END SPEC
  by
    have hn : ‖x‖ ^ 2 ≠ 0 := by positivity
    have ho : ⟪x, proj x u⟫_ℝ = 0 := by
      rw [proj, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      rw [div_mul_cancel₀ _ hn, sub_self]
    rw [norm_add_sq_real]
    rw [inner_smul_right, ho]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring

/- SKELETON · rod_length_drift
  1. Induction on the number of steps `k`:                                 R13
  2. Case 0: `run` at 0 is the start, and the sum is empty:                R14
  3. Case `k + 1`: `step_lengthens_rod` will describe the last step, but it has a hypothesis about the
     position after `k` steps. State that fact and prove it first:         `have`
       everything that `ih` adds to `‖x0‖ ^ 2` is ≥ 0                      R20
       `‖x0‖ ^ 2` is > 0                                                   R5
       suppose the fact fails; then `ih` contradicts these two             R18 → R19 → R21
  4. Split the last term off the sum:                                      R15
  5. Unfold the last step, `run` and then `step`, and compute the pairs:   R16 → R17
  6. Rewrite with `step_lengthens_rod` (give it your fact), then with `ih`. No `run … (k + 1)` is left.
  7. Finish the algebra:                                                   R12
-/
-- BEGIN SPEC
theorem rod_length_drift (h : ℝ) (g x0 v0 : V2) (hx0 : x0 ≠ 0) (k : ℕ) :
    ‖(run h g x0 v0 k).1‖ ^ 2
      = ‖x0‖ ^ 2 + h ^ 2 * ∑ j ∈ Finset.range k, ‖(run h g x0 v0 (j + 1)).2‖ ^ 2 :=
-- END SPEC
  by
    induction k with
    | zero => simp [run]
    | succ k ih =>
      have hk : (run h g x0 v0 k).1 ≠ 0 := by
        -- WHY: not `positivity`. With `ih` in the context it times out on this sum over `run`; so it does with `h1`.
        have hs : 0 ≤ h ^ 2 * ∑ j ∈ Finset.range k, ‖(run h g x0 v0 (j + 1)).2‖ ^ 2 :=
          mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun j _ => sq_nonneg _)
        have h1 : 0 < ‖x0‖ ^ 2 := by positivity
        intro h0
        rw [h0, norm_zero] at ih
        linarith
      rw [Finset.sum_range_succ]
      rw [run, step]
      dsimp only
      rw [step_lengthens_rod h _ _ hk, ih]
      ring

end M402

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One step is Pythagoras: the bob moves at a right angle to the rod, so the new rod is the hypotenuse. Prove the
    right angle first. For the run, ask what `step_lengthens_rod` needs at step `k` and why it is true there.
H2. The right angle is `⟪x, proj x u⟫_ℝ = 0` (R1–R4, R6, R7). Then `norm_add_sq_real` (R8) expands the square.
    For the run, the fact to carry is `(run h g x0 v0 k).1 ≠ 0`: by `ih` the squared length is at least
    `‖x0‖ ^ 2 > 0` (R20, R5), so it is not 0 (R18, R19, R21).
H3. Step: `rw [proj, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hn, sub_self]`
    proves `ho`; then `rw [norm_add_sq_real, inner_smul_right, ho, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]`.
    Run, with `hk` the carried fact: `rw [Finset.sum_range_succ, run, step]`, `dsimp only`,
    `rw [step_lengthens_rod h _ _ hk, ih]`, `ring`.
-/
