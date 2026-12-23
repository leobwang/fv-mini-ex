/- M403 | Baumgarte stabilization shrinks the constraint error geometrically | 15-20 min | EuclideanSpace, inner product, field_simp, induction, closed form, Tendsto, abs_lt, mathlib
GOAL
  A particle with position `x` and velocity `v` in the plane `V2` must stay on a line: all points with
  `⟪n, x⟫_ℝ = d`, where `n` is the unit normal of the line and `⟪·,·⟫_ℝ` is the inner (dot) product.
  `C n d x = ⟪n, x⟫_ℝ - d` is the constraint error, the signed distance from the line. One time step `bstep` of
  length `h` adds the acceleration `g` to the velocity, corrects the velocity along `n`, then moves the particle.
  Correcting the velocity alone never repairs an old error, so Baumgarte's method aims for the normal velocity
  `-(β / h) * C`, which removes the fraction `β` of the error in each step. `run … k` is the state after `k` steps.
  Prove: one step gives exactly that normal velocity and multiplies the error by `1 - β`; after `k` steps the
  factor is `(1 - β) ^ k`; for `0 < β < 2` the error tends to 0; for `β = 1` it is 0 from the first step on;
  for `β = 0` it never changes.
BANNED: try?

GUIDE
  Entries R1–R17: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open scoped InnerProductSpace Topology
open Filter

namespace M403

-- BEGIN SPEC
abbrev V2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Constraint error: the signed distance of `x` from the line `⟪n, x⟫_ℝ = d` (for a unit vector `n`). -/
noncomputable def C (n : V2) (d : ℝ) (x : V2) : ℝ := ⟪n, x⟫_ℝ - d

/-- One time step on a state `(position, velocity)`: accelerate, correct the velocity along `n`, move. -/
noncomputable def bstep (n g : V2) (d h β : ℝ) (s : V2 × V2) : V2 × V2 :=
  let v1 := s.2 + h • g
  let v2 := v1 - (⟪n, v1⟫_ℝ + β / h * C n d s.1) • n
  (s.1 + h • v2, v2)

/-- The state `(position, velocity)` after `k` steps from `(x0, v0)`. -/
noncomputable def run (n g : V2) (d h β : ℝ) (x0 v0 : V2) : ℕ → V2 × V2
  | 0 => (x0, v0)
  | k + 1 => bstep n g d h β (run n g d h β x0 v0 k)
-- END SPEC

/- SKELETON · bstep_error
  1. Prove the second half first, as a fact `hv`: the first half needs it.          `have`
       unfold the step                                                              R1
       expand the inner product over `-`, then over `•`                             R2 → R3
       turn `⟪n, n⟫_ℝ` into a norm, and use the unit length                         R4, `rw [hn]`
         ⊢ ⟪n, s.2 + h • g⟫_ℝ - (⟪n, s.2 + h • g⟫_ℝ + β / h * C n d s.1) * 1 ^ 2 = -(β / h) * C n d s.1
       finish the algebra                                                           R5
  2. State how the new position depends on the new velocity, without unfolding it:  R6
  3. First half: rewrite with that fact, unfold `C`, expand the inner product,
     then use `hv`:                                                                 R7, R3, `rw [hv]`
       ⊢ ⟪n, s.1⟫_ℝ + h * (-(β / h) * (⟪n, s.1⟫_ℝ - d)) - d = (1 - β) * (⟪n, s.1⟫_ℝ - d)
     cancel `h`, then finish                                                        R8 → R5
-/
-- BEGIN SPEC
theorem bstep_error (n g : V2) (d h β : ℝ) (s : V2 × V2) (hn : ‖n‖ = 1) (hh : h ≠ 0) :
    C n d (bstep n g d h β s).1 = (1 - β) * C n d s.1 ∧
      ⟪n, (bstep n g d h β s).2⟫_ℝ = -(β / h) * C n d s.1 :=
-- END SPEC
  by
    -- WHY: `hv` comes first. The new position contains the new velocity, so its error follows from `hv`.
    have hv : ⟪n, (bstep n g d h β s).2⟫_ℝ = -(β / h) * C n d s.1 := by
      simp only [bstep]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
      ring
    have hx : (bstep n g d h β s).1 = s.1 + h • (bstep n g d h β s).2 := rfl
    constructor
    · rw [hx, C, inner_add_right, inner_smul_right, hv, C]
      field_simp
      ring
    · exact hv

/- SKELETON · run_error
  1. Induction on `k`:                                                              R9
  2. Case 0: unfold the `| 0` equation and clean up:                                `simp [run]`
  3. Case k + 1: unfold one step:                                                   R10
       ⊢ C n d (bstep n g d h β (run n g d h β x0 v0 k)).1 = (1 - β) ^ (k + 1) * C n d x0
     rewrite with one half of `bstep_error`, then with the induction hypothesis     R11, `rw [ih]`
     finish the algebra                                                             R5
-/
-- BEGIN SPEC
theorem run_error (n g : V2) (d h β : ℝ) (x0 v0 : V2) (hn : ‖n‖ = 1) (hh : h ≠ 0) (k : ℕ) :
    C n d (run n g d h β x0 v0 k).1 = (1 - β) ^ k * C n d x0 :=
-- END SPEC
  by
    induction k with
    | zero => simp [run]
    | succ k ih =>
      rw [run, (bstep_error n g d h β _ hn hh).1, ih]
      ring

/- SKELETON · run_error_tendsto
  1. Prove that the factor is smaller than 1 in absolute value, as a fact `hr`:     R12
  2. The powers of the factor tend to 0. Multiply that limit by the constant error at the start:
                                                                                    R13 → R14
  3. Clean up the limit value `0 * …` in the fact you now have:                     R15
       hp : Tendsto (fun x => (1 - β) ^ x * C n d x0) atTop (𝓝 0)
  4. Rewrite the goal with `run_error`. It sits under `fun k => …`:                 R16
-/
-- BEGIN SPEC
theorem run_error_tendsto (n g : V2) (d h β : ℝ) (x0 v0 : V2) (hn : ‖n‖ = 1) (hh : h ≠ 0)
    (hβ0 : 0 < β) (hβ2 : β < 2) :
    Tendsto (fun k => C n d (run n g d h β x0 v0 k).1) atTop (𝓝 0) :=
-- END SPEC
  by
    have hr : |1 - β| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hp := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).mul_const (C n d x0)
    rw [zero_mul] at hp
    -- WHY: `rw` cannot rewrite under `fun k => …`; `simp only` can.
    simp only [run_error n g d h β x0 v0 hn hh]
    exact hp

/- SKELETON · run_error_beta_one
  1. Rewrite with `run_error` at `β = 1`, then compute the factor:                  `rw`, `sub_self`
       ⊢ 0 ^ k * C n d x0 = 0
  2. A power of 0 is 0 only for a nonzero exponent; here `hk` is needed:            R17
-/
-- BEGIN SPEC
theorem run_error_beta_one (n g : V2) (d h : ℝ) (x0 v0 : V2) (hn : ‖n‖ = 1) (hh : h ≠ 0) (k : ℕ)
    (hk : 1 ≤ k) :
    C n d (run n g d h 1 x0 v0 k).1 = 0 :=
-- END SPEC
  by
    -- WHY: `0 ^ 0 = 1`, so the error at `k = 0` stays; `omega` gets `k ≠ 0` from `hk`.
    rw [run_error n g d h 1 x0 v0 hn hh, sub_self, zero_pow (by omega), zero_mul]

/- SKELETON · run_error_beta_zero
  1. Rewrite with `run_error` at `β = 0`:                                           `rw`
       ⊢ (1 - 0) ^ k * C n d x0 = C n d x0
  2. Compute the factor:                                                            `simp`
-/
-- BEGIN SPEC
theorem run_error_beta_zero (n g : V2) (d h : ℝ) (x0 v0 : V2) (hn : ‖n‖ = 1) (hh : h ≠ 0) (k : ℕ) :
    C n d (run n g d h 0 x0 v0 k).1 = C n d x0 :=
-- END SPEC
  by
    rw [run_error n g d h 0 x0 v0 hn hh]
    simp

end M403

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The inner product with `n` turns every vector equation into an equation of numbers. In one step, the
    correction cancels the whole normal velocity, whatever `g` is, and puts `-(β / h) * C` in its place. Every later
    theorem uses only the factor `1 - β`, never `bstep` itself.
H2. One step: prove the velocity half first (R1–R5). For the position half use `new position = old position +
    h • new velocity` (R6) and keep `bstep` folded, so that the velocity half can be rewritten into it.
    Runs: induction (R9), with `bstep_error` for the state `run … k`. The other three theorems start from
    `run_error`. For the limit, `|1 - β| < 1` splits into two linear inequalities (R12).
H3. Position half: `have hx : (bstep n g d h β s).1 = s.1 + h • (bstep n g d h β s).2 := rfl`, then
    `rw [hx, C, inner_add_right, inner_smul_right, hv, C]; field_simp; ring`.
    Step case: `rw [run, (bstep_error n g d h β _ hn hh).1, ih]; ring`.
    Limit: `have hp := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).mul_const (C n d x0)`, and
    `simp only [run_error n g d h β x0 v0 hn hh]` for the goal.
    `β = 1`: `rw [run_error n g d h 1 x0 v0 hn hh, sub_self, zero_pow (by omega), zero_mul]`.
-/
