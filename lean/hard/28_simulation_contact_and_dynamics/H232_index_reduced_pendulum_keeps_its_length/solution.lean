/- H232 | An index-reduced pendulum keeps its length, and the rod does no work | 40-60 min | HasDerivAt, product rule, HasDerivAt.congr_deriv, is_const_of_deriv_eq_zero, structure, field_simp, mathlib
GOAL
  A bob of mass 1 hangs from a pivot at the origin on a rigid rod of length `L`. At time `t` it is at
  `(x t, y t)` (`y` points up) with velocity `(vx t, vy t)`. Gravity gives it the acceleration `(0, -g)`. The rod
  gives it an acceleration along the rod, `lam t` times `(x t, y t)`; the factor `lam t` is called the multiplier.
  A simulator does not solve `x² + y² = L²` together with the motion. It differentiates that equation twice, solves
  the result for the multiplier (this is `lam`; the method is called index reduction), and then only integrates
  `Motion`. The length is no longer mentioned there, so it has to be proved. Let the start be consistent: the bob is
  at distance `L`, and its velocity is perpendicular to the rod. For a motion that never passes through the pivot
  (where `lam` would divide by 0), prove for every time `t`:
  (a) the squared length `x² + y²` is still `L²`;
  (b) the velocity is still perpendicular to the rod: `x * vx + y * vy = 0`;
  (c) kinetic plus gravitational energy, `(vx² + vy²) / 2 + g * y`, equals its value at time 0. The sum has no
      term for work done by the rod, so (c) says that this work is 0.
  The motion is given; that one exists is not claimed. Time is continuous: integrator and rounding errors are not
  modeled.

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H232

-- BEGIN SPEC
/-- The multiplier at time `t`: the rod accelerates the bob by `lam g x y vx vy t` times `(x t, y t)`. -/
noncomputable def lam (g : ℝ) (x y vx vy : ℝ → ℝ) (t : ℝ) : ℝ :=
  (g * y t - (vx t ^ 2 + vy t ^ 2)) / (x t ^ 2 + y t ^ 2)

/-- The index-reduced equations of motion. `HasDerivAt f a t` says that `f` has derivative `a` at `t`. -/
structure Motion (g : ℝ) (x y vx vy : ℝ → ℝ) : Prop where
  dx : ∀ t, HasDerivAt x (vx t) t
  dy : ∀ t, HasDerivAt y (vy t) t
  dvx : ∀ t, HasDerivAt vx (lam g x y vx vy t * x t) t
  dvy : ∀ t, HasDerivAt vy (-g + lam g x y vx vy t * y t) t
-- END SPEC

/- SKELETON · const_of_deriv_zero   (milestone 1; a general fact, nothing about the pendulum)
  1. Reduce to two facts about every point:                                R1
       ⊢ Differentiable ℝ f
       ⊢ ∀ (x : ℝ), deriv f x = 0
  2. After `intro s`, each one is read off from `hf s`:                    R2 and R3
-/
-- MILESTONE (optional: change or delete)
-- a function whose derivative is 0 at every time keeps its value at time 0
theorem const_of_deriv_zero {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 := by
  apply is_const_of_deriv_eq_zero
  · intro s
    exact (hf s).differentiableAt
  · intro s
    exact (hf s).deriv

/- SKELETON · rate_deriv   (milestone 2; the only place that opens `lam`)
  1. Build the derivative of the left side from the fields of `hm`:        R4, then R5 twice and R6
       h : HasDerivAt (x * vx + y * vy)
             (vx t * vx t + x t * (lam g x y vx vy t * x t) +
               (vy t * vy t + y t * (-g + lam g x y vx vy t * y t))) t
  2. Use `h` for the goal. Only an equation between the derivatives is left:   R7
       ⊢ vx t * vx t + x t * (lam g x y vx vy t * x t) +
             (vy t * vy t + y t * (-g + lam g x y vx vy t * y t)) = 0
  3. Open `lam`, cancel its denominator (put `hp t` in the context first), and close:
                                                                           R8 → R9 → R10 (W2)
-/
-- MILESTONE (optional: change or delete)
theorem rate_deriv {g : ℝ} {x y vx vy : ℝ → ℝ} (hm : Motion g x y vx vy)
    (hp : ∀ t, x t ^ 2 + y t ^ 2 ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => x s * vx s + y s * vy s) 0 t := by
  have h := ((hm.dx t).mul (hm.dvx t)).add ((hm.dy t).mul (hm.dvy t))
  refine h.congr_deriv ?_
  have hpt := hp t  -- WHY: `field_simp` finds `≠ 0` facts only in the context, and not under a `∀`
  simp only [lam]
  field_simp
  ring

/- SKELETON · length_deriv   (milestone 3; independent of 1 and 2)
  1. Build the derivative of the left side:                                R4, then R11 twice and R6
       h : HasDerivAt (x ^ 2 + y ^ 2) (↑2 * x t ^ (2 - 1) * vx t + ↑2 * y t ^ (2 - 1) * vy t) t
  2. Compare the derivatives:                                              R7 → R10 (W1)
-/
-- MILESTONE (optional: change or delete)
theorem length_deriv {g : ℝ} {x y vx vy : ℝ → ℝ} (hm : Motion g x y vx vy) (t : ℝ) :
    HasDerivAt (fun s => x s ^ 2 + y s ^ 2) (2 * (x t * vx t + y t * vy t)) t := by
  have h := ((hm.dx t).pow 2).add ((hm.dy t).pow 2)
  refine h.congr_deriv ?_
  ring

/- SKELETON · energy_deriv   (milestone 4; independent of 1, 2 and 3)
  1. Build the derivative of the left side, from the inside out:           R4, R11 twice, R6, R12, R13, R6
       h : HasDerivAt ((fun x => (vx ^ 2 + vy ^ 2) x / 2) + fun y_1 => g * y y_1)
             ((↑2 * vx t ^ (2 - 1) * (lam g x y vx vy t * x t) +
                   ↑2 * vy t ^ (2 - 1) * (-g + lam g x y vx vy t * y t)) / 2 + g * vy t) t
     Lean chose the names after `fun`: this `x` and `y_1` are times, not the coordinates. `y` is still the height.
  2. Compare the derivatives. Leave `lam` closed:                          R7 → R10 (W1)
       ⊢ (↑2 * vx t ^ (2 - 1) * (lam g x y vx vy t * x t) +
               ↑2 * vy t ^ (2 - 1) * (-g + lam g x y vx vy t * y t)) / 2 + g * vy t =
           lam g x y vx vy t * (x t * vx t + y t * vy t)
-/
-- MILESTONE (optional: change or delete)
-- the rate of change of the energy is the rod's force times the velocity (the power of the rod)
theorem energy_deriv {g : ℝ} {x y vx vy : ℝ → ℝ} (hm : Motion g x y vx vy) (t : ℝ) :
    HasDerivAt (fun s => (vx s ^ 2 + vy s ^ 2) / 2 + g * y s)
      (lam g x y vx vy t * (x t * vx t + y t * vy t)) t := by
  have h := ((((hm.dvx t).pow 2).add ((hm.dvy t).pow 2)).div_const 2).add ((hm.dy t).const_mul g)
  refine h.congr_deriv ?_
  ring

/- SKELETON · pendulum_invariants
  Prove the milestones first. 1 is used for every claim, 2–4 once each.
  1. The claims cannot be proved in the order (a), (b), (c). Compare the derivatives in milestones 2, 3 and 4:
     which one is 0 as it stands? Prove the claim that belongs to it first, as a fact for all times:
                                                                           `have … : ∀ s, …`
       milestone 1 gives "value at `s` = value at 0"; the start gives the value at 0:   R14
  2. Split the goal and hand over the fact from step 1:                    R15
  3. For each of the other two claims:
       its derivative is 0 at every time, by the fact from step 1:         R7 → R16 (W3)
       milestone 1 again, and for (a) also the start value:                R14
-/
-- BEGIN SPEC
theorem pendulum_invariants {g L : ℝ} {x y vx vy : ℝ → ℝ} (hm : Motion g x y vx vy)
    (hp : ∀ t, x t ^ 2 + y t ^ 2 ≠ 0)
    (hlen : x 0 ^ 2 + y 0 ^ 2 = L ^ 2) (hvel : x 0 * vx 0 + y 0 * vy 0 = 0) :
    (∀ t, x t ^ 2 + y t ^ 2 = L ^ 2) ∧
      (∀ t, x t * vx t + y t * vy t = 0) ∧
      (∀ t, (vx t ^ 2 + vy t ^ 2) / 2 + g * y t = (vx 0 ^ 2 + vy 0 ^ 2) / 2 + g * y 0) :=
-- END SPEC
  by
    have hb : ∀ s, x s * vx s + y s * vy s = 0 := by
      intro s
      exact (const_of_deriv_zero (rate_deriv hm hp) s).trans hvel
    refine ⟨fun t => ?_, hb, fun t => ?_⟩
    · have hd : ∀ s, HasDerivAt (fun r => x r ^ 2 + y r ^ 2) 0 s := by
        intro s
        refine (length_deriv hm s).congr_deriv ?_
        rw [hb s, mul_zero]
      exact (const_of_deriv_zero hd t).trans hlen
    · have hd : ∀ s, HasDerivAt (fun r => (vx r ^ 2 + vy r ^ 2) / 2 + g * y r) 0 s := by
        intro s
        refine (energy_deriv hm s).congr_deriv ?_
        rw [hb s, mul_zero]
      exact const_of_deriv_zero hd t

end H232

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each claim says that a function of time is constant, and a function is constant when its derivative is 0
    everywhere. So compute three derivatives. One of them is 0 because `lam` was chosen to make it 0. The other two
    are multiples of the quantity you have then shown to be 0.
H2. The order is (b), then (a) and (c). `rate_deriv`: product rule (R5), sum (R6), `congr_deriv` (R7), then open
    `lam` and cancel (R8–R10). With milestone 1 (R1–R3) and `hvel` this gives (b) for all times. `length_deriv` and
    `energy_deriv` have the factor `x * vx + y * vy`, so (b) turns both derivatives into 0 (R7, R16).
H3. const_of_deriv_zero: `apply is_const_of_deriv_eq_zero`, then `(hf s).differentiableAt` and `(hf s).deriv`.
    rate_deriv: `have h := ((hm.dx t).mul (hm.dvx t)).add ((hm.dy t).mul (hm.dvy t))`, `refine h.congr_deriv ?_`,
      `have hpt := hp t`, `simp only [lam]`, `field_simp`, `ring`.
    energy_deriv: `(((hm.dvx t).pow 2).add ((hm.dvy t).pow 2)).div_const 2`, then `.add ((hm.dy t).const_mul g)`.
    pendulum_invariants: `hb : ∀ s, x s * vx s + y s * vy s = 0` is
      `(const_of_deriv_zero (rate_deriv hm hp) s).trans hvel` at each `s`. For (a), prove
      `hd : ∀ s, HasDerivAt (fun r => x r ^ 2 + y r ^ 2) 0 s` by `refine (length_deriv hm s).congr_deriv ?_` and
      `rw [hb s, mul_zero]`; then `(const_of_deriv_zero hd t).trans hlen`.
-/
