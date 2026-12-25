/- M305 | Proportional control leaves an offset; integral action removes it | 15-20 min | Tendsto, induction, field_simp, tendsto_nhds_unique, continuity, Prod, control, mathlib
GOAL
  Each step moves a position `x` by a command `u` plus a constant push `w`; `r` is the target, `Kp` and `Ki` are gains.
  P control, `u = Kp * (r - x)` with `0 < Kp < 2`: prove that `x` converges to `r + w / Kp`, so not to `r` if `w ≠ 0`.
  PI control, `u = Kp * (r - x) + z`, `z` sums `Ki * (r - x)`, `Ki ≠ 0`: prove that if `(x, z)` converges, it is to `(r, -w)`.
  That PI control converges is not claimed; for some gains it does not.

GUIDE
  Entries R1–R21: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Filter Topology

namespace M305

-- BEGIN SPEC
/-- the position after `k` steps of P control, started at `x0` -/
def pState (Kp r w x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | k + 1 => pState Kp r w x0 k + Kp * (r - pState Kp r w x0 k) + w

/-- one step of PI control on the pair `s = (position, integrator)` -/
def piStep (Kp Ki r w : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  (s.1 + (Kp * (r - s.1) + s.2) + w, s.2 + Ki * (r - s.1))

/-- the pair after `k` steps of PI control, started at `s0` -/
def piState (Kp Ki r w : ℝ) (s0 : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => s0
  | k + 1 => piStep Kp Ki r w (piState Kp Ki r w s0 k)
-- END SPEC

/- SKELETON · p_settles_at_offset
  Write `q` for the limit `r + w / Kp`. One step multiplies the distance to `q` by a fixed factor `c`.
  Find `c` on paper: put `x = q + d` into one step and read off the new distance.
  1. hclosed : ∀ k, pState Kp r w x0 k = q + c ^ k * (x0 - q)
     (write `q` and `c` out in full; W1 does this for another recursion)
       induction on `k`:                                                    R1
       in both cases unfold one step:                                       R2
       case `k + 1`: replace the old position, then clear `/ Kp`:           rw [ih], R3
       finish both cases:                                                   R4
  2. hpow : Tendsto (fun k : ℕ => c ^ k) atTop (𝓝 0)                       R5 → R6 → R7
  3. Replace `pState Kp r w x0` in the goal by the formula:                 R8
  4. Build the limit of the formula from `hpow`, one operation at a time:   R9 → R10
     and simplify the value it converges to:                                R11
-/
-- BEGIN SPEC
theorem p_settles_at_offset (Kp r w x0 : ℝ) (h0 : 0 < Kp) (h2 : Kp < 2) :
    Tendsto (pState Kp r w x0) atTop (𝓝 (r + w / Kp)) :=
-- END SPEC
  by
    -- WHY: the exact formula first; the recursion alone does not show where the run goes
    have hclosed : ∀ k, pState Kp r w x0 k = r + w / Kp + (1 - Kp) ^ k * (x0 - (r + w / Kp)) := by
      intro k
      induction k with
      | zero => rw [pState]; ring
      | succ k ih => rw [pState, ih]; field_simp; ring
    have hpow : Tendsto (fun k : ℕ => (1 - Kp) ^ k) atTop (𝓝 0) := by
      rw [tendsto_pow_atTop_nhds_zero_iff, abs_lt]
      constructor <;> linarith
    rw [funext hclosed]
    have h := (hpow.mul_const (x0 - (r + w / Kp))).const_add (r + w / Kp)
    rw [zero_mul, add_zero] at h
    exact h

/- SKELETON · p_misses_setpoint
  1. Assume the run converges to `r`:                                       R12
  2. It also converges to the value in `p_settles_at_offset`, and a
     sequence has one limit only:                                           R13
     Checkpoint:   heq : r = r + w / Kp ⊢ False
  3. hoff : w / Kp ≠ 0                                                      R14
  4. Contradict `hoff`:                                                     R15 → R7
-/
-- BEGIN SPEC
theorem p_misses_setpoint (Kp r w x0 : ℝ) (h0 : 0 < Kp) (h2 : Kp < 2) (hw : w ≠ 0) :
    ¬ Tendsto (pState Kp r w x0) atTop (𝓝 r) :=
-- END SPEC
  by
    intro hr
    have heq := tendsto_nhds_unique hr (p_settles_at_offset Kp r w x0 h0 h2)
    have hoff : w / Kp ≠ 0 := div_ne_zero hw h0.ne'
    apply hoff
    linarith

/- SKELETON · pi_settles_only_at_setpoint
  1. A limit of a run is a state that one step leaves alone (W4):
       hstep  : Tendsto (fun k => piStep Kp Ki r w (piState Kp Ki r w s0 k)) atTop (𝓝 (piStep Kp Ki r w s))
                from the continuity of one step:                            R16 → R17
       hshift : Tendsto (fun k => piState Kp Ki r w s0 (k + 1)) atTop (𝓝 s)
                                                                            R18
       hfix   : piStep Kp Ki r w s = s
                both are limits of the same sequence:                       R13
  2. Split `hfix` into its two coordinates:                                 R19 → R20
     Checkpoint:   h1 : s.1 + (Kp * (r - s.1) + s.2) + w = s.1
                   h2 : s.2 + Ki * (r - s.1) = s.2
                   ⊢ s.1 = r ∧ s.2 = -w
  3. he : r - s.1 = 0          from `h2` and `hKi`:                         R7 → R21
  4. Use `he` in `h1`, then prove the two equations:                        rw [he] at h1, constructor, R7
-/
-- BEGIN SPEC
theorem pi_settles_only_at_setpoint (Kp Ki r w : ℝ) (hKi : Ki ≠ 0) (s0 s : ℝ × ℝ)
    (h : Tendsto (piState Kp Ki r w s0) atTop (𝓝 s)) : s.1 = r ∧ s.2 = -w :=
-- END SPEC
  by
    have hstep : Tendsto (fun k => piStep Kp Ki r w (piState Kp Ki r w s0 k)) atTop
        (𝓝 (piStep Kp Ki r w s)) := by
      have hc : Continuous (piStep Kp Ki r w) := by unfold piStep; fun_prop
      exact (hc.tendsto s).comp h
    have hshift : Tendsto (fun k => piState Kp Ki r w s0 (k + 1)) atTop (𝓝 s) :=
      h.comp (tendsto_add_atTop_nat 1)
    -- WHY: `piState … (k + 1)` unfolds to `piStep … (piState … k)`, so Lean accepts the two as one sequence
    have hfix : piStep Kp Ki r w s = s := tendsto_nhds_unique hstep hshift
    simp only [piStep, Prod.ext_iff] at hfix
    obtain ⟨h1, h2⟩ := hfix
    have he : r - s.1 = 0 := by
      have h3 : Ki * (r - s.1) = 0 := by linarith
      exact (mul_eq_zero.mp h3).resolve_left hKi
    -- WHY: `linarith` does not multiply `he` by `Kp`, so substitute it first
    rw [he] at h1
    constructor <;> linarith

end M305

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. P control: do not look at the position but at its distance to the limit; that is a geometric sequence
    (R1–R4), and its powers tend to 0 (R5). PI control: a limit of a run must be an equilibrium, a state that
    does not move. The integrator stands still only when the error `r - x` is 0.
H2. The factor of the distance is `1 - Kp`, and `0 < Kp < 2` says exactly that `|1 - Kp| < 1` (R5–R7).
    Offset: two limits of one sequence are equal (R13), so `w / Kp` would be 0. For PI, compare the limits of
    `piStep (state k)` (R16, R17) and of `state (k + 1)` (R18): these are the same sequence, so R13 applies.
H3. `hclosed : ∀ k, pState Kp r w x0 k = r + w / Kp + (1 - Kp) ^ k * (x0 - (r + w / Kp))`; its successor case is
    `rw [pState, ih]; field_simp; ring`. Then `rw [funext hclosed]` and
    `have h := (hpow.mul_const (x0 - (r + w / Kp))).const_add (r + w / Kp)`.
    PI: `have hc : Continuous (piStep Kp Ki r w) := by unfold piStep; fun_prop`, then
    `tendsto_nhds_unique ((hc.tendsto s).comp h) (h.comp (tendsto_add_atTop_nat 1))` proves `hfix`.
    For `he`: `(mul_eq_zero.mp h3).resolve_left hKi`, where `h3 : Ki * (r - s.1) = 0 := by linarith`.
-/
