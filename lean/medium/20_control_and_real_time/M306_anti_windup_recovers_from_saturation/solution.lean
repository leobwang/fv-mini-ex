/- M306 | Anti-windup: clamped integrators recover, naive ones wind up | 15-20 min | control, saturation, anti-windup, max, min, recursion, induction, abs_le, max_lt, exists_nat_gt, push_cast, div_le_iff₀, mathlib
GOAL
  A controller reads an error `e k : ℝ` (target minus measurement) at each time step `k : ℕ`. Its integrator adds up `ki * e k`
  (gain `ki : ℝ`), starting at 0. The actuator delivers only values in a fixed range: `sat lo hi u` is the command `u` cut to
  `[lo, hi]`. The `naive` integrator adds without limit; the `clamped` one is itself cut to `[-M, M]` after every step (`M : ℝ`).
  The error trace `flipAt N` is `1` before step `N` and `-1` from step `N` on. Prove:
  (1) for every error trace, the clamped integrator stays in `[-M, M]` and the output `sat umin umax (kp * e k + integrator)`
      (gain `kp : ℝ`, limits `umin ≤ umax`) stays within its limits;
  with `kp = 0`, all limits ±1 and `ki > 0`:
  (2) the clamped loop is below the upper limit 1 one step after the error flips sign, whatever `N` is;
  (3) the naive loop winds up: for every delay `R` there is an `N` such that its output is still 1 at all steps `N, …, N + R`.
  (2) does not claim that the output was at 1 before the flip: for small `N` it may not have been. The contrast is in the
  quantifiers: one step is enough for every `N` in (2), while in (3) no fixed number of steps is enough for every `N`.
BANNED: grind, try?

GUIDE
  Entries R1–R21: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M306

-- BEGIN SPEC
/-- Saturation: the command `u` cut to the actuator limits `lo` (lowest) and `hi` (highest). -/
def sat (lo hi u : ℝ) : ℝ := max lo (min hi u)

/-- The integrator with anti-windup: its state is cut to `[-M, M]` after every step. -/
def clamped (M ki : ℝ) (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => sat (-M) M (clamped M ki e k + ki * e k)

/-- The integrator without anti-windup: it adds `ki * e k` in every step, without limit. -/
def naive (ki : ℝ) (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => naive ki e k + ki * e k

/-- The error at step `k`, for a trace that is `1` before step `N` and `-1` from step `N` on. -/
def flipAt (N k : ℕ) : ℝ := if k < N then 1 else -1
-- END SPEC

/- SKELETON · clamped_safe
  1. State the saturation fact once, for all limits; both halves use it:
       hs : ∀ lo hi v : ℝ, lo ≤ hi → sat lo hi v ∈ Set.Icc lo hi           proof: R1, R2 → R3 → R4
  2. Split the `∧`:                                                         constructor
  3. Integrator: turn `|…| ≤ M` into two inequalities, then ask
     how the state at `k` was produced:                                     R5 → R6
       start:       compute, split the `∧`, finish both from `hM`           R7, constructor, R8
       after a step: compute                                                R7
         ⊢ -M ≤ sat (-M) M (clamped M ki e k + ki * e k) ∧ sat (-M) M (clamped M ki e k + ki * e k) ≤ M
         this is `hs` at the limits `-M`, `M`                               R9, with R8 for `-M ≤ M`
  4. Output: `hs` at the limits `umin`, `umax`:                             R9
-/
-- BEGIN SPEC
theorem clamped_safe {M umin umax : ℝ} (hM : 0 ≤ M) (hu : umin ≤ umax) (kp ki : ℝ) (e : ℕ → ℝ) (k : ℕ) :
    |clamped M ki e k| ≤ M ∧ sat umin umax (kp * e k + clamped M ki e k) ∈ Set.Icc umin umax :=
-- END SPEC
  by
    have hs : ∀ lo hi v : ℝ, lo ≤ hi → sat lo hi v ∈ Set.Icc lo hi := by
      intro lo hi v h
      unfold sat
      rw [Set.mem_Icc]
      constructor
      · exact le_max_left lo (min hi v)
      · exact max_le h (min_le_left hi v)
    constructor
    · rw [abs_le]
      -- WHY: `cases`, not `induction`: a clamped step is in range whatever the state before it was.
      cases k with
      | zero =>
        rw [clamped]
        constructor <;> linarith
      | succ k =>
        rw [clamped]
        exact hs _ _ _ (by linarith)
    · exact hs _ _ _ hu

/- SKELETON · clamped_recovers
  1. hI : clamped 1 ki (flipAt N) N ≤ 1
       from `clamped_safe` with `M = 1`. Its `kp` and output limits do
       not matter here: take 0, and `zero_le_one` for both conditions:      R10 → R5 (at the hypothesis) → R10
  2. he : flipAt N N = -1                                                   R11
  3. Compute the step from `N` to `N + 1`, and use `he`:                    R7, rw [he]
       ⊢ sat (-1) 1 (sat (-1) 1 (clamped 1 ki (flipAt N) N + ki * -1)) < 1
  4. Two nested `sat`s. For each one: open it, then go through its `max`
     and its `min`:                                                         R1, R12, R13 (twice)
       ⊢ clamped 1 ki (flipAt N) N + ki * -1 < 1                            R8, from `hI` and `hki`
-/
-- BEGIN SPEC
theorem clamped_recovers {ki : ℝ} (hki : 0 < ki) (N : ℕ) :
    sat (-1) 1 (clamped 1 ki (flipAt N) (N + 1)) < 1 :=
-- END SPEC
  by
    obtain ⟨h, _⟩ := clamped_safe zero_le_one zero_le_one 0 ki (flipAt N) N
    rw [abs_le] at h
    obtain ⟨_, hI⟩ := h
    have he : flipAt N N = -1 := by
      rw [flipAt, if_neg (by omega)]
    rw [clamped, he]
    unfold sat
    apply max_lt
    · norm_num
    · apply min_lt_of_right_lt
      apply max_lt
      · norm_num
      · apply min_lt_of_right_lt
        linarith

/- GIVEN (proved for you, not part of the spec; use it in `naive_winds_up`).
Before the flip, and at the flip itself, the naive integrator has climbed by `ki` per step. -/
theorem naive_before_flip (ki : ℝ) (N k : ℕ) (h : k ≤ N) : naive ki (flipAt N) k = k * ki := by
  induction k with
  | zero =>
    rw [naive]
    push_cast
    ring
  | succ k ih =>
    have he : flipAt N k = 1 := by
      rw [flipAt, if_pos (by omega)]
    rw [naive, ih (by omega), he]
    push_cast
    ring

/- SKELETON · naive_winds_up
  1. From the flip on the integrator goes back down by `ki` per step.
       down : ∀ N r, naive ki (flipAt N) (N + r) = …
     Find the right side on paper: `N` steps up, then `r` steps down.
     Prove it by induction on `r`:                                          R14
       start: the given `naive_before_flip`, at step `N`                    R17, rw, R15 → R16
       step:  the error is -1 there; make the time end in `+ 1`,
              then compute                                                  R11, R17, R7, rw, R15 → R16
  2. On paper: how large must `N` be for `down` to give at least 1 for
     every `r ≤ R`? Take a natural number above that real number:           R18
  3. Fix `r`, cast `r ≤ R` to the reals, and prove that the integrator
     is still at least 1 at time `N + r`:                                   R19, R20, R8
  4. rw [down], open `sat`, and remove the `min`:                           R1, R21
       ⊢ max (-1) 1 = 1                                                     norm_num
-/
-- BEGIN SPEC
theorem naive_winds_up {ki : ℝ} (hki : 0 < ki) (R : ℕ) :
    ∃ N : ℕ, ∀ r ≤ R, sat (-1) 1 (naive ki (flipAt N) (N + r)) = 1 :=
-- END SPEC
  by
    have down : ∀ N r : ℕ, naive ki (flipAt N) (N + r) = (N - r) * ki := by
      intro N r
      induction r with
      | zero =>
        rw [Nat.add_zero, naive_before_flip ki N N le_rfl]
        push_cast
        ring
      | succ r ih =>
        have he : flipAt N (N + r) = -1 := by
          rw [flipAt, if_neg (by omega)]
        -- WHY: `naive` unfolds only at a time of the form `… + 1`.
        rw [← Nat.add_assoc, naive, ih, he]
        push_cast
        ring
    obtain ⟨N, hN⟩ := exists_nat_gt (R + 1 / ki)
    refine ⟨N, ?_⟩
    intro r hr
    have hr' : (r : ℝ) ≤ R := by exact_mod_cast hr
    have hbig : 1 ≤ ((N : ℝ) - r) * ki := by
      rw [← div_le_iff₀ hki]
      linarith
    rw [down]
    unfold sat
    rw [min_eq_left hbig]
    norm_num

end M306

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Clamping bounds what the integrator remembers, so one step in the other direction is enough to leave the limit. The
    naive integrator remembers all `N` steps, so it needs about as many steps to come back. For (3), find its exact value.
H2. Safety needs no induction: the state after a step is a `sat` whatever came before, so split on `k` (R6). Recovery: the
    bound at time `N` comes from `clamped_safe` (R10); then R12 and R13 for each `sat`. Wind-up: `down` by induction
    on `r` (R14), starting from the given lemma, then a large `N` from R18, and R20 to pass from `1 ≤ … * ki` to `1 / ki ≤ …`.
H3. `hI`: `obtain ⟨h, _⟩ := clamped_safe zero_le_one zero_le_one 0 ki (flipAt N) N`, then `rw [abs_le] at h`.
    `down`: the right side is `(N - r) * ki`, with `N` and `r` cast to `ℝ`; start the step with
    `rw [← Nat.add_assoc, naive, ih, he]`, where `he : flipAt N (N + r) = -1`.
    The horizon: `obtain ⟨N, hN⟩ := exists_nat_gt (R + 1 / ki)`; then `1 ≤ (N - r) * ki` by
    `rw [← div_le_iff₀ hki]; linarith`.
-/
