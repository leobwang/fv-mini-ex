/- M307 | A hysteresis thermostat: safety band and eventual entry | 15-20 min | state machine, induction, invariant, split_ifs, omega, Int.toNat, liveness, mathlib
GOAL
  A room has an integer temperature `T`, and its heater is on or off (`on : Bool`). In each time step the
  thermostat first sets the heater: a heater that is on stays on while `T < hi`, and one that is off turns on when
  `T ≤ lo`. Then the room warms by `h` (heater on) or cools by `c` (heater off). Using two thresholds is called
  hysteresis: the heater switches less often when `hi - lo` is large compared with `h` and `c`. (That is the reason
  for the design; you do not prove it here.) Assume `lo ≤ hi`, `0 < h`, `0 < c`. The *band* is the interval
  `[lo - c, hi + h]`: the thresholds, plus one step of overshoot on each side. Prove safety (a run that starts in
  the band stays in it) and liveness (a run from any state is in the band at some time `k`).

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M307

-- BEGIN SPEC
/-- the thermostat's decision in state `s = (on, T)`: is the heater on during the next step? -/
def heater (lo hi : ℤ) (s : Bool × ℤ) : Bool :=
  if s.1 then decide (s.2 < hi) else decide (s.2 ≤ lo)

/-- one time step: set the heater, then warm by `h` or cool by `c` -/
def step (lo hi h c : ℤ) (s : Bool × ℤ) : Bool × ℤ :=
  if heater lo hi s then (true, s.2 + h) else (false, s.2 - c)

/-- the state after `k` steps from `s0` -/
def run (lo hi h c : ℤ) (s0 : Bool × ℤ) : ℕ → Bool × ℤ
  | 0 => s0
  | k + 1 => step lo hi h c (run lo hi h c s0 k)
-- END SPEC

/- SKELETON · stays_in_band
  1. one_step : ∀ s : Bool × ℤ, s.2 ∈ Set.Icc (lo - c) (hi + h) →
         (step lo hi h c s).2 ∈ Set.Icc (lo - c) (hi + h)
       membership → two inequalities, in the hypothesis and the goal:       R3
       state → heater flag and temperature, then flag → on and off:         R4 → R5
       evaluate the step, split on what the thermostat decides, finish:     R6 → R7 → R8
       (R5 is optional: without it, R7 splits on the flag too)
     With R5, for a heater that was off, the state after R6 is
         ⊢ lo ≤ (if T ≤ lo then (true, T + h) else (false, T - c)).2 + c ∧
             (if T ≤ lo then (true, T + h) else (false, T - c)).2 ≤ hi + h
  2. Induction on the time `k`. Time 0 is `h0`:                             R1
  3. Time `k + 1`: show the last step, then use `one_step` with `ih`:       R2
       (R2 is optional here: `exact` sees through `run`)
-/
-- BEGIN SPEC
theorem stays_in_band (lo hi h c : ℤ) (hband : lo ≤ hi) (hh : 0 < h) (hc : 0 < c) (s0 : Bool × ℤ)
    (h0 : s0.2 ∈ Set.Icc (lo - c) (hi + h)) (k : ℕ) :
    (run lo hi h c s0 k).2 ∈ Set.Icc (lo - c) (hi + h) :=
-- END SPEC
  by
    -- WHY: the invariant is about any state, so prove one step for every `s`, not for `run … k`.
    have one_step : ∀ s : Bool × ℤ, s.2 ∈ Set.Icc (lo - c) (hi + h) →
        (step lo hi h c s).2 ∈ Set.Icc (lo - c) (hi + h) := by
      intro s hs
      rw [Set.mem_Icc] at hs ⊢
      obtain ⟨on, T⟩ := s
      cases on <;> simp [step, heater] <;> split_ifs <;> omega
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [run]
      exact one_step _ ih

/- SKELETON · enters_band
  1. shift : ∀ (s : Bool × ℤ) (k : ℕ),
         run lo hi h c (step lo hi h c s) k = run lo hi h c s (k + 1)
       (a run from the next state is the same run, one step ahead)          R1, R2
  2. On paper: find a natural number computed from `s0.2`, its distance to
     the band. It must go down in every step taken outside the band. Test it
     just below the band with a large `h`, and just above with a large `c`:  R9
  3. Strong induction on that number, for all `s0` at once:                 R10
  4. Is `s0` already in the band? If yes, time 0 works:                     R11, R12
  5. If no, use the induction hypothesis on the state after one step:       R13
       first goal: take out the time `k` that works for that state, with    R12
         hk : (run lo hi h c (step lo hi h c s0) k).2 ∈ Set.Icc (lo - c) (hi + h)
       turn `hk` into a fact about `s0`, then name the time:                rw [shift] at hk, R12
       second goal, the number went down:                                   R3 → R4 → R5 → R6 → R7 → R8
-/
-- BEGIN SPEC
theorem enters_band (lo hi h c : ℤ) (hband : lo ≤ hi) (hh : 0 < h) (hc : 0 < c) (s0 : Bool × ℤ) :
    ∃ k, (run lo hi h c s0 k).2 ∈ Set.Icc (lo - c) (hi + h) :=
-- END SPEC
  by
    have shift : ∀ (s : Bool × ℤ) (k : ℕ),
        run lo hi h c (step lo hi h c s) k = run lo hi h c s (k + 1) := by
      intro s k
      induction k with
      | zero => rfl
      | succ k ih => rw [run, ih, ← run]
    -- WHY: `|T - lo|` is not a measure: from just below the band a large `h` can end farther from `lo`.
    induction hn : (lo - c - s0.2).toNat + (s0.2 - (hi + h)).toNat
      using Nat.strong_induction_on generalizing s0 with
    | _ n ih =>
      by_cases hb : s0.2 ∈ Set.Icc (lo - c) (hi + h)
      · exact ⟨0, hb⟩
      · have hnext := ih _ ?_ (step lo hi h c s0) rfl
        · obtain ⟨k, hk⟩ := hnext
          rw [shift] at hk
          exact ⟨k + 1, hk⟩
        · rw [Set.mem_Icc] at hb
          obtain ⟨on, T⟩ := s0
          cases on <;> simp [step, heater] <;> split_ifs <;> omega

end M307

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Safety: one step from any state in the band ends in the band; induction on `k` repeats it (R1).
    Liveness: below the band the heater is on after the decision, above it is off. So the temperature moves toward
    the band, and it cannot jump over it.
H2. `one_step`: R3, then R4–R8 in one line joined with `<;>` (W1). Liveness has the shape of W3: `shift`, then
    strong induction on a distance (R10). The band has two ends, so add up two `Int.toNat` terms (R9): how far `T`
    is below the lower end, and how far it is above the upper end.
H3. `cases on <;> simp [step, heater] <;> split_ifs <;> omega`. The induction:
    `induction hn : (lo - c - s0.2).toNat + (s0.2 - (hi + h)).toNat using Nat.strong_induction_on generalizing s0 with`
    and, outside the band, `have hnext := ih _ ?_ (step lo hi h c s0) rfl`.
-/
