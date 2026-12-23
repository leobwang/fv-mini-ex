/- M406 | Fix your timestep: the accumulator loop is frame-rate independent | 15-20 min | game loop, fixed timestep, well-founded recursion, strong induction, generalizing, Nat.div, Nat.mod, Function.iterate, mathlib [R61]
GOAL
  A game draws frames at an uneven rate, but its physics step `f` always advances the state by the same time `h`,
  counted in whole clock ticks. The loop keeps an accumulator `acc`: the ticks that have passed but are not yet
  simulated. A frame that took `dt` ticks adds `dt` to `acc`; then, while `h ≤ acc`, it subtracts `h` and runs `f`
  once (`drain` counts these steps). `runFrames` does this for a list `dts` of frame times. `f^[n] s` is `f` applied
  `n` times to `s`. Prove, for `0 < h`: `drain` runs `acc / h` steps and leaves `acc % h`; a whole run from
  accumulator 0 is `f` applied `dts.sum / h` times, with `dts.sum % h` ticks left over; two runs with the same
  total time end in the same state with the same leftover.
BANNED: try?

GUIDE
  Entries R1–R18: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M406

-- BEGIN SPEC
/-- The inner loop `while h ≤ acc { acc -= h; steps += 1 }`. Returns `(steps, what is left of acc)`.
The test `0 < h` only makes the recursion terminate for every `h`. -/
def drain (h acc : ℕ) : ℕ × ℕ :=
  if 0 < h ∧ h ≤ acc then
    let r := drain h (acc - h)
    (r.1 + 1, r.2)
  else (0, acc)
termination_by acc
decreasing_by omega

/-- One frame that took `dt` ticks, on a pair `(physics state, accumulator)`. -/
def frame {S : Type} (h : ℕ) (f : S → S) (st : S × ℕ) (dt : ℕ) : S × ℕ :=
  let r := drain h (st.2 + dt)
  (f^[r.1] st.1, r.2)

/-- The pair `(physics state, accumulator)` after one frame for each element of `dts`, in order. -/
def runFrames {S : Type} (h : ℕ) (f : S → S) (st : S × ℕ) (dts : List ℕ) : S × ℕ :=
  dts.foldl (frame h f) st
-- END SPEC

/- SKELETON · drain_eq_div_mod
  1. The loop goes from `acc` to `acc - h`, not to `acc - 1`, so assume the
     claim for every smaller accumulator:                                   R1
       ih : ∀ m < acc, drain h m = (m / h, m % h)
  2. Unfold the loop once:                                                  R2
  3. Split on the loop test:                                                R3
  4. The loop runs. Use `ih` for the rest of the loop:                      R4
       ⊢ (have r := ((acc - h) / h, (acc - h) % h);
           (r.1 + 1, r.2)) =
           (acc / h, acc % h)
     Then take one `h` out of `acc / h` and of `acc % h`:                   R5, R6
  5. The loop stops:                                                        R4 (`omega`), R7
       ⊢ (0, acc) = (acc / h, acc % h)
-/
-- BEGIN SPEC
theorem drain_eq_div_mod (h : ℕ) (hh : 0 < h) (acc : ℕ) : drain h acc = (acc / h, acc % h) :=
-- END SPEC
  by
    induction acc using Nat.strong_induction_on with
    | _ acc ih =>
      rw [drain]
      split_ifs with hc
      · -- WHY: `omega` proves `acc - h < acc` because `hc` contains `0 < h` and `h ≤ acc`.
        rw [ih (acc - h) (by omega)]
        rw [Nat.div_eq_sub_div hh hc.2, Nat.mod_eq_sub_mod hc.2]
      · have hlt : acc < h := by omega
        rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

/-- A run from any leftover `acc < h`. The leftover counts as time that has already passed. -/
theorem runFrames_from {S : Type} (h : ℕ) (hh : 0 < h) (f : S → S) (dts : List ℕ) (s : S) (acc : ℕ)
    (hacc : acc < h) :
    runFrames h f (s, acc) dts = (f^[(acc + dts.sum) / h] s, (acc + dts.sum) % h) := by
  -- WHY: the first frame changes both `s` and `acc`, so `ih` must hold for all of them.
  induction dts generalizing s acc with
  | nil =>
    rw [runFrames, List.foldl_nil, List.sum_nil, Nat.add_zero]
    rw [Nat.div_eq_of_lt hacc, Nat.mod_eq_of_lt hacc]
    rfl
  | cons dt dts ih =>
    rw [runFrames, List.foldl_cons, ← runFrames]
    simp only [frame, drain_eq_div_mod h hh]
    rw [ih _ _ (Nat.mod_lt _ hh)]
    rw [← Function.iterate_add_apply]
    have key : acc + (dt + dts.sum) = (acc + dt) % h + dts.sum + h * ((acc + dt) / h) := by
      have := Nat.mod_add_div (acc + dt) h
      omega
    rw [List.sum_cons, key, Nat.add_mul_div_left _ _ hh, Nat.add_mul_mod_self_left]

/- SKELETON · runFrames_eq
  1. Induction on `dts` gets stuck here: the statement starts at accumulator 0,
     but after the first frame the accumulator is usually not 0. So first state
     and prove your own lemma ABOVE this theorem, about a run from any `(s, acc)`.
     Two values it must give, for h = 16 and acc = 7:
       no frames: (s, 7)          one frame of 10 ticks: (f s, 1)
     It is false for some `acc`; find the hypothesis on `acc` that it needs.
  2. Prove the lemma by induction on `dts`, for all `s` and `acc` at once:   R8
  3. No frames. Unfold the run, remove the 0, then simplify `/` and `%`:    R9, R12, R17, R7, R11 (`rfl`)
  4. A frame `dt`, then the frames `dts`. Take out the first frame:         R9
       ⊢ runFrames h f (frame h f (s, acc) dt) dts = …
     Replace that frame by its result, with your first theorem:             R10
       ⊢ runFrames h f (f^[(acc + dt) / h] s, (acc + dt) % h) dts = …
     Use `ih`. Its hypothesis on the accumulator needs:                     R16
     Merge the two iterates of `f` into one:                                R11
  5. Only `/` and `%` are left. Both sides are about the same total time.
     Write that total as `_ + h * _` so that the multiple of `h` can be
     taken out, and prove your equation:                                    R12, R13 → R14, then R15
  6. The theorem is your lemma at accumulator 0:                            R17
-/
-- BEGIN SPEC
theorem runFrames_eq {S : Type} (h : ℕ) (hh : 0 < h) (f : S → S) (s0 : S) (dts : List ℕ) :
    runFrames h f (s0, 0) dts = (f^[dts.sum / h] s0, dts.sum % h) :=
-- END SPEC
  by
    rw [runFrames_from h hh f dts s0 0 hh, Nat.zero_add]

/- SKELETON · frame_rate_independent
  1. Rewrite each of the two runs with `runFrames_eq`:                      R18
       ⊢ (f^[dts.sum / h] s0, dts.sum % h) = (f^[dts'.sum / h] s0, dts'.sum % h)
  2. The two sums are equal:                                                `rw [hsum]`
-/
-- BEGIN SPEC
theorem frame_rate_independent {S : Type} (h : ℕ) (hh : 0 < h) (f : S → S) (s0 : S)
    (dts dts' : List ℕ) (hsum : dts.sum = dts'.sum) :
    runFrames h f (s0, 0) dts = runFrames h f (s0, 0) dts' :=
-- END SPEC
  by
    rw [runFrames_eq h hh, runFrames_eq h hh, hsum]

end M406

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `drain` is division by repeated subtraction, so its proof follows its recursion. For the run, ask what is
    true after some frames, when the accumulator holds a leftover: that leftover also counts as elapsed time.
H2. First theorem: R1, R2, R3, then R4–R6 in one case and R7 in the other. Second theorem: your lemma says that
    a run from `(s, acc)` with `acc < h` is `f` applied `(acc + dts.sum) / h` times, with `(acc + dts.sum) % h`
    left over. Prove it by R8. With no frames the total is `acc + 0`: R17 must come before R7. Third theorem: R18
    twice, then `hsum`.
H3. The lemma: `(hacc : acc < h) : runFrames h f (s, acc) dts = (f^[(acc + dts.sum) / h] s, (acc + dts.sum) % h)`,
    by `induction dts generalizing s acc with`. In the `nil` case: `rw [runFrames, List.foldl_nil, List.sum_nil,
    Nat.add_zero]`, then R7 and `rfl`. In the `cons` case: `rw [runFrames, List.foldl_cons, ← runFrames]`,
    `simp only [frame, drain_eq_div_mod h hh]`, `rw [ih _ _ (Nat.mod_lt _ hh), ← Function.iterate_add_apply]`.
    The total: `acc + (dt + dts.sum) = (acc + dt) % h + dts.sum + h * ((acc + dt) / h)`, from
    `Nat.mod_add_div (acc + dt) h` and `omega`; then R15.
-/
