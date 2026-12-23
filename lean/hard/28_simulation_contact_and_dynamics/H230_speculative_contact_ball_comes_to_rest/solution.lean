/- H230 | A speculative-contact ball never penetrates, never gains energy, and comes to rest | 1-1.5 h | max, case split, nlinarith, generalize, by_contra!, Nat.ceil, Nat.le_induction, contact, energy, mathlib
GOAL
  A ball with height `y` and velocity `v` (up is positive, the ground is `y = 0`) falls under gravity `g > 0`. The
  state is the pair `(y, v)`, and one `step` lasts the time `h > 0`: gravity first makes the velocity `v - g * h`;
  then, if the ball would end below the ground, the velocity is raised to `-(y / h)`, which makes it land exactly on
  the ground; then the ball moves with the new velocity. This is called speculative contact: the ground acts before
  the ball touches it. There is no bounce. `E g (y, v) = v ^ 2 / 2 + g * y` is the energy (per unit of mass), and
  `run g h s0 k` is the state after `k` steps from `s0`. For a start with height `≥ 0`, prove:
  the height is never negative; no step raises the energy; and after some step `K`, with
  `K ≤ ⌈2 * E g s0 / (g * h) ^ 2⌉₊ + 2`, the ball is at rest forever (`⌈x⌉₊` is `x` rounded up to a natural number).
  The first two claims hold for every real `g`, so only the third one assumes `g > 0`.

GUIDE
  Entries R1–R26: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
  Five milestones (helper theorems) come before the three main theorems.
-/
import Mathlib

namespace H230

-- BEGIN SPEC
/-- One time step on a state `(height, velocity)`: gravity, then the smallest velocity change that keeps the
height `≥ 0`, then a straight move with the new velocity. -/
noncomputable def step (g h : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  let v1 := s.2 - g * h
  let v2 := max v1 (-(s.1 / h))
  (s.1 + h * v2, v2)

/-- The energy per unit of mass of a state `(height, velocity)`: kinetic plus potential. -/
noncomputable def E (g : ℝ) (s : ℝ × ℝ) : ℝ := s.2 ^ 2 / 2 + g * s.1

/-- The state `(height, velocity)` after `k` steps from `s0`. -/
noncomputable def run (g h : ℝ) (s0 : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => s0
  | k + 1 => step g h (run g h s0 k)
-- END SPEC

/- In every step one of two things happens. Milestones 2 and 3 treat them separately:
     flight    -(s.1 / h) ≤ s.2 - g * h    the ground does nothing, the new velocity is `s.2 - g * h`
     contact   s.2 - g * h ≤ -(s.1 / h)    the ground acts, the new velocity is `-(s.1 / h)`          -/

/- SKELETON · step_nonneg   (milestone 1: used by never_penetrates)
  No case split is needed: the new velocity is a `max`, so it is at least its second argument.
  1. Open the step:                                                                    R1
       ⊢ 0 ≤ s.1 + h * max (s.2 - g * h) (-(s.1 / h))
  2. Add three facts:
       hmax    : -(s.1 / h) ≤ the `max`                                                R2
       hmul    : hmax multiplied by `h`                                                R3
       hcancel : h * -(s.1 / h) = -s.1                                                 R4
  3. The goal is linear in `s.1` and `h * max …`:                                      R5
-/
-- MILESTONE (optional: change or delete)
theorem step_nonneg (g : ℝ) {h : ℝ} (hh : 0 < h) (s : ℝ × ℝ) : 0 ≤ (step g h s).1 := by
  simp only [step]
  have hmax : -(s.1 / h) ≤ max (s.2 - g * h) (-(s.1 / h)) := le_max_right _ _
  have hmul := mul_le_mul_of_nonneg_left hmax hh.le
  have hcancel : h * -(s.1 / h) = -s.1 := by field_simp
  linarith

/- SKELETON · flight_energy   (milestone 2: used by milestone 5 and by energy_le)
  1. Open the step and the energy:                                                     R1
  2. `hf` says which argument the `max` is:                                            R6
       ⊢ (s.2 - g * h) ^ 2 / 2 + g * (s.1 + h * (s.2 - g * h)) =
           s.2 ^ 2 / 2 + g * s.1 - (g * h) ^ 2 / 2
  3. Finish the algebra:                                                               R7
-/
-- MILESTONE (optional: change or delete)
theorem flight_energy (g h : ℝ) (s : ℝ × ℝ) (hf : -(s.1 / h) ≤ s.2 - g * h) :
    E g (step g h s) = E g s - (g * h) ^ 2 / 2 := by
  simp only [step, E]
  rw [max_eq_left hf]
  ring

/- SKELETON · contact_step   (milestone 3: used by energy_le and comes_to_rest)
  1. Prove the first half as a fact `hland`; the second half needs it:                 `have`
       open the step, then `hc` says which argument the `max` is                       R1, R6
         ⊢ (s.1 + h * -(s.1 / h), -(s.1 / h)) = (0, -(s.1 / h))
       the first component is 0: prove it as a fact, then rewrite with it              R4 → R7, `rw`
  2. `hland` is the first half. In the second half, replace the step and open `E`:     `refine`, `rw`, R1
       ⊢ (-(s.1 / h)) ^ 2 / 2 + g * 0 ≤ s.2 ^ 2 / 2 + g * s.1
  3. Everything depends on the speed `s.1 / h`. Add two facts about it:
       hw0 : 0 ≤ s.1 / h                                                               R8
       hw  : g * s.1 = g * h * (s.1 / h)                                               R4
     Rewrite with hw, then give `s.1 / h` the name `w`, to have only products left:    `rw`, R9
       hc : s.2 - g * h ≤ -w,  hw0 : 0 ≤ w ⊢ (-w) ^ 2 / 2 + g * 0 ≤ s.2 ^ 2 / 2 + g * h * w
  4. On paper: multiply `hc` by `w ≥ 0`. That bounds `g * h * w` from below. Put the bound into the goal. What
     is left to prove says only that a certain square is `≥ 0`. Which square?
     In Lean: the tactic does the multiplication itself, but you must give it the square:
                                                                                       R10
-/
-- MILESTONE (optional: change or delete)
theorem contact_step {g h : ℝ} (hh : 0 < h) (s : ℝ × ℝ) (hy : 0 ≤ s.1)
    (hc : s.2 - g * h ≤ -(s.1 / h)) :
    step g h s = (0, -(s.1 / h)) ∧ E g (step g h s) ≤ E g s := by
  have hland : step g h s = (0, -(s.1 / h)) := by
    simp only [step]
    rw [max_eq_right hc]
    have hcancel : s.1 + h * -(s.1 / h) = 0 := by
      field_simp
      ring
    rw [hcancel]
  refine ⟨hland, ?_⟩
  rw [hland]
  simp only [E]
  have hw0 : 0 ≤ s.1 / h := by positivity
  have hw : g * s.1 = g * h * (s.1 / h) := by field_simp
  rw [hw]
  generalize s.1 / h = w at *
  -- WHY: `hc` times `w` gives `s.2 * w + w ^ 2 ≤ g * h * w`; what is left is this square, which a plain
  -- `nlinarith` does not find.
  nlinarith [sq_nonneg (s.2 + w)]

/- SKELETON · rest_step   (milestone 4: used by comes_to_rest)
  A ball on the ground that does not move up comes to rest in one step. In particular, rest stays rest.
  1. Add `hgh : 0 < g * h`:                                                            R8
  2. Open the step:                                                                    R1
  3. Put in `hy`, and clean up the zeros:                                              R11
       ⊢ (0 + h * max (s.2 - g * h) 0, max (s.2 - g * h) 0) = (0, 0)
  4. Which argument is the `max`? Prove the inequality from `hv` and `hgh` on the spot:
                                                                                       R6 with R5
     Clean up the zeros:                                                               R11
-/
-- MILESTONE (optional: change or delete)
theorem rest_step {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (s : ℝ × ℝ) (hy : s.1 = 0) (hv : s.2 ≤ 0) :
    step g h s = (0, 0) := by
  have hgh : 0 < g * h := by positivity
  simp only [step]
  rw [hy, zero_div, neg_zero]
  rw [max_eq_right (by linarith), mul_zero, add_zero]

/- SKELETON · flight_count   (milestone 5: used by comes_to_rest)
  If the first `n` steps are all flights, the energy after them is known exactly.
  1. Induction on `n`:                                                                 R12
  2. `0`: open the run and clean up:                                                   `simp [run]`
  3. `n + 1`: open one step of the run:                                                R13
     The last step is a flight, so milestone 2 applies. `hf` at `n` proves that:       R14, R15
     Now use `ih`. It asks for a proof that the first `n` steps are flights:           R14, R15
       ⊢ E g s0 - ↑n * ((g * h) ^ 2 / 2) - (g * h) ^ 2 / 2 = E g s0 - ↑(n + 1) * ((g * h) ^ 2 / 2)
  4. Split the cast, then finish the algebra:                                          R16 → R7
-/
-- MILESTONE (optional: change or delete)
theorem flight_count (g h : ℝ) (s0 : ℝ × ℝ) (n : ℕ)
    (hf : ∀ j < n, -((run g h s0 j).1 / h) ≤ (run g h s0 j).2 - g * h) :
    E g (run g h s0 n) = E g s0 - n * ((g * h) ^ 2 / 2) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run, flight_energy g h _ (hf n (by omega))]
    rw [ih (fun j hj => hf j (by omega))]
    push_cast
    ring

/- SKELETON · never_penetrates   (after milestone 1)
  Replace the `sorry` by `by` and indented tactics.
  Milestone 1 needs nothing about the state before the step. So look at the last step only:
                                                                                       R17
    `0`:     the start is given                                                        `exact`
    `k + 1`: `run … (k + 1)` is a `step` by definition                                 R15
-/
-- BEGIN SPEC
theorem never_penetrates (g : ℝ) {h : ℝ} (hh : 0 < h) (s0 : ℝ × ℝ) (hy : 0 ≤ s0.1) (k : ℕ) :
    0 ≤ (run g h s0 k).1 :=
-- END SPEC
  by
    cases k with
    | zero => exact hy
    | succ k => exact step_nonneg g hh _

/- SKELETON · energy_le   (after milestones 2 and 3)
  1. Open one step of the run on the left:                                             R13
  2. Flight or contact? Split on the two numbers inside the `max`:                     R18
       flight:  milestone 2, then the sign of `(g * h) ^ 2 / 2`                        R15, R8, R5
         ⊢ E g (run g h s0 k) - (g * h) ^ 2 / 2 ≤ E g (run g h s0 k)
       contact: the second half of milestone 3; never_penetrates supplies the height   R15
-/
-- BEGIN SPEC
theorem energy_le (g : ℝ) {h : ℝ} (hh : 0 < h) (s0 : ℝ × ℝ) (hy : 0 ≤ s0.1) (k : ℕ) :
    E g (run g h s0 (k + 1)) ≤ E g (run g h s0 k) :=
-- END SPEC
  by
    rw [run]
    rcases le_total (-((run g h s0 k).1 / h)) ((run g h s0 k).2 - g * h) with hf | hc
    · rw [flight_energy g h _ hf]
      have hsq : 0 ≤ (g * h) ^ 2 / 2 := by positivity
      linarith
    · exact (contact_step hh _ (never_penetrates g hh s0 hy k) hc).2

/- SKELETON · comes_to_rest   (after milestones 3, 4 and 5)
  1. Name the bound, to keep the goals short: `hN : ⌈…⌉₊ = N`:                         R19
       ⊢ ∃ K ≤ N + 2, ∀ k ≥ K, run g h s0 k = (0, 0)
  2. The main fact. Some step up to `N` is a contact:
       hcontact : ∃ j ≤ N, (run g h s0 j).2 - g * h ≤ -((run g h s0 j).1 / h)
     Suppose not:                                                                      R20
       hno : ∀ j ≤ N, -((run g h s0 j).1 / h) < (run g h s0 j).2 - g * h
     Then the first `N + 1` steps are flights, and that costs more energy than there is. Collect:
       hcount : milestone 5 with `n = N + 1`                                           R14, `.le`
       hpos   : 0 ≤ E g (run g h s0 (N + 1)), from never_penetrates                    R1, R8
       hsq    : 0 < (g * h) ^ 2                                                        R8
       hceil  : 2 * E g s0 ≤ ↑N * (g * h) ^ 2                                          R21, `rw [hN]`, R22
     Split the cast in hcount, and the four facts contradict each other:               R16, R5
  3. Take that `j` out of hcontact. Which `K` works? The contact step puts the ball on the ground, the step after
     it stops the ball:                                                                R23, R24
  4. Fix `k ≥ K` and use induction that starts at `K`:                                 `intro`, R25
       start: first get `0 ≤ (run g h s0 j).1` from never_penetrates; it is used twice  R15
              open two steps of the run, use the first half of milestone 3             R13, R15
         ⊢ step g h (0, -((run g h s0 j).1 / h)) = (0, 0)
         then milestone 4. It asks for two proofs about this pair:                     R15
           its height is `= 0`                                                         R26
           its velocity is `≤ 0`, because the height at step `j` was `≥ 0`             R8, R26
       next:  open one step, use `ih`, then milestone 4 again                          R13, `rw [ih]`, R15
         ⊢ step g h (0, 0) = (0, 0)
         the two proofs are now about the pair `(0, 0)`                                R26
-/
-- BEGIN SPEC
theorem comes_to_rest {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (s0 : ℝ × ℝ) (hy : 0 ≤ s0.1) :
    ∃ K ≤ ⌈2 * E g s0 / (g * h) ^ 2⌉₊ + 2, ∀ k ≥ K, run g h s0 k = (0, 0) :=
-- END SPEC
  by
    generalize hN : ⌈2 * E g s0 / (g * h) ^ 2⌉₊ = N
    have hcontact : ∃ j ≤ N, (run g h s0 j).2 - g * h ≤ -((run g h s0 j).1 / h) := by
      by_contra! hno
      have hcount := flight_count g h s0 (N + 1) (fun j hj => (hno j (by omega)).le)
      have hpos : 0 ≤ E g (run g h s0 (N + 1)) := by
        have hy' := never_penetrates g hh s0 hy (N + 1)
        simp only [E]
        positivity
      have hsq : 0 < (g * h) ^ 2 := by positivity
      have hceil := Nat.le_ceil (2 * E g s0 / (g * h) ^ 2)
      rw [hN, div_le_iff₀ hsq] at hceil
      push_cast at hcount
      linarith
    obtain ⟨j, hj, hc⟩ := hcontact
    refine ⟨j + 2, by omega, ?_⟩
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have hyj := never_penetrates g hh s0 hy j
      have hw0 : 0 ≤ (run g h s0 j).1 / h := by positivity
      rw [run, run, (contact_step hh _ hyj hc).1]
      exact rest_step hg hh _ rfl (neg_nonpos.mpr hw0)
    | succ k hk ih =>
      rw [run, ih]
      exact rest_step hg hh _ rfl le_rfl

end H230

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `step` contains a `max`, so every step is a flight or a contact, and you never need more than these two cases.
    For coming to rest, treat the energy as a budget: a flight costs the fixed amount `(g * h) ^ 2 / 2`, and the
    energy is never negative. So the ball cannot fly forever, and the budget says how long it can.
H2. Milestone 1: R1–R5. Milestone 2: R1, R6, R7. Milestone 3: name `s.1 / h` with R9, then R10 with one fact in its
    list, the square of a sum of the two velocities `s.2` and `w`. Milestone 5: R12–R16.
    `never_penetrates` needs `cases` (R17), not induction. `energy_le` needs the split R18 (W2 shows one).
    For `comes_to_rest`, W4 shows `by_contra!` (R20), W3 shows the rounding up (R21, R22). If step `j` is the
    contact, then `K = j + 2`.
H3. Milestone 3, last step: `hc` times `w` gives `s.2 * w + w ^ 2 ≤ g * h * w`, and then `0 ≤ (s.2 + w) ^ 2` is all
    that is missing: `nlinarith [sq_nonneg (s.2 + w)]`.
    `energy_le`, contact: `exact (contact_step hh _ (never_penetrates g hh s0 hy k) hc).2`.
    `comes_to_rest`: `have hcount := flight_count g h s0 (N + 1) (fun j hj => (hno j (by omega)).le)` and
    `have hceil := Nat.le_ceil (2 * E g s0 / (g * h) ^ 2)`, then `rw [hN, div_le_iff₀ hsq] at hceil`.
    The end: `induction k, hk using Nat.le_induction with`; in `base`,
    `rw [run, run, (contact_step hh _ hyj hc).1]`, then `exact rest_step hg hh _ rfl (neg_nonpos.mpr hw0)`.
-/
