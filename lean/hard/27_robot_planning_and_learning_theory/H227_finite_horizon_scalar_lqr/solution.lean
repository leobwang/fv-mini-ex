/- H227 | Finite-horizon scalar LQR: the Riccati recursion is the optimal cost | 1-1.5 h | induction generalizing, Finset.sum_range_succ', field_simp, positivity, linarith, pattern matching, LQR, optimal control, mathlib
GOAL
  A robot starts at distance `x0` from its target. The command `u k` moves it from the state `x` to
  `a * x + b * u k`; `traj a b x0 u k` is the state after `k` steps. A step in state `x` with command `u` costs
  `q * x ^ 2 + r * u ^ 2`, and the final state `x` costs `qf * x ^ 2`; `cost a b q r qf N x0 u` is the total over
  `N` steps. Let `0 ≤ q`, `0 < r` and `0 ≤ qf`. `Pk a b q r qf k` is the weight `qf` after `k` Riccati steps; `k`
  counts the steps that are still to go. Prove: no command sequence costs less than `Pk … N * x0 ^ 2`, and some
  sequence costs exactly that. It follows `u k = -gain a b r (Pk … (N - 1 - k)) * (state at time k)`.

GUIDE
  Entries R1–R24: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
  Five milestones (four helper theorems and one helper function) come before the two main theorems.
-/
import Mathlib

namespace H227

-- BEGIN SPEC
/-- One Riccati step: the new cost weight, computed from the weight `p` of the next state. -/
noncomputable def riccati (a b q r p : ℝ) : ℝ :=
  q + a ^ 2 * p - (a * b * p) ^ 2 / (r + b ^ 2 * p)

/-- The feedback gain: the best command is `u = -gain a b r p * x`. -/
noncomputable def gain (a b r p : ℝ) : ℝ :=
  a * b * p / (r + b ^ 2 * p)

/-- The cost weight with `k` steps to go: the final weight `qf`, then `k` Riccati steps. -/
noncomputable def Pk (a b q r qf : ℝ) : ℕ → ℝ
  | 0 => qf
  | k + 1 => riccati a b q r (Pk a b q r qf k)

/-- The state after `k` steps from `x0` under the commands `u 0, u 1, …`. -/
noncomputable def traj (a b x0 : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => x0
  | k + 1 => a * traj a b x0 u k + b * u k

/-- The total cost of `N` steps from `x0` under the commands `u`, with the final cost. -/
noncomputable def cost (a b q r qf : ℝ) (N : ℕ) (x0 : ℝ) (u : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (q * traj a b x0 u k ^ 2 + r * u k ^ 2) + qf * traj a b x0 u N ^ 2
-- END SPEC

/- SKELETON · one_step   (milestone 1: used by both main theorems)
  One step, with weight `p` for the next state: the cost is a part without `u` plus a positive number times a
  square. On paper first: expand the left side in powers of `u`; the factor of `u ^ 2` is `r + b ^ 2 * p`.
  1. Replace `riccati` and `gain` by their formulas:                                  R1
  2. Clear the denominator (`hr` and `hp` must be in the context):                    R2
     Checkpoint: no `/` is left in the goal
  3. Finish the polynomial identity:                                                  R3
-/
-- MILESTONE (optional: change or delete)
theorem one_step (a b q : ℝ) {r p : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (x u : ℝ) :
    q * x ^ 2 + r * u ^ 2 + p * (a * x + b * u) ^ 2 =
      riccati a b q r p * x ^ 2 + (r + b ^ 2 * p) * (u + gain a b r p * x) ^ 2 := by
  unfold riccati gain
  field_simp
  ring

/- SKELETON · Pk_nonneg   (milestone 2: used by both main theorems)
  1. Induction on `k`:                                                                R4
  2. `k = 0`: `Pk … 0` is `qf` by definition:                                         R5
  3. `k + 1`: open one step of the recursion:                                         R6
       ih : 0 ≤ Pk a b q r qf k ⊢ 0 ≤ riccati a b q r (Pk a b q r qf k)
     `riccati` contains a `-`, so its sign cannot be read off. First write it without `-`
     (W1 does this for another formula):
       hform : riccati a b q r (Pk a b q r qf k) =
           q + a ^ 2 * Pk a b q r qf k * r / (r + b ^ 2 * Pk a b q r qf k)            R1, R2, R3
     Replace it, and now every part has a visible sign:                               rw [hform], R7
-/
-- MILESTONE (optional: change or delete)
theorem Pk_nonneg (a b : ℝ) {q r qf : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hqf : 0 ≤ qf) (k : ℕ) :
    0 ≤ Pk a b q r qf k := by
  induction k with
  | zero => exact hqf
  | succ k ih =>
    rw [Pk]
    -- WHY: `positivity` cannot see the sign of a difference, so remove the `-` first.
    have hform : riccati a b q r (Pk a b q r qf k) =
        q + a ^ 2 * Pk a b q r qf k * r / (r + b ^ 2 * Pk a b q r qf k) := by
      unfold riccati
      field_simp
      ring
    rw [hform]
    positivity

/- SKELETON · traj_shift   (milestone 3: used by milestone 4 and by riccati_attained)
  Take the first step, then start the clock again: the same states come out.
  1. Induction on `k`:                                                                R4
  2. `k = 0`: both sides compute to `a * x0 + b * u 0`:                               R8
  3. `k + 1`: open the last step on the left, then use `ih`:                          R6, rw [ih]
       ⊢ a * traj a b (a * x0 + b * u 0) (fun j => u (j + 1)) k + b * u (k + 1) =
           traj a b (a * x0 + b * u 0) (fun j => u (j + 1)) (k + 1)
     The right side is the left side after one step of the recursion:                 R8
-/
-- MILESTONE (optional: change or delete)
theorem traj_shift (a b x0 : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    traj a b x0 u (k + 1) = traj a b (a * x0 + b * u 0) (fun j => u (j + 1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [traj, ih]
    rfl

/- SKELETON · cost_succ   (milestone 4: used by both main theorems)
  The cost of `N + 1` steps is the cost of the first step plus the cost of `N` steps from the next state.
  1. Open `cost` on both sides:                                                       R1
  2. Split the term for `k = 0` off the sum on the left:                              R9
       it now starts with   ∑ k ∈ Finset.range N, (q * traj a b x0 u (k + 1) ^ 2 + r * u (k + 1) ^ 2) + …
  3. Rewrite every state at time `k + 1` with milestone 3. It sits under `∑`:         R10
  4. The state at time 0 is `x0`:                                                     R6
     Checkpoint: both sides have the same summands, in another order
  5. Reorder them:                                                                    R3
-/
-- MILESTONE (optional: change or delete)
theorem cost_succ (a b q r qf : ℝ) (N : ℕ) (x0 : ℝ) (u : ℕ → ℝ) :
    cost a b q r qf (N + 1) x0 u =
      q * x0 ^ 2 + r * u 0 ^ 2 + cost a b q r qf N (a * x0 + b * u 0) (fun j => u (j + 1)) := by
  unfold cost
  rw [Finset.sum_range_succ']
  simp only [traj_shift]
  rw [traj]
  ring

/- SKELETON · prepend   (milestone 5: used by riccati_attained)
  The command sequence that starts with `c` and then goes on with `v 0, v 1, v 2, …`. Say what the command is at
  time 0, and what it is at time `k + 1`:                                             R11
-/
-- MILESTONE (optional: change or delete)
def prepend (c : ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => c
  | k + 1 => v k

/- SKELETON · riccati_lower_bound   (after milestones 1, 2 and 4)
  Replace the `sorry` by `by` and indented tactics.
  1. Induction on `N`. After the first step both the state and the commands are different ones, so `ih` must
     hold for all `x0` and all `u`:                                                   R12
       ih : ∀ (x0 : ℝ) (u : ℕ → ℝ), Pk a b q r qf N * x0 ^ 2 ≤ cost a b q r qf N x0 u
  2. `N = 0`: both sides are `qf * x0 ^ 2`:                                           R13
  3. `N + 1`: milestone 4 on the right, one step of `Pk` on the left:                 R14, R6
       ⊢ riccati a b q r (Pk a b q r qf N) * x0 ^ 2 ≤
           q * x0 ^ 2 + r * u 0 ^ 2 + cost a b q r qf N (a * x0 + b * u 0) fun j => u (j + 1)
  4. Collect four facts:
       hP    : 0 ≤ Pk a b q r qf N                                                    milestone 2
       hnext : Pk a b q r qf N * (a * x0 + b * u 0) ^ 2 ≤
                 cost a b q r qf N (a * x0 + b * u 0) fun j => u (j + 1)              R15
       hstep : milestone 1 with `p = Pk a b q r qf N` and the command `u 0`           R15
       hsq   : the last summand in hstep is `≥ 0`                                     R7
  5. The goal is a linear combination of hnext, hstep and hsq:                        R16
-/
-- BEGIN SPEC
theorem riccati_lower_bound {a b q r qf : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hqf : 0 ≤ qf)
    (N : ℕ) (x0 : ℝ) (u : ℕ → ℝ) : Pk a b q r qf N * x0 ^ 2 ≤ cost a b q r qf N x0 u :=
-- END SPEC
  by
    -- WHY: the tail starts in another state with other commands, so `ih` must hold for all `x0` and `u`.
    induction N generalizing x0 u with
    | zero => simp [cost, Pk, traj]
    | succ N ih =>
      rw [cost_succ, Pk]
      have hP := Pk_nonneg a b hq hr hqf N
      have hnext := ih (a * x0 + b * u 0) (fun j => u (j + 1))
      have hstep := one_step a b q hr hP x0 (u 0)
      have hsq : 0 ≤ (r + b ^ 2 * Pk a b q r qf N) *
          (u 0 + gain a b r (Pk a b q r qf N) * x0) ^ 2 := by positivity
      linarith

/- SKELETON · riccati_attained   (after all five milestones)
  Replace the `sorry` by `by` and indented tactics.
  1. Induction on `N`, with `ih` for all `x0`:                                        R12
  2. `N = 0`: any sequence will do, for instance `fun _ => 0`:                        R17
       first part: there is no `k < 0`:                                               R18, R19
       second part: as in riccati_lower_bound:                                        R13
  3. `N + 1`: which command comes first? The one that makes the square in milestone 1 zero, with
     `p = Pk a b q r qf N`. Take `ih` at the state it leads to, and unpack it:        R20
       v     : ℕ → ℝ
       hv    : v follows the feedback for `N` steps from that state
       hcost : v costs `Pk a b q r qf N * (that state) ^ 2`
     Put the first command in front of `v` with milestone 5:                          R17
  4. Feedback part. Fix `k < N + 1`, and treat `k = 0` and `k + 1` separately:        R18, R21
       `k = 0`: both sides compute to the first command:                              R8
       `k + 1`: milestone 3, then open `prepend`:                                     R14, R22
         ⊢ v k = -gain a b r (Pk a b q r qf (N + 1 - 1 - (k + 1))) * traj … k
       The index is not yet the one in `hv`:
         hidx : N + 1 - 1 - (k + 1) = N - 1 - k                                       R19
       rw [hidx], then `hv` at `k`:                                                   R23
  5. Cost part. Milestone 4, then open `prepend`, then hcost:                         R14, R22, rw [hcost]
         ⊢ q * x0 ^ 2 + r * (-gain a b r (Pk a b q r qf N) * x0) ^ 2 +
               Pk a b q r qf N * (a * x0 + b * (-gain a b r (Pk a b q r qf N) * x0)) ^ 2 =
             Pk a b q r qf (N + 1) * x0 ^ 2
     Milestone 1 turns the left side into a square that is 0 plus the rest. One step of `Pk` on the
     right, then finish:                                                              R24, R6, R3
-/
-- BEGIN SPEC
theorem riccati_attained {a b q r qf : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hqf : 0 ≤ qf)
    (N : ℕ) (x0 : ℝ) :
    ∃ u : ℕ → ℝ, (∀ k < N, u k = -gain a b r (Pk a b q r qf (N - 1 - k)) * traj a b x0 u k) ∧
      cost a b q r qf N x0 u = Pk a b q r qf N * x0 ^ 2 :=
-- END SPEC
  by
    induction N generalizing x0 with
    | zero =>
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro k hk
        omega
      · simp [cost, Pk, traj]
    | succ N ih =>
      obtain ⟨v, hv, hcost⟩ := ih (a * x0 + b * (-gain a b r (Pk a b q r qf N) * x0))
      refine ⟨prepend (-gain a b r (Pk a b q r qf N) * x0) v, ?_, ?_⟩
      · intro k hk
        cases k with
        | zero => rfl
        | succ k =>
          rw [traj_shift]
          simp only [prepend]
          have hidx : N + 1 - 1 - (k + 1) = N - 1 - k := by omega
          rw [hidx]
          exact hv k (by omega)
      · rw [cost_succ]
        simp only [prepend]
        rw [hcost, one_step a b q hr (Pk_nonneg a b hq hr hqf N), Pk]
        ring

end H227

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Think backward in time (dynamic programming). With `N + 1` steps to go, you pay for one step and then face the
    same problem with `N` steps from another state. If the rest costs at least `Pk … N * (next state) ^ 2`, only one
    command is left to choose, and milestone 1 says what the best choice costs. So: induction on `N`, for all
    starting states at once.
H2. Milestone 1: R1, R2, R3. Milestone 2: R4; the step is W1 for another formula. Milestone 3: R4, R8, R6, R8.
    Milestone 4: W2 has the same shape (R9, R10, R3). Lower bound: W3 has the same shape (R12, R15, R16).
    Attained: W4 has the same shape (R20, R17, R21, R22, R23). Its first command is
    `-gain a b r (Pk a b q r qf N) * x0`, because with it the bracket `u + gain … * x0` is 0.
H3. `Pk_nonneg`: `hform` has the proof `by unfold riccati; field_simp; ring`.
    `cost_succ`: `unfold cost`, `rw [Finset.sum_range_succ']`, `simp only [traj_shift]`, `rw [traj]`, `ring`.
    Lower bound, step case: `have hnext := ih (a * x0 + b * u 0) (fun j => u (j + 1))` and
    `have hstep := one_step a b q hr hP x0 (u 0)`, then `hsq` by `positivity`, then `linarith`.
    Attained, step case: `obtain ⟨v, hv, hcost⟩ := ih (a * x0 + b * (-gain a b r (Pk a b q r qf N) * x0))` and
    `refine ⟨prepend (-gain a b r (Pk a b q r qf N) * x0) v, ?_, ?_⟩`. After milestone 4 and `hcost`, use
    `rw [one_step a b q hr (Pk_nonneg a b hq hr hqf N), Pk]`.
-/
