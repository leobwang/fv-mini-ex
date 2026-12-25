/- H182 | EDF meets every deadline under the processor-demand condition | 1.5-2 h | real-time scheduling, EDF, invariant, Finset.sum, filter, add_sum_erase, sum_le_sum, ℕ subtraction, mathlib
GOAL
  One processor runs a finite set `J` of *jobs* in unit time slots; slot `t` is the interval `[t, t+1)`. Job `j` is
  *released* at time `r j` (it cannot run earlier), needs `c j` slots of *work*, and is due at its *deadline* `d j`.
  A *schedule* `sched : ℕ → Option J` names the job that runs in each slot; `none` means that the processor is idle.
  `rem c sched t j` is the work of `j` that is left at time `t`. A job is *pending* when it is released and has work
  left. *Earliest deadline first* (EDF) always runs a pending job with the smallest deadline, and is idle only when
  nothing is pending. The *processor-demand condition* says: for every interval `[a, b)`, the jobs released at or
  after `a` and due by `b` need at most `b - a` slots in total. If it fails, no schedule can meet all deadlines.
  Prove that for EDF it is enough: at time `d j`, no work of job `j` is left.
  The model: one processor, a job can be interrupted at every slot boundary, and switching jobs costs no time.
  Ties between equal deadlines may be broken in any way.

GUIDE
  Entries R1–R22: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H182

-- BEGIN SPEC
/-- The work of job `j` that is not done at time `t`. Each slot given to `j` does one unit. -/
def rem {J : Type} [DecidableEq J] (c : J → ℕ) (sched : ℕ → Option J) : ℕ → J → ℕ
  | 0, j => c j
  | t + 1, j => rem c sched t j - (if sched t = some j then 1 else 0)

/-- Job `j` can run in slot `t`: it is released and has work left. -/
def Pending {J : Type} [DecidableEq J] (r c : J → ℕ) (sched : ℕ → Option J) (t : ℕ) (j : J) : Prop :=
  r j ≤ t ∧ 0 < rem c sched t j

/-- Earliest deadline first: a job that runs is pending, and no pending job has an earlier deadline;
the processor is idle only when no job is pending. -/
def IsEDF {J : Type} [DecidableEq J] (r d c : J → ℕ) (sched : ℕ → Option J) : Prop :=
  ∀ t, (∀ j, sched t = some j →
      Pending r c sched t j ∧ ∀ k, Pending r c sched t k → d j ≤ d k) ∧
    (sched t = none → ∀ j, ¬ Pending r c sched t j)

/-- The processor-demand condition: the jobs released at or after `a` and due by `b` need at most
`b - a` slots. -/
def DemandOK {J : Type} [Fintype J] (r d c : J → ℕ) : Prop :=
  ∀ a b, a ≤ b → ∑ j with a ≤ r j ∧ d j ≤ b, c j ≤ b - a
-- END SPEC

/-- Helper, not part of the spec: the total work left at time `t` on the jobs due by `D`. -/
def work {J : Type} [Fintype J] [DecidableEq J] (d c : J → ℕ) (sched : ℕ → Option J) (t D : ℕ) : ℕ :=
  ∑ j with d j ≤ D, rem c sched t j

/- SKELETON · rem_le   (milestone 1: work never grows; used by milestone 3)
  Replace the `sorry` by tactics, here and in every milestone.
  1. Induction on `t`:                                                        R1
  2. Time 0: unfold `rem`. This closes the goal:                              R2
  3. Time `t + 1`: unfold one step of `rem`:                                  R2
       checkpoint: ⊢ (rem c sched t j - if sched t = some j then 1 else 0) ≤ c j
     finish with the induction hypothesis:                                    R3
-/
-- MILESTONE (optional: change or delete)
theorem rem_le {J : Type} [DecidableEq J] (c : J → ℕ) (sched : ℕ → Option J) (t : ℕ) (j : J) :
    rem c sched t j ≤ c j := by
  induction t with
  | zero => rw [rem]
  | succ t ih =>
    rw [rem]
    omega

/- SKELETON · work_drops   (milestone 2: a useful slot; used by milestone 5)
  If the job that runs is due by `D`, the work due by `D` goes down by exactly 1. Only one term of the sum changes.
  W1 is the same argument on another object.
  1. Unfold `work`. Job `j` is one of the jobs in the sum:                    R4, R5
       hmem : j ∈ Finset.univ.filter (fun k => d k ≤ D)
  2. Take the term of `j` out of both sums:                                   R6 (twice)
  3. The other terms are the same at `t` and at `t + 1`:                      R7
       hoth : ∑ k ∈ (Finset.univ.filter (fun k => d k ≤ D)).erase j, rem c sched (t + 1) k =
              ∑ k ∈ (Finset.univ.filter (fun k => d k ≤ D)).erase j, rem c sched t k
     for one such `k`: it is not `j`, so slot `t` is not its slot             R8, R9
       hs : sched t ≠ some k
     and one step of `rem` changes nothing:                                   R2 → R10
  4. The term of `j`:                                                         R2 → R10
       hself : rem c sched (t + 1) j = rem c sched t j - 1
  5. Rewrite with `hoth` and `hself`, then finish. `hpos` is needed here:
     in `ℕ`, `0 - 1` is `0`.                                                  R3
-/
-- MILESTONE (optional: change or delete)
theorem work_drops {J : Type} [Fintype J] [DecidableEq J] {d c : J → ℕ} {sched : ℕ → Option J}
    {t D : ℕ} {j : J} (hj : sched t = some j) (hpos : 0 < rem c sched t j) (hd : d j ≤ D) :
    work d c sched (t + 1) D + 1 = work d c sched t D := by
  unfold work
  have hmem : j ∈ Finset.univ.filter (fun k => d k ≤ D) := by
    rw [Finset.mem_filter_univ]
    exact hd
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hoth : ∑ k ∈ (Finset.univ.filter (fun k => d k ≤ D)).erase j, rem c sched (t + 1) k =
      ∑ k ∈ (Finset.univ.filter (fun k => d k ≤ D)).erase j, rem c sched t k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hne : k ≠ j := Finset.ne_of_mem_erase hk
    have hs : sched t ≠ some k := by
      intro h
      rw [hj] at h
      exact hne (Option.some.inj h).symm
    rw [rem, if_neg hs, Nat.sub_zero]
  have hself : rem c sched (t + 1) j = rem c sched t j - 1 := by
    rw [rem, if_pos hj]
  rw [hoth, hself]
  -- WHY: without `hpos` this is false: in ℕ, `0 - 1 + 1 = 1`.
  omega

/- SKELETON · work_fresh   (milestone 3: a slot that helps nobody due by `D`; used by milestone 5)
  Suppose no job due by `D` is pending at `t`. Then a job due by `D` that still has work is not released yet: its
  release is `t + 1` or later. So the work due by `D` is covered by the demand of one interval. W2 has the same shape.
  1. Which interval `[a, b)`? Go through its demand:                          R11
  2. Compare the two sums. They run over different sets of jobs, so first
     move both conditions inside the sums:                                    R4, R12
     then compare term by term:                                               R13
  3. For one job `k`, collect what you know about it:
       h1 : rem c sched t k ≤ c k                                             milestone 1
       h2 : r k ≤ t ∧ 0 < rem c sched t k → D < d k                           `have`, R4
  4. Unfold one step of `rem`, split every `if`, and finish each case:        R2, R14, R3
-/
-- MILESTONE (optional: change or delete)
theorem work_fresh {J : Type} [Fintype J] [DecidableEq J] {r d c : J → ℕ} {sched : ℕ → Option J}
    (hD : DemandOK r d c) {t D : ℕ} (htD : t + 1 ≤ D)
    (hno : ∀ k, Pending r c sched t k → D < d k) :
    work d c sched (t + 1) D ≤ D - (t + 1) := by
  -- WHY: the interval starts at `t + 1`, not at `t`: slot `t` is already over.
  refine le_trans ?_ (hD (t + 1) D htD)
  unfold work
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro k _
  have h1 := rem_le c sched t k
  have h2 := hno k
  unfold Pending at h2
  rw [rem]
  split_ifs <;> omega

/- SKELETON · Inv   (milestone 4: the invariant; you write its body)
  "Job `j` is done at time `d j`" is not enough for an induction on time: at time `t` it says nothing about jobs
  that are due later. Look for a statement about time `t` that
    - speaks about every deadline from `t` on, not about one job;
    - compares the work due by that deadline with the slots that are left before it (use `work`);
    - at time 0, is the demand condition for intervals that start at 0;
    - at a time equal to a deadline, leaves no room for any work due by then.
  Say what happens to deadlines before `t`: your formula need not hold for them. Replace the `sorry` by your formula.
-/
-- MILESTONE (optional: change or delete; inv_step uses Inv)
def Inv {J : Type} [Fintype J] [DecidableEq J] (d c : J → ℕ) (sched : ℕ → Option J) (t : ℕ) : Prop :=
  ∀ D, t ≤ D → work d c sched t D + t ≤ D

/- SKELETON · inv_step   (milestone 5: EDF keeps the invariant; used by the theorem)
  1. Introduce what your `Inv` quantifies over; call the deadline `D`.
     Then read what EDF says about slot `t`:                                  R15
       hrun : ∀ (j : J), sched t = some j → Pending r c sched t j ∧ ∀ (k : J), Pending r c sched t k → d j ≤ d k
       hidle : sched t = none → ∀ (j : J), ¬Pending r c sched t j
  2. What does slot `t` do?                                                   R16
     a. Nothing: no job is pending. Milestone 3 applies:                      R17
     b. It runs `j`. Is `j` due by `D`?                                       R15, R18
          Yes: use `h` for the same `D`, and milestone 2.                     R19
          No: every pending job is due after `D`. Why? Milestone 3.           R19
     In each of the three cases, linear arithmetic finishes:                  R3
-/
-- MILESTONE (optional: change or delete)
theorem inv_step {J : Type} [Fintype J] [DecidableEq J] {r d c : J → ℕ} {sched : ℕ → Option J}
    (hE : IsEDF r d c sched) (hD : DemandOK r d c) {t : ℕ} (h : Inv d c sched t) :
    Inv d c sched (t + 1) := by
  intro D htD
  obtain ⟨hrun, hidle⟩ := hE t
  rcases hs : sched t with _ | j
  · -- WHY: this is where "idle only when nothing is pending" is needed.
    have h2 := work_fresh hD htD (fun k hk => absurd hk (hidle hs k))
    omega
  · obtain ⟨hp, hmin⟩ := hrun j hs
    by_cases hd : d j ≤ D
    · have h1 := h D (by omega)
      have h2 := work_drops hs hp.2 hd
      omega
    · -- WHY: this is where "earliest deadline" is needed.
      have h2 := work_fresh hD htD (fun k hk => lt_of_lt_of_le (not_le.mp hd) (hmin k hk))
      omega

/- SKELETON · edf_meets_deadlines   (after the milestones)
  Replace the `sorry` by `by` and indented tactics. W3 has the same shape.
  1. The invariant holds at every time:                                       R1
       hinv : ∀ t, Inv d c sched t
       time 0: the demand condition for an interval that starts at 0, with
       `work` and `rem` unfolded:                                             R19, R20
       time `t + 1`: milestone 5
  2. For the job `j`, use the invariant at a well chosen time and deadline.
     No work due by then is left:                                             R19, R3
       h0 : work d c sched (d j) (d j) = 0
  3. A sum of natural numbers is 0 only if every term is 0:                   R4, R21
     and `j` is one of the terms:                                             R22
-/
-- BEGIN SPEC
theorem edf_meets_deadlines {J : Type} [Fintype J] [DecidableEq J] (r d c : J → ℕ)
    (sched : ℕ → Option J) (hE : IsEDF r d c sched) (hD : DemandOK r d c) :
    ∀ j, rem c sched (d j) j = 0 :=
-- END SPEC
  by
    have hinv : ∀ t, Inv d c sched t := by
      intro t
      induction t with
      | zero =>
        intro D _
        simpa [work, rem] using hD 0 D (Nat.zero_le D)
      | succ t ih => exact inv_step hE hD ih
    intro j
    have h := hinv (d j) (d j) le_rfl
    have h0 : work d c sched (d j) (d j) = 0 := by omega
    unfold work at h0
    rw [Finset.sum_eq_zero_iff] at h0
    exact h0 j (by rw [Finset.mem_filter_univ])

end H182

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not follow one job. Fix a deadline `D` and follow the total work due by `D`, from time 0 to time `D`: it must
    always fit in the slots that are left. A slot either does one unit of this work, or it shows that all of this
    work belongs to jobs that are not released yet. The demand condition is made for those jobs.
H2. `Inv` is a `∀` over the deadlines that are not in the past, and bounds `work` (its SKELETON lists what it must
    do). `inv_step` has three cases (R16, R18): idle and "runs a job due after `D`" are milestone 3, "runs a job due
    by `D`" is milestone 2 with `h` at the same `D`. In milestone 3 the interval starts at `t + 1` and ends at `D`
    (R11); then R12 on both sums and R13. The theorem uses the invariant at time `d j` for the deadline `d j`.
H3. `Inv`: `∀ D, t ≤ D → work d c sched t D + t ≤ D`.
    Milestone 2: `rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]`.
    Milestone 3: `refine le_trans ?_ (hD (t + 1) D htD)`, `unfold work`, `rw [Finset.sum_filter, Finset.sum_filter]`,
    `apply Finset.sum_le_sum`; the last line is `split_ifs <;> omega`.
    Milestone 5, idle: `work_fresh hD htD (fun k hk => absurd hk (hidle hs k))`; for a job due after `D`, the
    last argument is `fun k hk => lt_of_lt_of_le (not_le.mp hd) (hmin k hk)`.
    Theorem, time 0: `simpa [work, rem] using hD 0 D (Nat.zero_le D)`.
-/
