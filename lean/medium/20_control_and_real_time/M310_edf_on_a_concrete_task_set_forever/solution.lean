/- M310 | EDF on a full-utilization task set, forever, via the hyperperiod | 15-20 min | decide, periodicity, strong induction, simp only under binders, scheduling, mathlib
GOAL
  One processor runs three periodic tasks in unit slots 0, 1, 2, …. Task `i` gets a new job, `C i` slots of work,
  at every multiple of its period `T i`, and that job is due when the next one arrives (its deadline). The periods
  are 3, 4 and 6 and the jobs take 1, 2 and 1 slots, so the utilization (the fraction of time that the tasks need)
  is 1/3 + 2/4 + 1/6 = 1: there is no slot to spare. The processor uses EDF, earliest deadline first: in each slot
  it runs a task with work left whose deadline comes soonest, and the lowest index wins a tie. The deadlines matter
  here: a processor that always runs the unfinished task with the shortest period misses one in the first 12 slots.
  Prove (1) that the work left repeats every 12 slots, the hyperperiod (the least common multiple of the periods),
  and (2) that no job ever misses its deadline.
  Model: preemption only at slot boundaries, no switching cost, all first jobs arrive at time 0. A job that is late
  counts as a miss and is then dropped.

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M310

-- BEGIN SPEC
/-- `C i` is the length of a job of task `i`, in slots -/
def C : Fin 3 → ℕ := ![1, 2, 1]

/-- `T i` is the period of task `i`: a new job arrives at times `0, T i, 2 * T i, …` -/
def T : Fin 3 → ℕ := ![3, 4, 6]

/-- the deadline of the job that task `i` has in slot `t`: the first multiple of `T i` after `t` -/
def dl (t : ℕ) (i : Fin 3) : ℕ := (t / T i + 1) * T i

/-- EDF: the task to run in slot `t`, where `r i` is the work that task `i` has left. Go through the tasks
0, 1, 2 and keep the best one so far: skip a task with no work left, and replace the best one only by a
strictly earlier deadline. So the lowest index wins a tie, and `none` means that no work is left. -/
def pick (r : Fin 3 → ℕ) (t : ℕ) : Option (Fin 3) :=
  (List.finRange 3).foldl (fun best i =>
    if r i = 0 then best
    else match best with
      | none => some i
      | some b => if dl t i < dl t b then some i else some b) none

/-- the work that task `i` has left at the end of slot `t`: the task that ran has one unit less -/
def after (r : Fin 3 → ℕ) (t : ℕ) (i : Fin 3) : ℕ :=
  if pick r t = some i then r i - 1 else r i

/-- the work left at the start of slot `t + 1`: a task whose period ends there gets a new job (a late job is
dropped), and every other task keeps what it has left -/
def step (r : Fin 3 → ℕ) (t : ℕ) : Fin 3 → ℕ :=
  fun i => if (t + 1) % T i = 0 then C i else after r t i

/-- the run: `stateAt t i` is the work that task `i` has left at the start of slot `t` -/
def stateAt : ℕ → Fin 3 → ℕ
  | 0 => C
  | t + 1 => step (stateAt t) t

/-- a deadline is missed at the end of slot `t`: some task has its deadline there and still has work left -/
def miss (r : Fin 3 → ℕ) (t : ℕ) : Prop :=
  ∃ i, (t + 1) % T i = 0 ∧ 0 < after r t i

/-- for given numbers, Lean can compute whether a deadline is missed -/
instance missDecidable (r : Fin 3 → ℕ) (t : ℕ) : Decidable (miss r t) :=
  inferInstanceAs (Decidable (∃ i, (t + 1) % T i = 0 ∧ 0 < after r t i))
-- END SPEC

/- SKELETON · schedule_repeats
  0. Look at the schedule first (task run, work left), slot by slot:
       #eval (List.range 24).map fun t => (pick (stateAt t) t, List.ofFn (stateAt t))
  1. `step r t` looks at the clock `t` in two ways only: through remainders `(t + 1) % T i`, and by comparing
     deadlines. Show that 12 more slots change neither. Write these facts as lemmas above the theorem, for all
     `r : Fin 3 → ℕ`, `t : ℕ`, `i : Fin 3`; use the earlier ones in the later ones:
       dl_shift    : dl (t + 12) i = dl t i + 12                                R1 → R2 → R3
         `dl` hides the vector `T`, so open both names in the one `simp` of R2.
       pick_shift  : pick r (t + 12) = pick r t                                 R4 → R5
         In the state after R4, the comparison inside the fold on the left is
           if dl t i + 12 < dl t b + 12 then some i else some b
       mod_shift   : (t + 12 + 1) % T i = (t + 1) % T i                         R1 → R2 → R3
       after_shift : after r (t + 12) i = after r t i                           R4
       step_shift  : step r (t + 12) = step r t                                 R6 → R4
  2. Induction on `t`:                                                          R7
  3. Case 0: only fixed numbers are left:                                       R10
  4. Case t + 1: bring the goal into the form `stateAt (… + 1)`, open ONE step
     of the left run, and then use `ih` at once:                                R8 → R9 → R14
     State before `ih` is used:
           ih : stateAt (t + 12) = stateAt t
           ⊢ step (stateAt (t + 12)) (t + 12) = stateAt (t + 1)
     Then the shift of the step, and the same step on the right:                R14 → R9
-/
theorem dl_shift (t : ℕ) (i : Fin 3) : dl (t + 12) i = dl t i + 12:= by
  fin_cases i <;> simp [dl, T] <;> omega

theorem pick_shift (r : Fin 3 → ℕ) (t : ℕ) : pick r (t + 12) = pick r t := by
  -- WHY: `rw [dl_shift]` fails here, because `i` and `b` are bound inside the fold.
  simp only [pick, dl_shift, add_lt_add_iff_right]

theorem mod_shift (t : ℕ) (i : Fin 3) : (t + 12 + 1) % T i = (t + 1) % T i := by
  fin_cases i <;> simp [T] <;> omega

theorem after_shift (r : Fin 3 → ℕ) (t : ℕ) (i : Fin 3) : after r (t + 12) i = after r t i := by
  simp only [after, pick_shift]

theorem step_shift (r : Fin 3 → ℕ) (t : ℕ) : step r (t + 12) = step r t := by
  funext i
  simp only [step, mod_shift, after_shift]

-- BEGIN SPEC
theorem schedule_repeats (t : ℕ) : stateAt (t + 12) = stateAt t :=
-- END SPEC
  by
    induction t with
    | zero => decide
    | succ t ih =>
      -- WHY: `ih` comes before the second `stateAt`, or `rw` would open `stateAt (t + 12)` as well.
      rw [Nat.add_right_comm, stateAt, ih, step_shift, stateAt]

/- SKELETON · no_deadline_missed
  1. One more shift lemma, from the facts of the first theorem:
       miss_shift : miss r (t + 12) ↔ miss r t                                  R4
  2. The first hyperperiod is a finite check. Prove it as a fact on its own:    R10
       hstart : ∀ t < 12, ¬ miss (stateAt t) t
  3. All later slots come back to it. "No miss in slot t" does not follow from
     "no miss in slot t - 1", but it does follow from slot t - 12. So use an
     induction whose hypothesis covers every earlier slot:                      R11
  4. Is `t` in the first hyperperiod?                                           R12
     4a. Yes: `hstart`.
     4b. No: write `t` as `s + 12`:                                             R13
           ih : ∀ m < s + 12, ¬miss (stateAt m) m
           ⊢ ¬miss (stateAt (s + 12)) (s + 12)
         Shift the state (the first theorem) and the clock (`miss_shift`), then
         use `ih` at the earlier slot; its bound is arithmetic:                 R14, R3
-/
theorem miss_shift (r : Fin 3 → ℕ) (t : ℕ) : miss r (t + 12) ↔ miss r t := by
  simp only [miss, mod_shift, after_shift]

-- BEGIN SPEC
theorem no_deadline_missed (t : ℕ) : ¬ miss (stateAt t) t :=
-- END SPEC
  by
    have hstart : ∀ t < 12, ¬ miss (stateAt t) t := by decide
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      by_cases h : t < 12
      · exact hstart t h
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 12 := ⟨t - 12, by omega⟩
        rw [schedule_repeats, miss_shift]
        exact ih s (by omega)

end M310

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. 12 is a multiple of 3, 4 and 6. So 12 slots later every task is at the same point of its period, every deadline
    is 12 later, and the comparisons between deadlines come out the same. A machine that is back in its old state
    and makes the same steps does the same again.
H2. Shift lemmas: `fin_cases i` (R1), `simp` with the vector, and with `dl` where it occurs (R2), and
    `omega` (R3) for the two about numbers; `simp only` with the definition and the earlier lemmas (R4) for the
    others. `rw` cannot rewrite inside the fold of `pick`. First theorem: induction (R7) with `decide` (R10) at 0.
    Second theorem: `decide` for the slots below 12 (R10), strong induction (R11) and `t = s + 12` (R13) for the
    rest.
H3. `dl_shift`: `fin_cases i <;> simp [dl, T] <;> omega`.
    `pick_shift`: `simp only [pick, dl_shift, add_lt_add_iff_right]`.
    `step_shift`: `funext i; simp only [step, mod_shift, after_shift]`.
    First theorem, case t + 1: `rw [Nat.add_right_comm, stateAt, ih, step_shift, stateAt]`.
    Second theorem, case 4b: `rw [schedule_repeats, miss_shift]`, then `exact ih s (by omega)`.
-/
