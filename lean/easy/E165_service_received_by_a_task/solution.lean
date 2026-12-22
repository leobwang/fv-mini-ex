/- E165 | Service received under a schedule | 1-2 min | decide, Option-valued schedules, Finset.filter, Finset.card, real-time, mathlib
GOAL
  One processor runs tasks in unit time slots `s = 0, 1, 2, …`. A schedule `sched` says who runs in
  each slot: `sched s = some i` means task `i` runs, `sched s = none` means the processor is idle.
  The service of task `i` in `[0, t)`, written `service sched i t`, is the number of slots `s < t`
  that `sched` gives to `i`. The schedule `demoSched` has three tasks `0, 1, 2`: task 0 runs in every
  slot divisible by 4, task 1 in every odd slot, and the other slots are idle. Prove that in the first
  12 slots task 0 receives 3 units of service, task 1 receives 6, and task 2 receives none.

GUIDE
  Entries R1–R3: one per tactic or command, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E165

-- BEGIN SPEC
/-- Service of task `i` in `[0, t)`: the number of slots `s < t` in which `sched` runs `i`.
`none` is an idle slot. -/
def service {ι : Type} [DecidableEq ι] (sched : ℕ → Option ι) (i : ι) (t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun s => sched s = some i)).card

/-- Three tasks: task 0 in slots 0, 4, 8, …; task 1 in the odd slots; idle in slots 2, 6, 10, …. -/
def demoSched (s : ℕ) : Option (Fin 3) :=
  if s % 4 = 0 then some 0 else if s % 2 = 1 then some 1 else none
-- END SPEC

/- SKELETON · demo_service
  1. Look before you prove: print the schedule and the three counts                          R1
     (to see in a goal which slots are counted, unfold the count)                            R2
  2. Schedule, task and `t` are all fixed, so let Lean count, all three conjuncts at once    R3
-/
-- BEGIN SPEC
theorem demo_service :
    service demoSched 0 12 = 3 ∧ service demoSched 1 12 = 6 ∧ service demoSched 2 12 = 0 :=
-- END SPEC
  by decide

end E165

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Nothing here is symbolic: 12 slots, 3 tasks, one fixed schedule. Try
    `#eval (List.range 12).map demoSched` and count by eye (R1).
H2. Equality of natural numbers is decidable, and so is an `∧` of such equalities. One tactic
    evaluates a decidable statement about fixed values; there is no need to split the `∧` (R3).
H3. The whole proof is `by decide`.
-/
