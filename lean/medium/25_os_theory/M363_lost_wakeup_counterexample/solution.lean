/- M363 | Check-then-sleep without the lock loses the wakeup | 10-15 min | operating systems, lost wakeup, step relation, interleaving, ReflTransGen, counterexample trace, cases on a step, mathlib
GOAL
  Two threads share a boolean `flag`, false at first. The waiter must not continue before `flag` is true: it
  checks `flag` and, if it is false, goes to sleep, that is, it stops running until another thread wakes it.
  The signaler sets `flag` and then wakes the waiter if it is asleep; otherwise its wakeup does nothing. No
  lock protects the waiter's check together with its sleep. `Step s t` says that one action of one thread
  takes state `s` to state `t`; `Relation.ReflTransGen Step s t` says that zero or more steps do.
  Prove the bug, called a lost wakeup: a run from `init` ends with the waiter asleep, the signaler finished
  and `flag` already true. Then prove that such a state is stuck forever: no run leaves it.
  Model: `check`, `sleep`, `setFlag` and `wake` are atomic, and the steps of the two threads interleave in any
  order. Left out: locks, spurious wakeups (a sleeper that wakes with no signal), timeouts, a second signal.
BANNED: grind

GUIDE
  Entries R1–R8: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
  To start a proof, replace its `sorry` by `by` and put the tactics on indented lines below.
-/
import Mathlib.Logic.Relation

namespace M363

-- BEGIN SPEC
/-- `w` and `s` say which action each thread does next.
Waiter `w`: 0 check the flag, 1 go to sleep, 2 asleep, 3 done.
Signaler `s`: 0 set the flag, 1 wake the waiter, 2 done. -/
structure St where
  w : Fin 4
  s : Fin 3
  flag : Bool

/-- Both threads are at their first action and the flag is false. -/
def init : St := { w := 0, s := 0, flag := false }

/-- One atomic action, from the state `s`. The hypothesis `h` says when it is possible. -/
inductive Step (s : St) : St → Prop
  /-- The waiter reads the flag: true → done, false → it will go to sleep. -/
  | check (h : s.w = 0) : Step s { s with w := if s.flag then 3 else 1 }
  /-- The waiter falls asleep. It does not look at the flag again. -/
  | sleep (h : s.w = 1) : Step s { s with w := 2 }
  /-- The signaler sets the flag. -/
  | setFlag (h : s.s = 0) : Step s { s with s := 1, flag := true }
  /-- The signaler wakes the waiter if it is asleep. Otherwise the wakeup has no effect. -/
  | wake (h : s.s = 1) : Step s { s with w := if s.w = 2 then 3 else s.w, s := 2 }
-- END SPEC

/- SKELETON · lost_wakeup
  1. On paper: find a run from `init` to a state with `w = 2`, `s = 2` and `flag = true`. Each of the four
     actions happens once; the order is the puzzle. Write down the state after each action.
  2. Give the final state as the witness. Three of the four parts are then `rfl`:  R1
     Checkpoint: `Relation.ReflTransGen Step init { w := 2, s := 2, flag := true }`
  3. One line per action of your run. Prove its `h` by `rfl`, and name the state after it, or the goals
     become unreadable:                                                            R2, R3, R4
     Checkpoint, after each line: `Relation.ReflTransGen Step … { w := 2, s := 2, flag := true }`, where the
     state you wrote stands in place of `…`.
  4. The run has arrived:                                                          R5
-/
-- BEGIN SPEC
theorem lost_wakeup :
    ∃ t, Relation.ReflTransGen Step init t ∧ t.w = 2 ∧ t.s = 2 ∧ t.flag = true :=
-- END SPEC
  by
    refine ⟨{ w := 2, s := 2, flag := true }, ?_, rfl, rfl, rfl⟩
    refine .head (b := { w := 1, s := 0, flag := false }) (.check rfl) ?_
    refine .head (b := { w := 1, s := 1, flag := true }) (.setFlag rfl) ?_
    -- WHY: the waiter is still at 1, not asleep, so this wakeup does nothing.
    refine .head (b := { w := 1, s := 2, flag := true }) (.wake rfl) ?_
    refine .head (b := { w := 2, s := 2, flag := true }) (.sleep rfl) ?_
    exact .refl

/- SKELETON · lost_wakeup_stuck
  1. Introduce `u` and the run `h`. Look at its start: no step, or a first step:    R6
     Checkpoint: two goals. In the first, `u` and `t` have become one state. The second has a first step
     `hc : Step t c` and still the goal `u = t`.
  2. No step at all:                                                               rfl
  3. Which action was the first step `hc`?                                         R7
     Checkpoint: four goals, one per action, each with that action's condition on `t.w` or `t.s`.
  4. Find what is wrong in each of the four, and close them all with one tactic:   R8
-/
-- BEGIN SPEC
theorem lost_wakeup_stuck (t : St) (hw : t.w = 2) (hs : t.s = 2) :
    ∀ u, Relation.ReflTransGen Step t u → u = t :=
-- END SPEC
  by
    intro u h
    rcases h.cases_head with rfl | ⟨c, hc, _⟩
    · rfl
    · cases hc <;> simp_all

end M363

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `lost_wakeup`: a wakeup does nothing if the waiter is not asleep yet. So where must `wake` fall, relative
    to the waiter's two actions? `lost_wakeup_stuck`: you need no induction. Ask only what the first step
    could be (R6, R7).
H2. The order is `check`, `setFlag`, `wake`, `sleep`: the waiter decides on a flag that is out of date by the
    time it sleeps. Give the witness (R1), then four times R2 with R3 and R4, then R5. In `lost_wakeup_stuck`,
    every action needs `t.w` to be 0 or 1, or `t.s` to be 0 or 1. That contradicts `hw` or `hs` (R8).
H3. `lost_wakeup`: `refine ⟨{ w := 2, s := 2, flag := true }, ?_, rfl, rfl, rfl⟩`, and the first action is
    `refine .head (b := { w := 1, s := 0, flag := false }) (.check rfl) ?_`.
    `lost_wakeup_stuck`: `intro u h`, then `rcases h.cases_head with rfl | ⟨c, hc, _⟩`; the second goal closes
    by `cases hc <;> simp_all`.
-/
