/- M393 | STRIPS planning: plans run, and the delete relaxation over-approximates | 15-20 min | STRIPS, Finset, Option, List.foldlM, induction generalizing, split_ifs, decide, mathlib
GOAL
  A STRIPS planner describes the world by the finite set `s : Finset F` of the *fluents* (yes/no facts of type
  `F`) that are true now. An action `a : Act F` can run in `s` if its preconditions `a.pre` are all in `s`. It
  then removes `a.del` and adds `a.add`. `apply a s` is `some` new state, or `none` if `a` cannot run in `s`.
  `runPlan plan s` runs a list of actions in order and is `none` as soon as one cannot run. `relax a` is `a`
  with nothing to delete. `Solves plan s goal` says that `plan` runs from `s` and ends with all of `goal` true.
  Prove: (1) if a plan runs from `s`, its relaxed copy runs from every `s' ⊇ s` and reaches at least as much;
  (2) if no relaxed plan over the actions `acts` solves the task, then no real plan does, so a planner may
  give up there; (3) as a check of the model, three runs of a robot that starts at place A with an object:
  pick, move, place delivers the object to place B; move, then pick cannot run (`none`); the relaxed copy of
  move, then pick does run.

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M393

-- BEGIN SPEC
/-- A STRIPS action over fluents of type `F`. -/
structure Act (F : Type) where
  /-- What must be true before the action. -/
  pre : Finset F
  /-- What the action makes true. -/
  add : Finset F
  /-- What the action makes false. -/
  del : Finset F

/-- Run one action: `none` if a precondition is missing. -/
def apply {F : Type} [DecidableEq F] (a : Act F) (s : Finset F) : Option (Finset F) :=
  if a.pre ⊆ s then some ((s \ a.del) ∪ a.add) else none

/-- Run the actions of `plan` from left to right; `none` as soon as one cannot run. -/
def runPlan {F : Type} [DecidableEq F] (plan : List (Act F)) (s : Finset F) : Option (Finset F) :=
  plan.foldlM (fun s a => apply a s) s

/-- The delete relaxation of an action: it deletes nothing. -/
def relax {F : Type} (a : Act F) : Act F := { a with del := ∅ }

/-- `plan` runs from `s` and ends in a state where all of `goal` is true. -/
def Solves {F : Type} [DecidableEq F] (plan : List (Act F)) (s goal : Finset F) : Prop :=
  ∃ t, runPlan plan s = some t ∧ goal ⊆ t
-- END SPEC

/- SKELETON · relax_sound
  Idea: run both plans side by side. After each action the relaxed state still contains the real one.
  1. Induction on `plan`, for all `s` and `s'` at once:                               R1
  2. No actions left. Open `runPlan` in `h`. The run ends where it starts:           R2
       h : some s = some t
     So `t` is `s` (R3), and the relaxed run ends in `s'`:                           R4
  3. First action `a`, then `plan`. Open `runPlan` in `h`, split the run after `a`:  R5, R6
       hu : apply a s = some u
       hrest : List.foldlM (fun s a => apply a s) u plan = some t
  4. The relaxed action runs from `s'` and reaches at least `u`:                     have
       hstep : ∃ u', apply (relax a) s' = some u' ∧ u ⊆ u'
     a. Open the `if` in `hu`. Only the case where `a` can run is left:              unfold apply at hu, R7
          hpre : a.pre ⊆ s
          hu : some (s \ a.del ∪ a.add) = some u
     b. Replace `u` by that set:                                                     R3
     c. `relax a` has the same preconditions, and `s ⊆ s'`, so it runs:              R8, R9
          ⊢ s \ a.del ∪ a.add ⊆ s' \ (relax a).del ∪ (relax a).add
     d. It deletes nothing:                                                          R10
          ⊢ s \ a.del ∪ a.add ⊆ s' ∪ a.add
     e. Compare the two unions:                                                      R11 with R9
  5. Take `u'` out of `hstep` (`hu'`, `huu'`). In the goal, run the relaxed `a`:     obtain, R12 with `hu'`
       ⊢ ∃ t', List.foldlM (fun s a => apply a s) u' (List.map relax plan) = some t' ∧ t ⊆ t'
  6. That is `ih` for the states `u` and `u'`:                                       exact
-/
-- BEGIN SPEC
theorem relax_sound {F : Type} [DecidableEq F] (plan : List (Act F)) (s s' t : Finset F)
    (h : runPlan plan s = some t) (hs : s ⊆ s') :
    ∃ t', runPlan (plan.map relax) s' = some t' ∧ t ⊆ t' :=
-- END SPEC
  by
    induction plan generalizing s s' with
    | nil =>
      rw [runPlan, List.foldlM_nil, Option.pure_def] at h
      obtain rfl := Option.some.inj h
      exact ⟨s', rfl, hs⟩
    | cons a plan ih =>
      rw [runPlan, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, hrest⟩ := h
      have hstep : ∃ u', apply (relax a) s' = some u' ∧ u ⊆ u' := by
        unfold apply at hu
        split_ifs at hu with hpre
        obtain rfl := Option.some.inj hu
        refine ⟨_, if_pos (hpre.trans hs), ?_⟩
        simp only [relax, Finset.sdiff_empty]
        exact Finset.union_subset_union_left (Finset.sdiff_subset.trans hs)
      obtain ⟨u', hu', huu'⟩ := hstep
      rw [List.map_cons, runPlan, List.foldlM_cons, hu', Option.bind_eq_bind, Option.bind_some]
      exact ih u u' hrest huu'

/- SKELETON · no_plan_of_no_relaxed_plan
  1. Suppose a real plan solves the task. Take the assumption apart:                 R13
       ht : runPlan plan s = some t
       hg : goal ⊆ t
       ⊢ False
  2. Relax that plan with the first theorem, from the same state (`s ⊆ s`):          obtain, R9
       ht' : runPlan (List.map relax plan) s = some t'
       htt' : t ⊆ t'
  3. So the relaxed plan solves the task, which `hrel` forbids:                      exact, R9
-/
-- BEGIN SPEC
theorem no_plan_of_no_relaxed_plan {F : Type} [DecidableEq F] (acts : List (Act F)) (s goal : Finset F)
    (hrel : ∀ plan : List (Act F), (∀ a ∈ plan, a ∈ acts) → ¬ Solves (plan.map relax) s goal) :
    ∀ plan : List (Act F), (∀ a ∈ plan, a ∈ acts) → ¬ Solves plan s goal :=
-- END SPEC
  by
    rintro plan hacts ⟨t, ht, hg⟩
    obtain ⟨t', ht', htt'⟩ := relax_sound plan s s t ht Finset.Subset.rfl
    exact hrel plan hacts ⟨t', ht', hg.trans htt'⟩

-- BEGIN SPEC
/-- What can be true for a robot with one gripper and one object, at the places A and B. -/
inductive Fluent where
  | atA | atB | holding | handEmpty | objAtA | objAtB
  deriving DecidableEq

open Fluent

/-- Pick up the object at A. -/
def pick : Act Fluent where
  pre := {atA, handEmpty, objAtA}
  add := {holding}
  del := {handEmpty, objAtA}

/-- Drive from A to B. -/
def moveAB : Act Fluent where
  pre := {atA}
  add := {atB}
  del := {atA}

/-- Put the object down at B. -/
def place : Act Fluent where
  pre := {atB, holding}
  add := {objAtB, handEmpty}
  del := {holding}

/-- The robot and the object are at A, and the gripper is empty. -/
def start : Finset Fluent := {atA, handEmpty, objAtA}
-- END SPEC

/- SKELETON · gripper_runs
  1. On paper, write the state after each action, for the three runs. In the third run nothing is deleted.
     Why can `pick` run there, but not in the second run?
  2. Everything is concrete, so let Lean run the plans:                              R14
-/
-- BEGIN SPEC
theorem gripper_runs :
    runPlan [pick, moveAB, place] start = some {atB, handEmpty, objAtB} ∧
    runPlan [moveAB, pick] start = none ∧
    runPlan ([moveAB, pick].map relax) start = some {atA, atB, holding, handEmpty, objAtA} :=
-- END SPEC
  by decide

end M393

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compare the two runs action by action. If the relaxed state contains the real one before an action, it
    still does afterwards: the preconditions are still there, and the relaxed action removes nothing. For the
    second theorem, turn a real solution into a relaxed one.
H2. The induction must cover all pairs `s ⊆ s'` (R1), because both states change after the first action. In
    `h`, R5 and R6 give the state `u` between the first action and the rest. Prove `hstep` with R7, R3, R8,
    R10, R11. Then R12 brings the goal to `ih`. Second theorem: R13, then `relax_sound` with `s' = s`.
H3. Split: `rw [runPlan, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h`, then
    `obtain ⟨u, hu, hrest⟩ := h`. In `hstep`: `refine ⟨_, if_pos (hpre.trans hs), ?_⟩` and
    `exact Finset.union_subset_union_left (Finset.sdiff_subset.trans hs)`. Last line: `exact ih u u' hrest huu'`.
    Second theorem: `obtain ⟨t', ht', htt'⟩ := relax_sound plan s s t ht Finset.Subset.rfl`, then
    `exact hrel plan hacts ⟨t', ht', hg.trans htt'⟩`.
-/
