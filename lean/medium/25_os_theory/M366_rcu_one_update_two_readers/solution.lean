/- M366 | RCU: one update, two readers, one grace period | 15-20 min | operating systems, RCU, grace period, step relation, ReflTransGen induction, inductive invariant, counterexample trace, Function.update, Finset, mathlib
GOAL
  RCU (read-copy-update) lets readers use a shared object without a lock while a writer replaces it. A reader
  works inside a critical section: it enters, reads the shared pointer `gp`, uses the object it got (its
  reference), and leaves. The writer publishes a new object, that is, makes `gp` lead to it, and then wants to
  free the old one: give its memory back. First it must wait until every reader that was inside at the moment
  of publishing has left. This wait is the grace period. `Step s t` says that one action takes state `s` to
  state `t`; `Relation.ReflTransGen Step s t` says that zero or more actions do.
  Prove that a writer that skips the wait can free an object that a reader still uses. Then prove that with the
  wait this never happens: in no reachable state does a reader hold a reference to a freed object.
  Model: two readers, one update, and each constructor of `Step` is one atomic action; actions of the readers
  and the writer interleave in any order. Left out: memory barriers and reordering, nested critical sections,
  readers that are preempted, `call_rcu` (freeing later, by a callback), a second update.

GUIDE
  Entries R1–R11: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
  To start a proof, replace its `sorry` by `by` and put the tactics on indented lines below.
-/
import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Fintype.Basic

namespace M366

-- BEGIN SPEC
/-- The two objects: `old` is published at the start, `new` replaces it. -/
inductive Obj | old | new
  deriving DecidableEq

/-- A reader is outside its critical section, or inside it with the reference `ref` it has read so far.
`none` means that it is inside but has not read the shared pointer yet. -/
inductive Rd | idle | cs (ref : Option Obj)
  deriving DecidableEq

/-- `gp` is the shared pointer, `rd r` is reader `r`, `waitset` holds the readers that the writer still
waits for, and `freed` holds the objects whose memory has been given back. -/
structure St where
  gp : Obj
  rd : Fin 2 → Rd
  waitset : Finset (Fin 2)
  freed : Finset Obj

/-- The pointer leads to `old`, both readers are outside, nothing is waited for or freed. -/
def init : St := { gp := .old, rd := fun _ => .idle, waitset := ∅, freed := ∅ }

/-- The readers that are inside a critical section now. -/
def inCS (s : St) : Finset (Fin 2) := Finset.univ.filter (fun r => s.rd r ≠ .idle)

/-- One atomic action, from the state `s`. The hypothesis `h` says when it is possible. -/
inductive Step (s : St) : St → Prop
  /-- Reader `r` enters its critical section. It holds no reference yet. -/
  | lock (r : Fin 2) (h : s.rd r = .idle) : Step s { s with rd := Function.update s.rd r (.cs none) }
  /-- Reader `r` reads the shared pointer, and keeps the reference. -/
  | deref (r : Fin 2) (h : s.rd r ≠ .idle) :
      Step s { s with rd := Function.update s.rd r (.cs (some s.gp)) }
  /-- Reader `r` leaves. It drops its reference, and the writer no longer waits for it. -/
  | unlock (r : Fin 2) (h : s.rd r ≠ .idle) :
      Step s { s with rd := Function.update s.rd r .idle, waitset := s.waitset.erase r }
  /-- The writer makes the pointer lead to `new`, and starts to wait for the readers inside now. -/
  | publish (h : s.gp = .old) : Step s { s with gp := .new, waitset := inCS s }
  /-- The writer frees `old`, but only after `publish`, and when it waits for nobody. -/
  | free (h : s.gp = .new ∧ s.waitset = ∅) : Step s { s with freed := insert .old s.freed }

/-- The buggy writer: the same actions, but `old` may be freed at any time after `publish`. -/
inductive BugStep (s : St) : St → Prop
  | ok {t : St} (h : Step s t) : BugStep s t
  | free (h : s.gp = .new) : BugStep s { s with freed := insert .old s.freed }
-- END SPEC

/- SKELETON · early_free_breaks
  1. On paper: find a run of `BugStep` from `init` to a state where reader 0 has the reference `old` and `old`
     is freed. Four actions are enough. Write down the state after each one.
  2. Start with the run of zero steps:                    have h0 : Relation.ReflTransGen BugStep init init := .refl
  3. One `have` per action. Write the state after it in full, or the states soon fill the screen:  R1, R2, R3
     Checkpoint, after the first action:
       h1 : Relation.ReflTransGen BugStep init
         { gp := Obj.old, rd := Function.update init.rd 0 (Rd.cs none), waitset := ∅, freed := ∅ }
  4. The last run is the proof. Lean reads the final state off it:                 R4
-/
-- BEGIN SPEC
theorem early_free_breaks :
    ∃ t, Relation.ReflTransGen BugStep init t ∧ t.rd 0 = .cs (some .old) ∧ .old ∈ t.freed :=
-- END SPEC
  by
    have h0 : Relation.ReflTransGen BugStep init init := .refl
    have h1 : Relation.ReflTransGen BugStep init
        { gp := .old, rd := Function.update init.rd 0 (.cs none), waitset := ∅, freed := ∅ } :=
      h0.tail (.ok (.lock 0 rfl))
    have h2 : Relation.ReflTransGen BugStep init
        { gp := .old, rd := Function.update (Function.update init.rd 0 (.cs none)) 0 (.cs (some .old)),
          waitset := ∅, freed := ∅ } :=
      h1.tail (.ok (.deref 0 (by simp)))
    have h3 : Relation.ReflTransGen BugStep init
        { gp := .new, rd := Function.update (Function.update init.rd 0 (.cs none)) 0 (.cs (some .old)),
          waitset := {0}, freed := ∅ } :=
      h2.tail (.ok (.publish rfl))
    -- WHY: `waitset` is `{0}` here, so the correct `Step.free` is not possible; `BugStep.free` is.
    have h4 : Relation.ReflTransGen BugStep init
        { gp := .new, rd := Function.update (Function.update init.rd 0 (.cs none)) 0 (.cs (some .old)),
          waitset := {0}, freed := {.old} } :=
      h3.tail (.free rfl)
    exact ⟨_, h4, by simp, by simp⟩

/- SKELETON · grace_period_safe
  1. The claim alone is not kept by every action: `deref` can break it in a state that is never reached.
     So find an invariant `Inv`, a property of single states that is true at `init`, is kept by every action,
     and implies the claim. It has to say three things:
       - who protects a reader that holds `old` (the answer depends on whether `new` is published);
       - what must be true of the writer's fields once `old` is freed;
       - what is true of `new`.
     Write it as a conjunction in the milestone `Inv`.
  2. Milestone `inv_step`. Which action was it?                                    R5
     Checkpoint: five goals, one per action, each with `hI : Inv s` and that action's condition `h`.
     Close them all with one tactic:                                               R9
     If a goal is left, first check that `grind` got the name of every definition in it: `Inv`, and also `inCS`
     if the message mentions `inCS s`. A name that is missing says nothing about `Inv`.
     If it still fails, take it apart by hand (R6, R7, R8) and look at the state it describes. If that state
     is not reachable, `Inv` lacks a fact that excludes it. If it is reachable, `Inv` claims too much.
  3. In the theorem, first prove `hI : Inv s` by induction on the run:             R10
     Checkpoint: two goals, `Inv init` and `Inv c✝`; the second has `ih : Inv b✝`.
     `simp` with the two definitions computes the first; the second follows from `inv_step`.
  4. Back at the claim, use `Inv` for each of the two objects:                     R11, R9
     Checkpoint: `s.rd r = Rd.cs (some Obj.old) → Obj.old ∉ s.freed`, and the same with `Obj.new`.
-/
-- MILESTONE (optional: change or delete; inv_step uses Inv)
def Inv (s : St) : Prop :=
  (∀ r, s.rd r = .cs (some .old) → s.gp = .old ∨ r ∈ s.waitset) ∧
  -- WHY: without `s.waitset = ∅`, a reader that holds `old` could still be waited for after the free.
  (.old ∈ s.freed → s.gp = .new ∧ s.waitset = ∅) ∧
  .new ∉ s.freed

-- MILESTONE (optional: change or delete)
theorem inv_step {s t : St} (hI : Inv s) (hs : Step s t) : Inv t := by
  cases hs <;> grind [Inv, inCS]

-- BEGIN SPEC
theorem grace_period_safe {s : St} (h : Relation.ReflTransGen Step init s) (r : Fin 2) (o : Obj) :
    s.rd r = .cs (some o) → o ∉ s.freed :=
-- END SPEC
  by
    have hI : Inv s := by
      induction h with
      | refl => simp [Inv, init]
      | tail _ hs ih => exact inv_step ih hs
    cases o <;> grind [Inv]

end M366

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `early_free_breaks`: the reader must get its reference before the writer publishes. `grace_period_safe`:
    after `publish`, the only thing that keeps `old` from being freed is a nonempty `waitset`. So a reader that
    holds `old` must be in it.
H2. The run is `lock 0`, `deref 0`, `publish`, `free`; the first three go inside `.ok` (R2), and after `publish`
    the waitset is `{0}`. `Inv` has three clauses: a reader that holds `old` is in the waitset, unless `gp` is
    still `old`; if `old` is freed, then `gp` is `new` and the waitset is empty; `new` is not freed. Prove
    `inv_step` by R5 and R9, then the theorem by R10, R11 and R9.
H3. The second action is `h1.tail (.ok (.deref 0 (by simp)))`, and the end is `exact ⟨_, h4, by simp, by simp⟩`.
    The first clause of `Inv` is `∀ r, s.rd r = .cs (some .old) → s.gp = .old ∨ r ∈ s.waitset`.
    `inv_step`: `cases hs <;> grind [Inv, inCS]`. The theorem ends with `cases o <;> grind [Inv]`.
-/
