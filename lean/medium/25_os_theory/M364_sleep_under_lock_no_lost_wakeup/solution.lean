/- M364 | Sleeping under the lock never loses the wakeup | 15-20 min | operating systems, concurrency, condition variable, lost wakeup, deterministic step function, Relation.ReflTransGen, inductive invariant, invariant strengthening, split, grind, mathlib
GOAL
  A waiter thread `W` sleeps until a signaler thread `S` has set `flag`. A lock protects the flag; at most
  one thread holds it. `W` checks the flag while it holds the lock. If the flag is unset, `W` waits: one
  atomic action releases the lock and puts `W` to sleep. `S` takes the lock, sets the flag, signals (wakes `W`
  if it is asleep) and releases. A lost wakeup would be a waiter that is asleep after the only signal was sent.
  Each thread has a program counter (pc), the number of its next action. In a state `s` of the system (small
  `s`; the thread is capital `S`), `s.w` is the pc of `W`, `s.s` is the pc of `S`, and `s.sleeping` says whether
  `W` is asleep. `S` signals at pc 2, so `s.s ≤ 2` means that the signal is still to come. Prove that in every
  reachable state `s` a sleeping waiter (`s.w = 3` and `s.sleeping = true`) has `s.s ≤ 2`. Prove also that the
  case is real: a state is reachable in which `W` sleeps and `S` is just about to signal.
  Model: one action per step, by either thread, in any order. `next` lists the actions; each is atomic. A
  blocked thread's step changes nothing. Left out: spurious wakeups, several waiters or signals, and whether
  the waiter does wake up in the end (that depends on the scheduler).

GUIDE
  Entries R1–R12: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Logic.Relation

namespace M364

-- BEGIN SPEC
/-- The two threads: the waiter `W` and the signaler `S`. -/
inductive Th | W | S
  deriving DecidableEq

/-- The shared state: both program counters, the flag, whether `W` is asleep, and who holds the lock. -/
structure St where
  w : Nat
  s : Nat
  flag : Bool
  sleeping : Bool
  lock : Option Th

/-- Both threads are at their first action, the flag is unset, nobody sleeps, the lock is free. -/
def init : St := { w := 0, s := 0, flag := false, sleeping := false, lock := none }

/-- One action of thread `th`. If the thread is blocked or done, the state stays the same. -/
def next (th : Th) (s : St) : St :=
  match th with
  | .W => match s.w with
    -- 0: acquire the lock
    | 0 => if s.lock = none then { s with w := 1, lock := some .W } else s
    -- 1: check the flag; if it is set go to 4, else go to 2
    | 1 => if s.flag = true then { s with w := 4 } else { s with w := 2 }
    -- 2: wait, that is, release the lock and fall asleep in one action
    | 2 => { s with w := 3, lock := none, sleeping := true }
    -- 3: asleep; once woken, take the lock again when it is free, and go back to the check
    | 3 => if s.sleeping = false ∧ s.lock = none then { s with w := 1, lock := some .W } else s
    -- 4: release the lock; 5: done
    | 4 => { s with w := 5, lock := none }
    | _ => s
  | .S => match s.s with
    -- 0: acquire the lock
    | 0 => if s.lock = none then { s with s := 1, lock := some .S } else s
    -- 1: set the flag
    | 1 => { s with s := 2, flag := true }
    -- 2: signal
    | 2 => { s with s := 3, sleeping := false }
    -- 3: release the lock; 4: done
    | 3 => { s with s := 4, lock := none }
    | _ => s

/-- One step of the system: some thread takes one action. -/
def Step (s t : St) : Prop := ∃ th, t = next th s
-- END SPEC

/- SKELETON · Inv   (milestone: the invariant, for you to find)
  The property we want is true in every reachable state, but it is not inductive: one step from a state that
  has it can lead to a state that lacks it. Such a state is not reachable; the property alone does not say
  so. `Inv` adds what does. The first clause is given. Replace the `sorry` by more clauses, joined by `∧`:
  1. one clause per thread: at which program counters does it hold the lock?
  2. what the signaler's program counter says about `flag`
  3. what is still missing. Let Lean tell you: do step 4 of `inv_next` below.
-/
-- MILESTONE (optional: change or delete; inv_next uses Inv)
def Inv (s : St) : Prop :=
  (s.w = 3 ∧ s.sleeping = true → s.s ≤ 2) ∧
  (s.w = 1 ∨ s.w = 2 ∨ s.w = 4 → s.lock = some .W) ∧
  (s.s = 1 ∨ s.s = 2 ∨ s.s = 3 → s.lock = some .S) ∧
  (2 ≤ s.s → s.flag = true) ∧
  -- WHY: at 2, `W` has seen an unset flag and still holds the lock, so `S` cannot have started.
  (s.w = 2 → s.s = 0)

/- SKELETON · inv_next   (milestone: one action of either thread keeps `Inv`)
  1. One goal per thread, then replace `next` by its actions:                       R1, R2
  2. One goal per program counter:                                                  R3
     Checkpoint: 11 goals, 6 for `W` and 5 for `S`. The third one is
       `heq✝ : s.w = 2 ⊢ Inv { w := 3, s := s.s, flag := s.flag, sleeping := true, lock := none }`
  3. Try to close every goal with one tactic, and keep those that it cannot close:  R4, R5
  4. While a goal is left, `Inv` is too weak. Read the goal: `heq✝` says which action it is, and the state
     after `⊢ Inv` is the result. Ask what must be true BEFORE this action, and add that to `Inv`.
     Checkpoint: with the given clause alone (delete `∧` and `sorry`), only the goal shown in step 2 is left.
     A new clause can open other goals, because it has to be preserved too. Go on until none is left.
-/
-- MILESTONE (optional: change or delete)
theorem inv_next (th : Th) (s : St) (h : Inv s) : Inv (next th s) := by
  cases th <;> simp only [next] <;> split <;> grind [Inv]

/- SKELETON · no_lost_wakeup
  Replace the `sorry` after `-- END SPEC` by `by` and an indented tactic block.
  1. State the stronger fact first, with `have`:   hi : Inv s
     Prove it by induction on the run `h`:                                          R6
     Checkpoint: two goals. `refl`: `⊢ Inv init`. `tail`: `hs : Step b✝ c✝, ih : Inv b✝ ⊢ Inv c✝`.
  2. `refl` is a computation:                                                       R8
  3. `tail`: name the thread that moved, and replace the new state by `next th b✝`: R7
     Checkpoint: `ih : Inv b✝, th : Th ⊢ Inv (next th b✝)`. This is `inv_next`.
  4. The claim is the first clause of `hi`:                                         R9
-/
-- BEGIN SPEC
theorem no_lost_wakeup (s : St) (h : Relation.ReflTransGen Step init s) :
    s.w = 3 ∧ s.sleeping = true → s.s ≤ 2 :=
-- END SPEC
  by
    -- WHY: induction on the claim itself gets stuck at `W`'s program counter 2, so prove `Inv` instead.
    have hi : Inv s := by
      induction h with
      | refl => simp [Inv, init]
      | tail _ hs ih =>
        obtain ⟨th, rfl⟩ := hs
        exact inv_next th _ ih
    exact hi.1

/- SKELETON · sleep_reachable
  No invariant here: give a schedule, that is, which thread moves at each step.
  1. On paper: which thread moves when, from `init` until `W` sleeps and `S` is at program counter 2? Write
     the final state as a literal `⟨w, s, flag, sleeping, lock⟩`; its three properties are computations:  R10
     Checkpoint: one goal is left, `⊢ Relation.ReflTransGen Step init { w := 3, s := 2, … }`.
  2. One line per step, naming the thread that moves:                                                     R11
     Checkpoint, after a first step of `W`:
       `⊢ Relation.ReflTransGen Step (next Th.W init) { w := 3, s := 2, … }`
  3. When all the steps are made, the two states are the same by computation:                             R12
-/
-- BEGIN SPEC
theorem sleep_reachable :
    ∃ s, Relation.ReflTransGen Step init s ∧ s.w = 3 ∧ s.sleeping = true ∧ s.s = 2 :=
-- END SPEC
  by
    refine ⟨⟨3, 2, true, true, some .S⟩, ?_, rfl, rfl, rfl⟩
    refine .head ⟨.W, rfl⟩ ?_
    refine .head ⟨.W, rfl⟩ ?_
    refine .head ⟨.W, rfl⟩ ?_
    refine .head ⟨.S, rfl⟩ ?_
    refine .head ⟨.S, rfl⟩ ?_
    exact .refl

end M364

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The dangerous moment is program counter 2 of `W`: it has seen an unset flag and is about to sleep. Why can
    `S` not set the flag and signal right then? Because `W` still holds the lock. `Inv` has to say this.
H2. Four more clauses are enough: `W` holds the lock at 1, 2 and 4; `S` holds it at 1, 2 and 3; from 2 on, `S`
    has set the flag; and while `W` is at 2, `S` has not started. Use R1, R2, R3 and `try` (R5) to see which
    goals your version leaves open. The induction (R6, R7) then needs only `inv_next`. For `sleep_reachable`,
    `W` moves until it sleeps, then `S` moves twice (R11).
H3. The clause about program counter 2 is `(s.w = 2 → s.s = 0)`, the one about `W` and the lock is
    `(s.w = 1 ∨ s.w = 2 ∨ s.w = 4 → s.lock = some .W)`; the other two have the same shape. Then
    `cases th <;> simp only [next] <;> split <;> grind [Inv]` proves `inv_next`.
    The final state of the schedule is `⟨3, 2, true, true, some .S⟩`.
-/
