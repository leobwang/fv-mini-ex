/- M368 | Priority inheritance stops the medium thread | 15-20 min | operating systems, scheduling, priority inversion, priority inheritance, mutex, step relation, Relation.ReflTransGen, inductive invariant, grind, mathlib
GOAL
  Three threads share one CPU, and at every moment the scheduler gives it to a runnable thread of highest
  priority. `L` (low) and `H` (high) also share a mutex, a lock that one thread at a time can hold; `M`
  (medium) only computes, forever. The base priority of thread `t` is a number `p t`, with `p L < p M < p H`.
  When `H` wants the mutex while `L` holds it, `H` is blocked: it cannot run until `L` releases the mutex.
  Priority inversion is the bug that `M`, although less urgent than `H`, keeps the CPU from `L`, so that `H`
  waits for `M`. Priority inheritance is the cure: while `H` is blocked, the holder of the mutex counts with
  the priority of `H`. Prove:
  (1) with and without inheritance, a state is reachable in which `H` is blocked and `M` has arrived;
  (2) without inheritance (`Policy.base`), the scheduler picks only `M` in such a state, and no run leaves it;
  (3) with inheritance (`Policy.inherit`), in every reachable state in which `H` is blocked it picks only `L`.
  Model: a step is one arrival or one action of the picked thread (`act` lists the actions); each is atomic. A
  thread can lose the CPU after any action. Left out: several mutexes, chains of blocked threads, equal
  priorities, and how long `H` waits.

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
  To start a proof, replace its `sorry` by `by` and put the tactics on indented lines below.
-/
import Mathlib.Logic.Relation

namespace M368

-- BEGIN SPEC
/-- The three threads: `L`ow, `M`edium and `H`igh priority. -/
inductive Th | L | M | H
  deriving DecidableEq

/-- The shared state. `l` and `h` number the next action of `L` and `H` (listed at `act`); `H` is blocked
when `h = 2`. `m` says whether `M` has arrived. `lock` is the thread that holds the mutex, if any. -/
structure St where
  l : Nat
  m : Bool
  h : Nat
  lock : Option Th

/-- `L` is at its first action, `M` and `H` have not arrived, the mutex is free. -/
def init : St := { l := 0, m := false, h := 0, lock := none }

/-- The thread could use the CPU: it has arrived, is not blocked and is not done. -/
def Runnable (s : St) (t : Th) : Prop :=
  match t with
  | .L => s.l ≠ 3
  | .M => s.m = true
  | .H => s.h = 1 ∨ s.h = 3 ∨ s.h = 4

/-- One action of thread `t`, when it gets the CPU. -/
def act (t : Th) (s : St) : St :=
  match t with
  | .L => match s.l with
    -- 0: acquire the mutex (stay here if it is taken)
    | 0 => if s.lock = none then { s with l := 1, lock := some .L } else s
    -- 1: critical section
    | 1 => { s with l := 2 }
    -- 2: release the mutex; if `H` is blocked, it wakes up and will try again; 3: done
    | 2 => { s with l := 3, h := if s.h = 2 then 1 else s.h, lock := none }
    | _ => s
  -- `M` computes forever and never touches the mutex
  | .M => s
  | .H => match s.h with
    -- 0: not arrived; 1: acquire the mutex, or become blocked if it is taken; 2: blocked
    | 1 => if s.lock = none then { s with h := 3, lock := some .H } else { s with h := 2 }
    -- 3: critical section
    | 3 => { s with h := 4 }
    -- 4: release the mutex; 5: done
    | 4 => { s with h := 5, lock := none }
    | _ => s

/-- The two ways to compute a thread's effective priority. -/
inductive Policy | base | inherit

/-- The effective priority of `t`. `p t` is its base priority. With `inherit`, the thread that holds the
mutex while `H` is blocked counts with the priority of `H`, if that is higher than its own. -/
def prio (p : Th → Nat) (pol : Policy) (s : St) (t : Th) : Nat :=
  match pol with
  | .base => p t
  | .inherit => if s.lock = some t ∧ s.h = 2 then max (p t) (p .H) else p t

/-- The scheduler may give the CPU to `t`: `t` is runnable, and no runnable thread has a higher priority. -/
def Picks (p : Th → Nat) (pol : Policy) (s : St) (t : Th) : Prop :=
  Runnable s t ∧ ∀ u, Runnable s u → prio p pol s u ≤ prio p pol s t

/-- One step: `M` or `H` arrives, or the picked thread does one action. -/
inductive Step (p : Th → Nat) (pol : Policy) (s : St) : St → Prop
  | arriveM (h : s.m = false) : Step p pol s { s with m := true }
  | arriveH (h : s.h = 0) : Step p pol s { s with h := 1 }
  | run (t : Th) (h : Picks p pol s t) : Step p pol s (act t s)

/-- The invariant: what the program counters say about the mutex. -/
def Inv (s : St) : Prop :=
  (s.h = 2 → s.lock = some .L) ∧
  (s.l = 1 ∨ s.l = 2 ↔ s.lock = some .L) ∧
  (s.h = 3 ∨ s.h = 4 ↔ s.lock = some .H) ∧
  (s.lock = none ∨ s.lock = some .L ∨ s.lock = some .H)
-- END SPEC

/- SKELETON · blocked_reachable
  1. On paper: find a run from `init` to a state with `h = 2` and `m = true`. Four steps are enough. Which
     thread must run before `H` arrives? If `M` arrives too early, that thread never gets the CPU.
  2. Give the final state as the witness; two of the three parts are then `rfl`:                 R1
  3. One line per step. Name the state after it. An arrival has a condition that `rfl` proves; a `run` step
     leaves a second goal, "the scheduler picks this thread":                                    R2, R3
     Checkpoint, after a first step in which `L` runs: `⊢ Picks p pol init Th.L`, and the rest of the run.
  4. Close each `Picks` goal in one line: name what `grind` unfolds, and let it try each thread:  R5, R6
     Where priorities have to be compared, `pol` must be known too: first one case per policy.   R4
  5. The run has arrived:                                                                        R7
-/
-- BEGIN SPEC
theorem blocked_reachable (p : Th → Nat) (hLM : p .L < p .M) (hMH : p .M < p .H) (pol : Policy) :
    ∃ s, Relation.ReflTransGen (Step p pol) init s ∧ s.h = 2 ∧ s.m = true :=
-- END SPEC
  by
    refine ⟨{ l := 1, m := true, h := 2, lock := some .L }, ?_, rfl, rfl⟩
    -- WHY: `L` must run before `M` arrives; afterwards `L` is never picked, so it could not take the mutex.
    refine .head (b := { l := 1, m := false, h := 0, lock := some .L }) (.run .L ?_) ?_
    · cases pol <;> grind [Picks, Runnable, prio, init, cases Th]
    refine .head (b := { l := 1, m := true, h := 0, lock := some .L }) (.arriveM rfl) ?_
    refine .head (b := { l := 1, m := true, h := 1, lock := some .L }) (.arriveH rfl) ?_
    refine .head (b := { l := 1, m := true, h := 2, lock := some .L }) (.run .H ?_) ?_
    · cases pol <;> grind [Picks, Runnable, prio, cases Th]
    exact .refl

/- SKELETON · base_stuck
  1. Prove the first half as a fact `hp`, because the second half needs it:   have hp : ∀ t, … ↔ …
  2. `hp`, left to right: `hr : Runnable s t` and `hmax`, "no runnable thread is higher than `t`":  R8, R9
     Use `hmax` on one well-chosen thread. Then look at each `t`:                                R10, R4, R5
     Checkpoint, for `t = L`: `hr : Runnable s Th.L ⊢ Th.L = Th.M`, and what you got from `hmax` is false.
     Right to left: `t` is `M`; then a `Picks` goal, as in `blocked_reachable`:                  R9, R6
  3. The second half, by induction on the run `h`:                                               R11
     Checkpoint: two goals. `refl`: `⊢ s = s`. `tail`: `hs : Step p Policy.base b✝ c✝, ih : b✝ = s ⊢ c✝ = s`.
  4. `tail`: ask which step `hs` was:                                                            R12
     Checkpoint: three goals. In both arrivals, the condition contradicts what you know. In `run t h` the
     step does happen: `hp` says which thread `t` is; what does its action do? One tactic for all:   R5
-/
-- BEGIN SPEC
theorem base_stuck (p : Th → Nat) (hLM : p .L < p .M) (s : St) (hh : s.h = 2) (hm : s.m = true) :
    (∀ t, Picks p .base s t ↔ t = .M) ∧
      ∀ u, Relation.ReflTransGen (Step p .base) s u → u = s :=
-- END SPEC
  by
    have hp : ∀ t, Picks p .base s t ↔ t = .M := by
      intro t
      constructor
      · rintro ⟨hr, hmax⟩
        have hM := hmax .M hm
        cases t <;> grind [Runnable, prio]
      · rintro rfl
        grind [Picks, Runnable, prio, cases Th]
    refine ⟨hp, ?_⟩
    intro u h
    induction h with
    | refl => rfl
    | tail _ hs ih => cases hs <;> grind [act]

/- SKELETON · inv_act   (milestone: one action of any thread keeps `Inv`)
  One goal per thread, `act` replaced by its actions, and one tactic for all the goals:          R4, R13, R5
  Checkpoint: before the last tactic there are three goals; the one for `M` is `h : Inv s ⊢ Inv s`.
-/
-- MILESTONE (optional: change or delete)
theorem inv_act (t : Th) (s : St) (h : Inv s) : Inv (act t s) := by
  cases t <;> simp only [act] <;> grind [Inv]

/- SKELETON · inherit_picks_L
  1. Before `intro`, prove `hi : Inv s` with `have`, by induction on the run `h`:                 R11
     Checkpoint: `refl`: `⊢ Inv init`. `tail`: `hs : Step p Policy.inherit b✝ c✝, ih : Inv b✝ ⊢ Inv c✝`.
     `refl` is a computation:                                                                    R14
     `tail`: which step was it? An arrival keeps `Inv`; for an action, use `inv_act`:            R12, R5
  2. Introduce `hh : s.h = 2` and `t`. Two clauses of `Inv` tell you who holds the mutex, and that the
     holder is runnable:                                                                         R15
  3. The equivalence, as in `base_stuck`. With which thread do you compare `t` this time?        R8, R9, R10
     Finish as there:                                                                            R4, R5, R6
-/
-- BEGIN SPEC
theorem inherit_picks_L (p : Th → Nat) (hMH : p .M < p .H) (s : St)
    (h : Relation.ReflTransGen (Step p .inherit) init s) :
    s.h = 2 → ∀ t, Picks p .inherit s t ↔ t = .L :=
-- END SPEC
  by
    -- WHY: prove `Inv` before `intro hh`; otherwise `s.h = 2` enters the induction and `ih` needs it.
    have hi : Inv s := by
      induction h with
      | refl => simp [Inv, init]
      | tail _ hs ih => cases hs <;> grind [Inv, inv_act]
    intro hh t
    have hl := hi.1 hh
    have hr := hi.2.1.2 hl
    constructor
    · rintro ⟨ht, hmax⟩
      have hL := hmax .L (by grind [Runnable])
      cases t <;> grind [Runnable, prio]
    · rintro rfl
      grind [Picks, Runnable, prio, cases Th]

end M368

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) `L` must hold the mutex before anyone else arrives. (2) `M` is runnable, so whoever is picked has at
    least the priority of `M`. (3) While `H` is blocked, `L` holds the mutex and counts with the priority of
    `H`, which is above that of `M`; `H` itself is not runnable.
H2. (1) The run: `L` acquires, `M` arrives, `H` arrives, `H` tries to acquire. (2) R10 with `M`, whose runnable
    proof is `hm`. The run of length zero is `rfl`; every last step is an impossible arrival or an action of
    `M`, which changes nothing. (3) `Inv` first. Then clause 1 gives `s.lock = some .L`, clause 2 gives
    `s.l = 1 ∨ s.l = 2`. R10 with `L`.
H3. (1) Witness `{ l := 1, m := true, h := 2, lock := some .L }`; the last step is
    `refine .head (b := { l := 1, m := true, h := 2, lock := some .L }) (.run .H ?_) ?_`, and its `Picks` goal
    is closed by `cases pol <;> grind [Picks, Runnable, prio, cases Th]`.
    (2) `have hM := hmax .M hm`, then `cases t <;> grind [Runnable, prio]`. In the induction, `tail`:
    `cases hs <;> grind [act]`; it uses `hp`, `hh`, `hm` and `ih` from the context.
    (3) `have hl := hi.1 hh`, `have hr := hi.2.1.2 hl`, and `have hL := hmax .L (by grind [Runnable])`.
-/
