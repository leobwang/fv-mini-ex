/- E136 | Happens-before through a message | 2-3 min | event model, happens-before, structure, inductive relation, constructors, named hypothesis, Relation.TransGen, Relation.TransGen.head, Relation.TransGen.single, simp, mathlib
GOAL
  The event model of the distributed-systems topic. `Ev n := Fin n × ℕ`: event `(p, k)` is the `k`-th
  event of process `p`. An execution `X : Exec n` says which events receive messages
  (`X.src f = some e`: event `f` receives the message sent at event `e`; `none`: `f` receives nothing)
  and carries a time stamp `X.time` that grows along each process (`time_local`) and along each message
  (`time_msg`). `Step X e f` holds when `f` is the next event after `e` on the same process (`loc`) or `f`
  receives `e`'s message (`msg`, with premise `h`). Happens-before `HB X` is a chain of one or more steps
  (`Relation.TransGen`). In the 2-process execution `X₁`, event `(0, 0)` sends one message, received at
  `(1, 1)`. Prove `HB X₁ (0, 0) (1, 2)` (send, receive, then a local step) and `HB X₁ (0, 0) (0, 2)`.
  Two sittings are possible: finish the first theorem (it crosses processes by a message), then come back
  for the second, the same construction inside one process.

GUIDE
  Entries R1–R6: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E136

-- BEGIN SPEC
-- Event `(p, k)` is the `k`-th event of process `p`; every process has infinitely many events.
abbrev Ev (n : ℕ) := Fin n × ℕ

-- An execution: `src f = some e` when event `f` receives the message sent at event `e` (`none` for
-- local and send events), and a time stamp that increases along each process and each message.
structure Exec (n : ℕ) where
  src : Ev n → Option (Ev n)
  time : Ev n → ℕ
  time_local : ∀ p k, time (p, k) < time (p, k + 1)
  time_msg : ∀ e f, src f = some e → time e < time f

-- One step of happens-before: the next event on the same process, or the receive of a message.
inductive Step {n : ℕ} (X : Exec n) : Ev n → Ev n → Prop
  | loc (p : Fin n) (k : ℕ) : Step X (p, k) (p, k + 1)
  | msg (e f : Ev n) (h : X.src f = some e) : Step X e f

-- Happens-before: a chain of one or more steps.
def HB {n : ℕ} (X : Exec n) : Ev n → Ev n → Prop := Relation.TransGen (Step X)
-- END SPEC

-- BEGIN SPEC
-- Two processes. Event (0, 0) sends one message, received at event (1, 1); the time stamp of an
-- event is its local index.
def X₁ : Exec 2 where
  src e := if e = (1, 1) then some (0, 0) else none
  time e := e.2
  time_local := by simp
  time_msg := by grind
-- END SPEC

/- SKELETON · happens_before_through_a_message
  1. `HB X₁` is a name for `Relation.TransGen (Step X₁)`: unfold it                          R1
  2. Split off the FIRST step of the chain, the message (0, 0) → (1, 1). The goal does not
     mention (1, 1), so name it                                                              R3
     Checkpoint: two goals, `Step X₁ (0, 0) (1, 1)` and
     `Relation.TransGen (Step X₁) (1, 1) (1, 2)`.
  3. First goal: a message step. What is left is its premise `h`, a fact about `X₁.src`;
     evaluate it                                                                             R5 → R6
     Checkpoint (after R5): `X₁.src (1, 1) = some (0, 0)`.
  4. Second goal: a chain of one step, the local step (1, 1) → (1, 2) on process 1           R2 → R4
-/
-- BEGIN SPEC
theorem happens_before_through_a_message : HB X₁ (0, 0) (1, 2) :=
-- END SPEC
  by
    unfold HB
    apply Relation.TransGen.head (b := (1, 1))
    · apply Step.msg
      simp [X₁]
    · apply Relation.TransGen.single
      exact Step.loc 1 1

/- SKELETON · happens_before_along_a_process
  1. Unfold `HB`                                                                             R1
  2. Split off the first step, the local step (0, 0) → (0, 1), and prove it                  R3, R4
     Checkpoint (before R4): `Step X₁ (0, 0) (0, 1)` and
     `Relation.TransGen (Step X₁) (0, 1) (0, 2)`.
  3. One step is left, the local step (0, 1) → (0, 2)                                        R2 → R4
-/
-- BEGIN SPEC
theorem happens_before_along_a_process : HB X₁ (0, 0) (0, 2) :=
-- END SPEC
  by
    unfold HB
    apply Relation.TransGen.head (b := (0, 1))
    · exact Step.loc 0 0
    · apply Relation.TransGen.single
      exact Step.loc 0 1

end E136

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `HB X₁ e f` is a chain of steps (R1). The chain to `(1, 2)` is the message `(0, 0) → (1, 1)`
    followed by the local step `(1, 1) → (1, 2)`. Build it from its first step (R3).
H2. `Relation.TransGen.head` takes the first step and the rest of the chain; `.single` makes a chain
    of one step (R2, R3). A local step is `Step.loc p k` (R4). For a message step, `apply Step.msg`
    leaves its premise `X₁.src (1, 1) = some (0, 0)`, which `simp [X₁]` proves (R5, R6).
H3. `unfold HB`, `apply Relation.TransGen.head (b := (1, 1))`, then `· apply Step.msg; simp [X₁]` and
    `· apply Relation.TransGen.single; exact Step.loc 1 1`. The second theorem is the same with
    `b := (0, 1)`, `Step.loc 0 0` and `Step.loc 0 1`.
-/
