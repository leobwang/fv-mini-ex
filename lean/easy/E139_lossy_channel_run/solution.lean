/- E139 | A run through a lossy channel | 2-3 min | networks, lossy channel, retransmission, transition system, structure update, inductive relation, Relation.ReflTransGen, Relation.ReflTransGen.head, Relation.ReflTransGen.single, Relation.ReflTransGen.tail, mathlib
GOAL
  A sender transmits one message `m : ℕ` to a receiver through a channel that holds at most one packet.
  In a state `s : St`, `s.ch` is the channel (`none` = empty, `some x` = packet `x` is in transit) and
  `s.out` is the list of everything the receiver has output, oldest first. `Step m s s'` says that one
  action leads from `s` to `s'`: send a copy of `m`, lose what is in transit, or receive it.
  `Relation.ReflTransGen (Step m) s s'` says that a run, zero or more steps, leads from `s` to `s'`.
  Prove that some run from the start state `init` delivers `m`, and that every state `s` can go on: whatever
  was lost before, some run from `s` makes the receiver output one more copy of `m`. This says that delivery
  stays possible, not that it must happen: a run may lose every packet.

GUIDE
  Entries R1–R5: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E139

-- BEGIN SPEC
-- `ch`: the packet in transit, if any. `out`: what the receiver has output, oldest first.
structure St where
  ch : Option ℕ
  out : List ℕ

def init : St := { ch := none, out := [] }

-- `Step m s s'`: one action leads from `s` to `s'`, when the sender's message is `m`.
inductive Step (m : ℕ) (s : St) : St → Prop
  | send : Step m s { s with ch := some m }     -- (re)send `m`; it replaces a packet still in transit
  | lose : Step m s { s with ch := none }       -- the channel drops what it holds
  | recv (x : ℕ) (h : s.ch = some x) : Step m s { ch := none, out := s.out ++ [x] }
-- END SPEC

/- SKELETON · receiver_gets
  1. On paper, list the actions that lead from `init` to the final state.
  2. Take the first action                                                                   R1 with R3
     Checkpoint: the run in the goal now starts at `{ ch := some m, out := init.out }`.
  3. One action is left, so the rest of the run is a single step                             R2
     Checkpoint: `Step m { ch := some m, out := init.out } { ch := none, out := [m] }`.
  4. Prove that step; its guard holds by computation                                         R4
-/
-- BEGIN SPEC
theorem receiver_gets (m : ℕ) :
    Relation.ReflTransGen (Step m) init { ch := none, out := [m] } :=
-- END SPEC
  by
    refine .head .send ?_
    refine .single ?_
    exact .recv m rfl

/- SKELETON · resend_delivers
  `s` is any state: you do not know what is in transit. The same two actions work, sent from `s`. This time
  build the run from its end.
  1. State the run that is only the send, and prove it                                       have, R2 with R3
       h1 : Relation.ReflTransGen (Step m) s { ch := some m, out := s.out }
  2. Extend `h1` by the receive; the result is the goal                                      R5 with R4
-/
-- BEGIN SPEC
theorem resend_delivers (m : ℕ) (s : St) :
    Relation.ReflTransGen (Step m) s { ch := none, out := s.out ++ [m] } :=
-- END SPEC
  by
    have h1 : Relation.ReflTransGen (Step m) s { ch := some m, out := s.out } := .single .send
    exact h1.tail (.recv m rfl)

end E139

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. You choose what the channel does, so choose a run without a loss. Two actions are enough, in both
    theorems. The second theorem only differs in the state they start from: an arbitrary `s`, not `init`.
H2. `receiver_gets`: `Relation.ReflTransGen.head` (R1) takes the send, `Relation.ReflTransGen.single` (R2)
    leaves the receive. `resend_delivers`: the send alone is a run (R2); make it longer with
    `Relation.ReflTransGen.tail` (R5). The constructor `.recv` takes the packet and a proof that it is in transit (R4).
H3. `receiver_gets`: `refine .head .send ?_`, then `refine .single ?_`, then `exact .recv m rfl`.
    `resend_delivers`: `have h1 : … := .single .send`, then `h1.tail` with the same `.recv m rfl`.
-/
