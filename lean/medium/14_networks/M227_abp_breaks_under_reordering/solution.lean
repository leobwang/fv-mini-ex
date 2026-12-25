/- M227 | The alternating-bit protocol fails over a reordering channel | 10-15 min | networks, protocol, alternating-bit protocol, reordering channel, counterexample trace, inductive step relation, Relation.ReflTransGen, Relation.ReflTransGen.head, List.erase, List.IsPrefix, decide, mathlib
GOAL
  The alternating-bit protocol numbers its packets with ONE bit, which flips from each element to the
  next. That is enough when packets arrive in the order they were sent. Here the channel may deliver
  them in any order. For the input `[0, 1, 2]`, prove that the protocol then fails in two ways:
  · some run makes the receiver's output `s.out` wrong: it is not a prefix of the input
    (`¬ s.out <+: [0, 1, 2]`, where `l₁ <+: l₂` means that `l₂` is `l₁` followed by some list);
  · some run makes the sender count more elements as acknowledged (`s.i`) than were delivered.

GUIDE
  Entries R1–R8: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M227

/- MODEL: the alternating-bit protocol, one sender, one receiver.
  · BAG CHANNEL: `dch` holds the data packets in transit and `ach` the acks in transit. Receiving takes
    ANY element out of the list, so packets can overtake each other: that is reordering. The loss
    actions remove any element. Each copy is received at most once: the channel never duplicates or
    corrupts a packet. The sender itself may send the same packet several times.
  · `Step input s t`: one action takes state `s` to state `t`, in any order (time is not modelled).
    `send`   the sender (re)transmits element `i` with its bit `sb`, if there is one. `input[i]?` is
             `some m` when the element at position `i` is `m`, and `none` past the end.
    `recv`   the receiver takes a packet `(b, m)`. If `b` is the bit it expects, it appends `m` and
             flips `rb`. It acknowledges `b` in both cases.
    `ack`    the sender takes an ack `b`. If `b` is its current bit, it moves on and flips `sb`.
    `loseD`, `loseA`   the channel drops a data packet or an ack.
  · `l.erase x` is `l` without the first copy of `x`. `!b` is the other bit.
  · `Relation.ReflTransGen (Step input) init s`: a run, zero or more actions, leads from `init` to `s`.
  · Neither endpoint crashes.
-/

-- BEGIN SPEC
structure St where
  i : ℕ                    -- sender: position of the element it is sending
  sb : Bool                -- sender: the bit it puts on that element
  rb : Bool                -- receiver: the bit it expects next
  out : List ℕ             -- receiver: the elements delivered so far, oldest first
  dch : List (Bool × ℕ)    -- channel: data packets (bit, element) in transit
  ach : List Bool          -- channel: acks in transit

def init : St := ⟨0, false, false, [], [], []⟩

inductive Step (input : List ℕ) (s : St) : St → Prop
  | send (m : ℕ) (h : input[s.i]? = some m) :
      Step input s { s with dch := (s.sb, m) :: s.dch }
  | recv (b : Bool) (m : ℕ) (h : (b, m) ∈ s.dch) :
      Step input s { s with
        rb := if b = s.rb then !s.rb else s.rb
        out := if b = s.rb then s.out ++ [m] else s.out
        dch := s.dch.erase (b, m)
        ach := b :: s.ach }
  | ack (b : Bool) (h : b ∈ s.ach) :
      Step input s { s with
        i := if b = s.sb then s.i + 1 else s.i
        sb := if b = s.sb then !s.sb else s.sb
        ach := s.ach.erase b }
  | loseD (p : Bool × ℕ) (h : p ∈ s.dch) : Step input s { s with dch := s.dch.erase p }
  | loseA (b : Bool) (h : b ∈ s.ach) : Step input s { s with ach := s.ach.erase b }
-- END SPEC

/- SKELETON · wrong_output
  1. On paper, find a run that ends with a wrong output. Use a table with one row per action and the
     columns `i sb rb out dch ach`. The shortest runs have 7 actions, and none of them loses a packet.
  2. In Lean, replace the `sorry` after `-- END SPEC` by `by` and indented tactics. Give the last row
     of your table as the final state `⟨i, sb, rb, out, dch, ach⟩` (you can correct it later):   R1
     checkpoint, two goals (`…` is your final state):
       ⊢ Relation.ReflTransGen (Step [0, 1, 2]) init …
       ⊢ ¬….out <+: [0, 1, 2]
  3. The run: one R3 per action except the last. The step is a constructor (R4), and its guard is a
     computation: R5 for `send`, R2 for the others. To see the state you are in, evaluate it (R7),
     or write it down yourself (R8). Use one of the two per action, not both.
     checkpoint, after the first `send` and R7:
       ⊢ Relation.ReflTransGen (Step [0, 1, 2])
           { i := 0, sb := false, rb := false, out := [], dch := [(false, 0)], ach := [] } …
  4. The last action:                                                                 R6 with R4
     If Lean rejects it, use R3 and R7 here too: the goal then shows the state you reached next to
     the final state you gave in step 2. Correct step 2; when the two states agree, close the goal
     with `exact .refl` (R6).
  5. The claim about the final output is a computation:                                     R2
-/
-- BEGIN SPEC
theorem wrong_output :
    ∃ s, Relation.ReflTransGen (Step [0, 1, 2]) init s ∧ ¬ s.out <+: [0, 1, 2] :=
-- END SPEC
  by
    refine ⟨⟨1, true, true, [0, 1, 0], [], [false, true]⟩, ?_, ?_⟩
    · refine .head (b := ⟨0, false, false, [], [(false, 0)], []⟩) (.send 0 rfl) ?_
      refine .head (b := ⟨0, false, false, [], [(false, 0), (false, 0)], []⟩) (.send 0 rfl) ?_
      refine .head (b := ⟨0, false, true, [0], [(false, 0)], [false]⟩) (.recv false 0 (by decide)) ?_
      refine .head (b := ⟨1, true, true, [0], [(false, 0)], []⟩) (.ack false (by decide)) ?_
      refine .head (b := ⟨1, true, true, [0], [(true, 1), (false, 0)], []⟩) (.send 1 rfl) ?_
      refine .head (b := ⟨1, true, false, [0, 1], [(false, 0)], [true]⟩) (.recv true 1 (by decide)) ?_
      -- WHY: the receiver expects `false` again, so it takes the old copy of element 0 for element 2.
      exact .single (.recv false 0 (by decide))
    · decide

/- SKELETON · sender_ahead
  The same five steps with another run. The output stays correct this time; the acks do the damage.
  1. On paper: the shortest runs have 9 actions, and again none of them loses a packet.
  2. The final state:                                                                       R1
     checkpoint, second goal   ⊢ ….out.length < ….i
  3. All actions except the last:                    R3 with R4 (its guard: R5, R2), then R7 or R8
  4. The last action:                                                                 R6 with R4
  5. The claim about the final state:                                                       R2
-/
-- BEGIN SPEC
theorem sender_ahead :
    ∃ s, Relation.ReflTransGen (Step [0, 1, 2]) init s ∧ s.out.length < s.i :=
-- END SPEC
  by
    refine ⟨⟨3, true, false, [0, 1], [], []⟩, ?_, ?_⟩
    · refine .head (b := ⟨0, false, false, [], [(false, 0)], []⟩) (.send 0 rfl) ?_
      refine .head (b := ⟨0, false, false, [], [(false, 0), (false, 0)], []⟩) (.send 0 rfl) ?_
      refine .head (b := ⟨0, false, true, [0], [(false, 0)], [false]⟩) (.recv false 0 (by decide)) ?_
      refine .head (b := ⟨0, false, true, [0], [], [false, false]⟩) (.recv false 0 (by decide)) ?_
      refine .head (b := ⟨1, true, true, [0], [], [false]⟩) (.ack false (by decide)) ?_
      refine .head (b := ⟨1, true, true, [0], [(true, 1)], [false]⟩) (.send 1 rfl) ?_
      refine .head (b := ⟨1, true, false, [0, 1], [], [true, false]⟩) (.recv true 1 (by decide)) ?_
      refine .head (b := ⟨2, false, false, [0, 1], [], [false]⟩) (.ack true (by decide)) ?_
      -- WHY: this ack is for element 0, but it carries the bit of element 2, which was never sent.
      exact .single (.ack false (by decide))
    · decide

end M227

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Elements 0 and 2 carry the same bit, `false`. So a late copy of packet `(false, 0)` looks like the
    packet for element 2, and a late ack `false` for element 0 looks like the ack for element 2. The
    sender may send a packet twice, which is how a second copy gets into the channel.
H2. `wrong_output`: send element 0 twice, deliver one copy and its ack. Send element 1 and deliver it.
    The receiver now expects `false` again: deliver the old copy. The output becomes `[0, 1, 0]`.
    `sender_ahead`: deliver BOTH copies of element 0, so that two acks `false` are in transit. Use one
    of them at once. Deliver element 1 and its ack, and then use the old one. The sender is at `i = 3`,
    and element 2 was never sent. Write each run as in W1 and W2.
H3. `wrong_output`: `refine ⟨⟨1, true, true, [0, 1, 0], [], [false, true]⟩, ?_, by decide⟩`, then
    `refine .head (.send 0 rfl) ?_`, and so on with `.send 0 rfl`, `.recv false 0 (by decide)`,
    `.ack false (by decide)`, `.send 1 rfl`, `.recv true 1 (by decide)`, and at the end
    `exact .single (.recv false 0 (by decide))`.
    `sender_ahead`: the final state is `⟨3, true, false, [0, 1], [], []⟩`, and the actions are send 0,
    send 0, recv 0, recv 0, ack false, send 1, recv 1, ack true, ack false.
-/
