/- M333 | Credit-based flow control never overflows the receiver buffer | 15-20 min | credit flow control, inductive step relation, Relation.ReflTransGen, inductive invariant, induction, cases, structure update, omega, mathlib [R47]
GOAL
  A receiver buffer has `B` slots, each holding one flit (flow-control unit: a piece of a packet);
  `buf` counts its flits. Prove: one move can break `buf ≤ B`, but each state reachable from
  `init B` keeps the frozen credit sum `Inv B` (MODEL), so `buf ≤ B`; for `B > 0` a move is enabled.

GUIDE
  Entries R1–R12: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M333

/- MODEL: InfiniBand/PCIe link-level credit flow control, reduced to this subset.
  · One sender, one receiver, one virtual channel, one credit per buffer slot; a slot holds one
    flit (flow-control unit). The state `St` is four counters in ℕ: `credits` at the sender,
    flits on the data `wire`, flits in the receiver buffer `buf`, credits on the return wire `ret`.
  · Links: the data wire sender → receiver and the credit wire receiver → sender, reliable and
    ASYNCHRONOUS: a flit or a credit may wait on its wire for any number of moves, and the four
    moves interleave in any order. No crashes, no losses, no duplicates.
  · `send` SPENDS a credit and puts a flit on the wire. `arrive` ALWAYS ADDS the flit to the
    buffer, with no capacity check, so overflow is possible in the model. `drain` FREES a slot
    and puts its credit on the return wire. `creditReturn` GIVES that credit back to the sender.
  · `Step s s'` is one move. Any finite number of moves, starting from `init B = ⟨B, 0, 0, 0⟩`
    (every slot's credit at the sender): `Relation.ReflTransGen Step (init B) s` says `s` is
    reachable. `Inv B s` says the four counters sum to `B`.
  · The only freedom is the interleaving: which enabled move fires next.
-/

-- BEGIN SPEC
structure St where
  credits : ℕ
  wire : ℕ
  buf : ℕ
  ret : ℕ

inductive Step : St → St → Prop
  | send (s : St) (h : 0 < s.credits) :
      Step s { s with credits := s.credits - 1, wire := s.wire + 1 }
  | arrive (s : St) (h : 0 < s.wire) :
      Step s { s with wire := s.wire - 1, buf := s.buf + 1 }
  | drain (s : St) (h : 0 < s.buf) :
      Step s { s with buf := s.buf - 1, ret := s.ret + 1 }
  | creditReturn (s : St) (h : 0 < s.ret) :
      Step s { s with ret := s.ret - 1, credits := s.credits + 1 }

def init (B : ℕ) : St := ⟨B, 0, 0, 0⟩

-- The frozen inductive invariant: each of the B credits is in exactly one of four places.
def Inv (B : ℕ) (s : St) : Prop := s.credits + s.wire + s.buf + s.ret = B
-- END SPEC

/- SKELETON · buf_bound_not_inductive
  In this theorem and the three below, `:=` ends the spec and the hole is the `sorry` on the
  line after `-- END SPEC`: replace it with `by` and indented tactics. Without `by`, Lean reads
  the first tactic as a term: `intro h` gives "Unknown identifier `intro`".
  The bound breaks one move after a full buffer that still has a flit on the wire.
  1. Assume the bound is preserved:                                                     R1
     checkpoint   h : ∀ (B : ℕ) (s s' : St), s.buf ≤ B → Step s s' → s'.buf ≤ B ⊢ False
  2. Feed `h` a capacity, a state written as a literal `⟨credits, wire, buf, ret⟩`, `_` for
     the next state, a proof of the bound and an `arrive` move. Facts about the literal
     close with `(by decide)`:                                                         R4, R3
  3. The new hypothesis now says a number above the capacity is ≤ it: simplify it
     to False, which closes the goal:                                                  R5
-/
-- BEGIN SPEC
theorem buf_bound_not_inductive :
    ¬ ∀ (B : ℕ) (s s' : St), s.buf ≤ B → Step s s' → s'.buf ≤ B :=
-- END SPEC
  by
    intro h
    -- WHY: a full buffer (`buf = B = 1`) with a flit still on the wire: `arrive` accepts it.
    have h1 := h 1 ⟨0, 1, 1, 0⟩ _ (by decide) (Step.arrive _ (by decide))
    simp at h1

/- SKELETON · inv_reachable
  1. Induction on the reachability proof `h` (not on `s`): one goal per rule of
     `ReflTransGen`, `refl` (zero moves) and `tail` (a run, then one last move):          R6
     checkpoint   ⊢ Inv B (init B)                        (case refl: close it by rfl)
  2. In `tail`, unfold `Inv` in the induction hypothesis and in the goal:                R7
  3. One goal per move of the last step:                                                 R8
  4. Each goal adds and subtracts 1 on fields of a structure literal. Evaluate the
     fields, then close the arithmetic; the move's `0 < …` hypothesis makes the
     subtraction exact:                                                              R2, R9
     checkpoint   ⊢ b✝.credits - 1 + (b✝.wire + 1) + b✝.buf + b✝.ret = B     (case send)
-/
-- BEGIN SPEC
theorem inv_reachable (B : ℕ) (s : St) (h : Relation.ReflTransGen Step (init B) s) :
    Inv B s :=
-- END SPEC
  by
    induction h with
    | refl => rfl
    | tail _ hstep ih =>
      unfold Inv at ih ⊢
      -- WHY: `simp only` first: omega sees `{ credits := …, … }.buf` as an unknown, not `b✝.buf + 1`.
      cases hstep <;> simp only <;> omega

/- SKELETON · buf_le_of_reachable
  1. The invariant at `s`, from the theorem above:                            have hi := …
  2. Unfold it in `hi`:                                                                  R7
     checkpoint   hi : s.credits + s.wire + s.buf + s.ret = B ⊢ s.buf ≤ B
  3. Close the arithmetic:                                                               R9
-/
-- BEGIN SPEC
theorem buf_le_of_reachable (B : ℕ) (s : St) (h : Relation.ReflTransGen Step (init B) s) :
    s.buf ≤ B :=
-- END SPEC
  by
    have hi := inv_reachable B s h
    unfold Inv at hi
    omega

/- SKELETON · no_deadlock
  1. The invariant at `s`, unfolded, as in the theorem above:                    have, R7
  2. For each counter in turn, ask whether it is positive. If it is, its move is
     enabled: give that move as the witness, with `_` for the next state:          R10, R11
     checkpoint   hr : ¬0 < s.ret ⊢ ∃ s', Step s s'          (all four counters are 0)
  3. Now `hi`, `hB` and the four negations contradict each other. The goal is not
     arithmetic, and `omega` closes it anyway:                                           R12
-/
-- BEGIN SPEC
theorem no_deadlock (B : ℕ) (s : St) (hB : 0 < B) (h : Relation.ReflTransGen Step (init B) s) :
    ∃ s', Step s s' :=
-- END SPEC
  by
    have hi := inv_reachable B s h
    unfold Inv at hi
    by_cases hc : 0 < s.credits
    · exact ⟨_, Step.send s hc⟩
    by_cases hw : 0 < s.wire
    · exact ⟨_, Step.arrive s hw⟩
    by_cases hb : 0 < s.buf
    · exact ⟨_, Step.drain s hb⟩
    by_cases hr : 0 < s.ret
    · exact ⟨_, Step.creditReturn s hr⟩
    -- WHY: all four counters are 0 but sum to B > 0; omega turns the goal into False first.
    omega

end M333

/- ───────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1: what does `arrive` do to a buffer that is already full? Look for a state with
    `buf = B` and a flit on the wire (W1 in the guide). Part 2: induct on `h`, the proof that `s`
    is reachable (R6), not on `s`. Parts 3–4 need no new induction: they rest on Part 2.
H2. Part 1: `B = 1` and the state `⟨0, 1, 1, 0⟩`, fed to `h` with an `arrive` move (R4, R3).
    Part 2: the base is `rfl`; in `tail`, unfold `Inv` (R7) and split on the last move (R8).
    `omega` sees `{ credits := …, … }.buf` as an unknown, so evaluate the fields first (R2).
    Parts 3–4: start from `inv_reachable` with `have` and unfold it. Part 4: ask of each counter
    whether it is positive (R10).
H3. Part 1: `have h1 := h 1 ⟨0, 1, 1, 0⟩ _ (by decide) (Step.arrive _ (by decide))`, then
    `simp at h1`. Part 2: `induction h with | refl => rfl | tail _ hstep ih => ?_`, then
    `unfold Inv at ih ⊢` and `cases hstep <;> simp only <;> omega`. Part 3:
    `have hi := inv_reachable B s h`, `unfold Inv at hi`, `omega`. Part 4: after the same two
    lines, `by_cases hc : 0 < s.credits`, `· exact ⟨_, Step.send s hc⟩`, the same for `wire`,
    `buf` and `ret` with their moves, then `omega` (R12).
-/
