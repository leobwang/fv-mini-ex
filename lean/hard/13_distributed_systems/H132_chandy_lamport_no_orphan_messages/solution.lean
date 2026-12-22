/- H132 | Chandy-Lamport snapshots are consistent | 1-1.5 h | distributed, Chandy-Lamport snapshot, FIFO channels, protocol, state machine, Relation.ReflTransGen, finding an inductive invariant, induction, cases, by_cases, lists, append, Function.update, grind, mathlib
GOAL
  `n` processes (`Fin n`) send each other messages. `s.ch p q : List Msg` is the channel from `p` to
  `q`: what `p` has sent and `q` has not received yet, oldest first. Channels are reliable and FIFO
  (first in, first out). A *snapshot* records every process, each at its own moment: `s.recd p = true`
  says that `p` has recorded. Any process may start one. A process that records sends a *marker* on
  each of its outgoing channels, before anything else, and a process that has not recorded does so when
  its first marker arrives. That is the Chandy-Lamport algorithm.
  Every data message carries a flag `late`: it was sent after its sender recorded. `s.orphan` turns
  true when a late message is received by a process that has not recorded yet. Then the snapshot would
  show a message as received and not as sent, for example money that arrived but never left: a state
  no real run passes through. `late` and `orphan` are *ghosts*: the algorithm never reads them.
  `Next s s'` is one step, and `Reachable s` says that finitely many steps lead to `s` from a state
  satisfying `Init` (empty channels, nobody has recorded). Prove in every reachable state:
  (1) `s.orphan = false`: the snapshot is consistent;
  (2) if some process has recorded and no marker is in a channel, then every process has recorded:
      the snapshot is complete once its markers are gone.
  You also find the inductive invariant `Inv` that makes the induction over runs work.

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H132

-- BEGIN SPEC
-- A message: application data, or a marker of the snapshot algorithm.
-- `late` is a ghost: the sender had already recorded when it sent this message.
inductive Msg
  | data (late : Bool)
  | marker
  deriving DecidableEq

-- `ch p q`: the reliable FIFO channel from `p` to `q`. Sending appends at the end, receiving takes the head.
-- `recd p`: process `p` has recorded its state. `orphan`: a ghost, see `recvData`.
structure St (n : ℕ) where
  ch : Fin n → Fin n → List Msg
  recd : Fin n → Bool
  orphan : Bool

-- Initially all channels are empty and nobody has recorded.
def Init {n : ℕ} (s : St n) : Prop :=
  (∀ p q, s.ch p q = []) ∧ (∀ p, s.recd p = false) ∧ s.orphan = false

-- The channels `ch` with the one from `p` to `q` replaced by `l`.
def setCh {n : ℕ} (ch : Fin n → Fin n → List Msg) (p q : Fin n) (l : List Msg) :
    Fin n → Fin n → List Msg :=
  fun a b => if a = p ∧ b = q then l else ch a b

-- Process `p` records, and in the same step sends a marker to every other process.
def record {n : ℕ} (s : St n) (p : Fin n) : St n :=
  { s with
    recd := Function.update s.recd p true
    ch := fun a b => if a = p ∧ b ≠ p then s.ch a b ++ [Msg.marker] else s.ch a b }

-- `Next s s'`: one atomic step leads from `s` to `s'`. `h` and `hq` are the step's guards.
-- `{ s with f := x }` is the state `s` with field `f` replaced by `x`.
inductive Next {n : ℕ} (s : St n) : St n → Prop
  -- `p` sends data to another process `q`. The message is late if `p` has recorded.
  | send (p q : Fin n) (h : p ≠ q) :
      Next s { s with ch := setCh s.ch p q (s.ch p q ++ [Msg.data (s.recd p)]) }
  -- `p` starts a snapshot on its own. Several processes may do this.
  | initiate (p : Fin n) (h : s.recd p = false) :
      Next s (record s p)
  -- `q` receives data from `p`. It is an orphan if it is late and `q` has not recorded.
  | recvData (p q : Fin n) (late : Bool) (rest : List Msg) (h : s.ch p q = Msg.data late :: rest) :
      Next s { s with
        ch := setCh s.ch p q rest
        orphan := s.orphan || (late && !s.recd q) }
  -- `q` receives its first marker, from `p`: it takes the marker off the channel, and records.
  | recvFirstMarker (p q : Fin n) (rest : List Msg) (h : s.ch p q = Msg.marker :: rest)
      (hq : s.recd q = false) :
      Next s (record { s with ch := setCh s.ch p q rest } q)
  -- `q` receives a marker from `p` after it has recorded: it only takes the marker off the channel.
  | recvLaterMarker (p q : Fin n) (rest : List Msg) (h : s.ch p q = Msg.marker :: rest)
      (hq : s.recd q = true) :
      Next s { s with ch := setCh s.ch p q rest }

-- Some run of zero or more steps leads from an initial state to `s`.
def Reachable {n : ℕ} (s : St n) : Prop := ∃ s₀, Init s₀ ∧ Relation.ReflTransGen Next s₀ s
-- END SPEC

/- SKELETON · Inv   (milestone 1: the inductive invariant; replace `sorry` by a conjunction `… ∧ …`)
  It must hold at the start, survive each of the five steps, and imply both theorems. Theorem (1)
  alone does not survive `recvData`: it says nothing about the messages still in the channels (W1
  shows the same problem on the guide's toy). Three conjuncts with these roles work (other choices
  work too):
    a. the ghost flag: theorem (1) itself;
    b. a channel out of a process that has NOT recorded: which messages can be in it;
    c. a channel from a process that HAS recorded to one that has NOT: what must still be in it, and
       which messages can be in front of that.
  Draw one channel, and write down its contents before and after its sender records. Role c is about a
  position in a list: say it with `∃ xs ys, … = xs ++ … :: ys` (R9).
-/
-- MILESTONE (optional: change or delete)
def Inv {n : ℕ} (s : St n) : Prop :=
  s.orphan = false ∧
  (∀ p q, s.recd p = false → ∀ m ∈ s.ch p q, m = Msg.data false) ∧
  -- WHY: "no late message on its way to an unrecorded `q`" is false. It may wait behind the marker.
  (∀ p q, s.recd p = true → s.recd q = false →
    ∃ xs ys, s.ch p q = xs ++ Msg.marker :: ys ∧ ∀ m ∈ xs, m = Msg.data false)

/- SKELETON · inv_init   (milestone 2: `Inv` holds at the start)
  1. Split `h₀` into its three facts                                                         R1
  2. Simplify with `Inv` and all three                                                       R3
-/
-- MILESTONE (optional: change or delete)
theorem inv_init {n : ℕ} (s : St n) (h₀ : Init s) : Inv s := by
  obtain ⟨hc, hr, ho⟩ := h₀
  simp [Inv, hc, hr, ho]

/- SKELETON · inv_step   (milestone 3: every step keeps `Inv`)
  1. Take `hi` apart: one fact per conjunct                                                  R1
  2. One goal per step of the protocol                                                       R4
     Checkpoint: five goals. For example `initiate p h`: `Inv (record s p)`, and
     `recvFirstMarker p q rest h hq`:
     `Inv (record { ch := setCh s.ch p q rest, recd := s.recd, orphan := s.orphan } q)`
  3. In each of them: one goal per conjunct, fix a channel `a b`, and compute what the new
     state holds there                                                                       R5, intro, R6
     Checkpoint: in `initiate`, the channel from `a` to `b` reads
     `if a = p ∧ b ≠ p then s.ch a b ++ [Msg.marker] else s.ch a b`, and `recd a` reads
     `if a = p then true else s.recd a`.
     Role b, and the steps `send` and `recvLaterMarker`, need no more than that:              R8
  4. `initiate`, role c: is `a` the process that records?                                    R7
       yes: split the new channel at its last message; role b of the old state does the rest R9, R8
       no: nothing between `a` and `b` changed                                               R8
  5. `recvData`: before you split into conjuncts, prove that no orphan arrives               have
       hlate : s.recd q = false → late = false
     Has the sender `p` recorded?                                                            R12
       no: role b, at the message that arrives                                               R11, R8
       yes: role c for `p` and `q`. Rewrite with `h`: one list is now written in two ways.
            Is `xs` empty? Compare the first messages                                 rw [h], R10, R11, R8
     Checkpoint (`xs` not empty): `he : Msg.data late :: rest = x :: xs ++ …`
     Role a follows from `hlate` (R8). Role c: take the old split, `cases` on `xs`            R10, R8
  6. `recvFirstMarker`: first prove `hp : s.recd p = true`. A marker came from `p`, so role b
     rules out the other case. Then finish as in step 4, with `q` as the process that records R12, R11, R8
-/
-- MILESTONE (optional: change or delete)
theorem inv_step {n : ℕ} (s s' : St n) (hi : Inv s) (hstep : Next s s') : Inv s' := by
  obtain ⟨ho, hf, hm⟩ := hi
  cases hstep with
  | send p q h =>
    refine ⟨ho, ?_, ?_⟩ <;> intro a b <;> simp only [setCh] <;> grind
  | initiate p h =>
    refine ⟨ho, ?_, ?_⟩ <;> intro a b <;> simp only [record, Function.update_apply]
    · grind
    · intro ha hb
      by_cases hap : a = p
      · subst hap
        -- WHY: the marker goes behind everything `a` sent before it recorded.
        exact ⟨s.ch a b, [], by grind, hf a b h⟩
      · grind
  | recvData p q late rest h =>
    have hlate : s.recd q = false → late = false := by
      intro hq
      cases hp : s.recd p with
      | false =>
        have hx := hf p q hp (Msg.data late) (by simp [h])
        grind
      | true =>
        obtain ⟨xs, ys, he, hx⟩ := hm p q hp hq
        rw [h] at he
        cases xs with
        | nil => grind
        | cons x xs =>
          have hl := hx x (by simp)
          grind
    refine ⟨?_, ?_, ?_⟩
    · grind
    · intro a b
      simp only [setCh]
      grind
    · intro a b ha hb
      obtain ⟨xs, ys, he, hx⟩ := hm a b ha hb
      simp only [setCh]
      cases xs <;> grind
  | recvFirstMarker p q rest h hq =>
    have hp : s.recd p = true := by
      cases hp : s.recd p with
      | true => rfl
      | false =>
        have hx := hf p q hp Msg.marker (by simp [h])
        grind
    refine ⟨ho, ?_, ?_⟩ <;> intro a b <;> simp only [record, setCh, Function.update_apply]
    · grind
    · intro ha hb
      by_cases haq : a = q
      · subst haq
        exact ⟨s.ch a b, [], by grind, hf a b hq⟩
      · grind
  | recvLaterMarker p q rest h hq =>
    refine ⟨ho, ?_, ?_⟩ <;> intro a b <;> simp only [setCh] <;> grind

/- SKELETON · inv_of_reachable   (milestone 4: `Inv` holds in every reachable state)
  1. Take `hs` apart: the initial state `s₀`, `h₀ : Init s₀`, and the run `hr`                R1
  2. Induct on the run                                                                       R2
     Checkpoint: two goals. `refl`: `Inv s₀`. `tail`: from `hstep : Next b✝ c✝` and
     `ih : Inv b✝`, prove `Inv c✝`.
  3. `refl` is milestone 2, and `tail` is milestone 3                                        exact
-/
-- MILESTONE (optional: change or delete)
theorem inv_of_reachable {n : ℕ} (s : St n) (hs : Reachable s) : Inv s := by
  obtain ⟨s₀, h₀, hr⟩ := hs
  induction hr with
  | refl => exact inv_init s₀ h₀
  | tail _ hstep ih => exact inv_step _ _ ih hstep

/- SKELETON · no_orphan
  No induction here: use `inv_of_reachable`, and take role a out of it                       R1
-/
-- BEGIN SPEC
theorem no_orphan {n : ℕ} (s : St n) (hs : Reachable s) : s.orphan = false :=
-- END SPEC
  by
    obtain ⟨ho, _, _⟩ := inv_of_reachable s hs
    exact ho

/- SKELETON · snapshot_complete
  No induction here either.
  1. Role c, from `inv_of_reachable`                                                         R1
  2. Has `q` recorded? If yes, the goal is `true = true`                                     R12
     Checkpoint: the other case has `hq : s.recd q = false` and the goal `false = true`.
  3. Role c for `p` and `q`: there is a marker in the channel from `p` to `q`                 R1
       hmem : Msg.marker ∈ s.ch p q
  4. That contradicts `hd p q`                                                               R13
-/
-- BEGIN SPEC
theorem snapshot_complete {n : ℕ} (s : St n) (hs : Reachable s)
    (hd : ∀ p q, Msg.marker ∉ s.ch p q) (p : Fin n) (hp : s.recd p = true) (q : Fin n) :
    s.recd q = true :=
-- END SPEC
  by
    obtain ⟨_, _, hm⟩ := inv_of_reachable s hs
    cases hq : s.recd q with
    | true => rfl
    | false =>
      obtain ⟨xs, ys, he, _⟩ := hm p q hp hq
      have hmem : Msg.marker ∈ s.ch p q := by simp [he]
      exact absurd hmem (hd p q)

end H132

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Follow one channel from `p` to `q`. Until `p` records, it holds only messages that are not late.
    When `p` records, a marker goes behind all of them, and every late message comes after the marker.
    So when the first late message arrives, `q` has already taken the marker, and has recorded.
    `Inv` must say this about the messages in the channel, not about the moment of arrival.
H2. Role c: if `q` has not recorded, it has taken no marker from `p`, so the marker is still there.
    Look at each step's guard. The hard moments (R-numbers in the SKELETON):
      `recvData`: the head of the channel is `Msg.data late`. By role c the channel also starts with
        something that is not late, or with the marker. Both descriptions are of the same list (R10).
      `initiate`: the channel from the new recorder is its old contents `++ [Msg.marker]`. This is a
        split with nothing behind the marker (R9), and role b describes what is in front.
      `recvFirstMarker`: `p` must have recorded, or its channel would hold no marker. The rest is
        `initiate` for `q`.
    If `grind` fails, compute the new state first (R6), and give it the member of the list that
    matters (R11).
H3. Role b as a formula (role c uses the same words for the messages in `xs`):
      `∀ p q, s.recd p = false → ∀ m ∈ s.ch p q, m = Msg.data false`
    Role c starts `∀ p q, s.recd p = true → s.recd q = false → ∃ xs ys, s.ch p q = xs ++ Msg.marker :: ys ∧ …`.
    With `hf` for role b of the old state, `initiate` with `a = p` ends with
      `exact ⟨s.ch a b, [], by grind, hf a b h⟩`
    and in `recvData` the case of an unrecorded sender ends with
      `have hx := hf p q hp (Msg.data late) (by simp [h])`, then `grind`.
-/
