/- M221 | Two-phase commit is atomic | 15-20 min | distributed, two-phase commit, protocol, state machine, message set, Relation.ReflTransGen, finding an inductive invariant, induction, cases, rcases, Function.update, grind, mathlib [R43]
GOAL
  Three databases ("participants", `Fin 3 = {0, 1, 2}`) must all commit one transaction or all abort it.
  In two-phase commit each votes yes or no. A coordinator then commits only if everybody voted yes, and
  may abort at any time before it decides. A participant that voted no may abort without waiting.
  `Reachable s`: some run of the protocol leads to the state `s`. `Decided s v`: in `s`, the coordinator
  or some participant has decided `v` (`true` is commit, `false` is abort). Prove for every reachable `s`:
  (1) atomicity: any two decisions are equal, so no database commits what another one aborts;
  (2) if anyone has decided commit, every participant voted yes.
  You also find the inductive invariant `Inv`: true at the start, kept by every step, and implying both.
  Model: the network is the set of all messages ever sent, and each may be read late, many times or never
  (delay, duplication, loss). A crashed participant takes no more steps. The coordinator never crashes, so
  a coordinator that forgets its decision and restarts is not covered. Its timeout is an abort.

GUIDE
  Entries R1–R10: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M221

-- BEGIN SPEC
-- A message: participant `p` votes `v`, or the coordinator announces its decision `v`.
inductive Msg
  | vote (p : Fin 3) (v : Bool)
  | decision (v : Bool)
  deriving DecidableEq

-- `vote p`, `dec p`: the vote and the decision of participant `p`. `coord`: the coordinator's decision.
-- `net`: every message ever sent. Nothing is removed, and a message may be read many times or never.
structure St where
  vote : Fin 3 → Option Bool
  coord : Option Bool
  dec : Fin 3 → Option Bool
  net : Finset Msg

-- Initially nobody has voted or decided, and no message was sent.
def Init (s : St) : Prop :=
  (∀ p, s.vote p = none) ∧ s.coord = none ∧ (∀ p, s.dec p = none) ∧ s.net = ∅

-- `Next s s'`: one atomic step leads from `s` to `s'`. `h`, `hm` and `hv` are the step's guards.
-- `{ s with f := x }` is the state `s` with field `f` replaced by `x`.
inductive Next (s : St) : St → Prop
  -- Participant `p` votes once, and sends its vote.
  | vote (p : Fin 3) (v : Bool) (h : s.vote p = none) :
      Next s { s with
        vote := Function.update s.vote p (some v)
        net := insert (Msg.vote p v) s.net }
  -- The coordinator has received a yes vote from everybody: it commits, and sends the decision.
  -- One guard for the three receives is enough: a vote received earlier is still in `net`.
  | commit (h : s.coord = none) (hm : ∀ p, Msg.vote p true ∈ s.net) :
      Next s { s with coord := some true, net := insert (Msg.decision true) s.net }
  -- An undecided coordinator aborts (a no vote arrived, or it timed out), and sends the decision.
  | abort (h : s.coord = none) :
      Next s { s with coord := some false, net := insert (Msg.decision false) s.net }
  -- An undecided participant receives the coordinator's decision, and adopts it.
  | learn (p : Fin 3) (v : Bool) (h : s.dec p = none) (hm : Msg.decision v ∈ s.net) :
      Next s { s with dec := Function.update s.dec p (some v) }
  -- An undecided participant that voted no aborts without waiting for the coordinator.
  | giveUp (p : Fin 3) (h : s.dec p = none) (hv : s.vote p = some false) :
      Next s { s with dec := Function.update s.dec p (some false) }

-- Some run of zero or more steps leads from an initial state to `s`.
def Reachable (s : St) : Prop := ∃ s₀, Init s₀ ∧ Relation.ReflTransGen Next s₀ s

-- The coordinator or some participant has decided `v`.
def Decided (s : St) (v : Bool) : Prop := s.coord = some v ∨ ∃ p, s.dec p = some v
-- END SPEC

/- SKELETON · Inv   (milestone 1: the inductive invariant; replace `sorry` by a conjunction `… ∧ …`)
  It must hold at the start, survive each of the five steps, and imply both theorems. Theorems (1)
  and (2) alone do not survive a step: they say nothing about the messages (W1 shows the same
  problem on the guide's toy). Four conjuncts with these roles work (other choices work too):
    a. a vote message in the net: what it tells you about its sender;
    b. a decision message in the net: what it tells you about the coordinator;
    c. the coordinator, once it has committed: what is then true of the votes;
    d. a participant that has decided `v`: the two ways it can have come to `v`.
  Read each step of `Next` and ask what its guard must tell you about the rest of the state.
-/
-- MILESTONE (optional: change or delete; inv_of_reachable uses Inv)
def Inv (s : St) : Prop :=
  (∀ p v, Msg.vote p v ∈ s.net → s.vote p = some v) ∧
  (∀ v, Msg.decision v ∈ s.net → s.coord = some v) ∧
  (s.coord = some true → ∀ p, s.vote p = some true) ∧
  -- WHY: a no voter aborts without the coordinator, so `s.dec p = s.coord` alone is false.
  (∀ p v, s.dec p = some v → s.coord = some v ∨ (v = false ∧ s.vote p = some false))

/- SKELETON · inv_of_reachable   (milestone 2: `Inv` holds in every reachable state)
  1. Take `hs` apart: the initial state `s₀`, `h₀ : Init s₀`, and the run `hr`                R1
  2. Induct on the run                                                                       R2
     Checkpoint: two goals. `refl`: `Inv s₀`. `tail`: from `hstep : Next b✝ c✝` and
     `ih : Inv b✝`, prove `Inv c✝`.
  3. `refl`: split `h₀` into its four facts, and simplify with all of them                    R1, R3
  4. `tail`: one goal per step of the protocol                                               R4
     Checkpoint: five goals. For example `commit`:
     `Inv { vote := b✝.vote, coord := some true, dec := b✝.dec, net := insert (Msg.decision true) b✝.net }`
  5. Close each of the five from `ih` and the guards                                          R5
     If one fails and your `Inv` has separate parts for `true` and `false`, split on the
     Boolean first                                                                           R10
     If one still fails, `Inv` is probably too weak. Split the new `Inv` into its conjuncts and
     keep only the goals that fail: they name the step and the conjunct. Then read the goal. R6, R7, R8
-/
-- MILESTONE (optional: change or delete)
theorem inv_of_reachable (s : St) (hs : Reachable s) : Inv s := by
  obtain ⟨s₀, h₀, hr⟩ := hs
  induction hr with
  | refl =>
    obtain ⟨hv, hc, hd, hn⟩ := h₀
    simp [Inv, hv, hc, hd, hn]
  | tail _ hstep ih =>
    cases hstep <;> grind [Inv]

/- SKELETON · decisions_agree
  No induction here: use `inv_of_reachable`.
  1. `hinv : Inv s`, from milestone 2                                                        have
  2. Who decided `a`, and who decided `b`? The coordinator or a participant, each time        R9 twice
     Checkpoint: four goals `a = b`. In the last one, two participants decided:
     `hp : s.dec p = some a`, `hq : s.dec q = some b`.
  3. Close each of the four from `Inv`                                                       R5
     If your `Inv` has separate parts for `true` and `false`, split on `a` and `b` first      R10
-/
-- BEGIN SPEC
theorem decisions_agree (s : St) (hs : Reachable s) (a b : Bool)
    (ha : Decided s a) (hb : Decided s b) : a = b :=
-- END SPEC
  by
    have hinv := inv_of_reachable s hs
    rcases ha with hc | ⟨p, hp⟩ <;> rcases hb with hd | ⟨q, hq⟩ <;> grind [Inv]

/- SKELETON · commit_needs_every_yes
  No induction here either.
  1. `hinv : Inv s`, from milestone 2                                                        have
  2. Who decided commit?                                                                     R9
     Checkpoint: two goals `s.vote q = some true`, one with `hc : s.coord = some true`, one
     with `hp : s.dec p = some true`.
  3. Close both from `Inv`                                                                   R5
-/
-- BEGIN SPEC
theorem commit_needs_every_yes (s : St) (hs : Reachable s) (h : Decided s true) (q : Fin 3) :
    s.vote q = some true :=
-- END SPEC
  by
    have hinv := inv_of_reachable s hs
    rcases h with hc | ⟨p, hp⟩ <;> grind [Inv]

end M221

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Work backwards. (2) needs a link from the coordinator's commit to the votes. The `commit` step
    sees only messages, so `Inv` must say that a vote message is true of its sender. The `learn` step
    also sees only a message, so `Inv` must say something about decision messages too.
H2. If one step of `inv_of_reachable` fails, look at what its guard gives you (R4, R6–R8):
      `commit`: every yes vote is in the net, but is it the vote of its sender? (role a)
      `learn`:  a decision is in the net, but is it the coordinator's? (role b)
      `giveUp`: this participant decides without the coordinator, so "every decision is the
                coordinator's" is false. What else is true of this participant? (role d)
    If all five steps pass but a theorem fails, first split on the Booleans (R10): `grind` does not do
    it by itself, and an `Inv` with separate parts for `true` and `false` needs it. If the theorem
    still fails, `Inv` probably says too little about the coordinator's commit (role c) or about a
    participant's decision (role d).
    For the proofs: R1, R2, then `simp` for the start (R3) and `cases` with `grind` for the steps
    (R4, R5). For both theorems: `have hinv := inv_of_reachable s hs`, `rcases` (R9), `grind` (R5).
H3. Roles a and d as formulas (b and c have the same style):
      `∀ p v, Msg.vote p v ∈ s.net → s.vote p = some v`
      `∀ p v, s.dec p = some v → s.coord = some v ∨ (v = false ∧ s.vote p = some false)`
    The steps: `cases hstep <;> grind [Inv]`. Theorem (1):
    `rcases ha with hc | ⟨p, hp⟩ <;> rcases hb with hd | ⟨q, hq⟩ <;> grind [Inv]`.
-/
