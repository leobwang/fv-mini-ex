/- H134 | Paxos: the phase-1 max-vote rule proposes safe values | 1.5-2 h | distributed, consensus, Paxos, protocol, state machine, majority quorum, Relation.ReflTransGen, finding an inductive invariant, stability lemma, rcases, lt_trichotomy, cases on an Option, Function.update, split_ifs, grind, mathlib [R45]
GOAL
  Paxos lets `n` servers ("acceptors", `Fin n = {0, …, n - 1}`) agree on one value of a type `V`, although
  messages get lost and servers crash. It runs in numbered rounds called ballots (`ℕ`). A value is
  chosen at ballot `b` when a majority (more than half of the acceptors) voted for it at `b`. In a
  state `s : St n V`, `s.maxBal a` is the ballot that `a` has promised: it never votes below it again.
  `s.votes a b` is its vote at ballot `b`, and `s.prop b` the one value proposed at `b` (`none` = not yet).
  A step `Next s s'` is one of three. `promise`: an acceptor promises a higher ballot. `propose`: a
  proposer that has promises for `b` from a majority `Q` reads the votes of `Q` below `b` and proposes the
  value of the highest one, or any value if there is none (`ShowsSafe`, the max-vote rule). `vote`: an
  acceptor votes for the proposal. There are no explicit messages: a step reads the other processes'
  current state. So a late message is a late step, and a lost message or a crash is a step that never
  happens. `Reachable s`: finitely many steps lead to `s` from a state satisfying `Init`.
  Prove in every reachable state:
  (1) every proposal is safe (`SafeAt s b v`): no value other than `v` is or will be chosen below `b`;
  (2) agreement: two chosen values are equal, at any ballots. Without (2), two clients could be told
      different results of the same decision.
  You also find the inductive invariant `Inv` that makes the induction over runs work.

GUIDE
  Entries R1–R23: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H134

-- BEGIN SPEC
-- Acceptors are `Fin n`; a quorum is a finite set of acceptors.
-- A majority quorum holds strictly more than half of the `n` acceptors.
def IsMajority {n : ℕ} (Q : Finset (Fin n)) : Prop := n < 2 * Q.card

-- `maxBal a`: acceptor `a` has promised never to vote below this ballot again.
-- `votes a b`: the value `a` voted for at ballot `b`, or `none` if it has not voted there.
-- `prop b`: the one value proposed at ballot `b`, or `none` if there is no proposal yet.
structure St (n : ℕ) (V : Type) where
  maxBal : Fin n → ℕ
  votes : Fin n → ℕ → Option V
  prop : ℕ → Option V

-- Initially there are no promises, no votes and no proposals.
def Init {n : ℕ} {V : Type} (s : St n V) : Prop :=
  (∀ a, s.maxBal a = 0) ∧ (∀ a b, s.votes a b = none) ∧ ∀ b, s.prop b = none

-- The max-vote rule: what a proposer may propose at ballot `b` after reading the votes of `Q`.
-- Either no member of `Q` voted below `b`, and any `v` will do. Or `k` is the highest ballot below
-- `b` at which a member of `Q` voted, and `v` is the value of such a vote.
def ShowsSafe {n : ℕ} {V : Type} (s : St n V) (Q : Finset (Fin n)) (b : ℕ) (v : V) : Prop :=
  (∀ a ∈ Q, ∀ c < b, s.votes a c = none) ∨
  ∃ k < b, (∃ a ∈ Q, s.votes a k = some v) ∧ ∀ a ∈ Q, ∀ c, k < c → c < b → s.votes a c = none

-- `Next s s'`: one atomic step leads from `s` to `s'`. The hypotheses are the step's guards.
-- `{ s with f := x }` is the state `s` with field `f` replaced by `x`.
inductive Next {n : ℕ} {V : Type} (s : St n V) : St n V → Prop
  -- Phase 1: acceptor `a` promises a higher ballot `b`.
  | promise (a : Fin n) (b : ℕ) (h : s.maxBal a < b) :
      Next s { s with maxBal := Function.update s.maxBal a b }
  -- The proposer of ballot `b` has promises from a majority `Q`, and applies the max-vote rule.
  -- It reads the votes of `Q` in one atomic step, which replaces the members' reply messages.
  -- This is sound: members of `Q` never vote below `b` again, so late replies would say the same.
  | propose (b : ℕ) (v : V) (Q : Finset (Fin n)) (h : s.prop b = none) (hQ : IsMajority Q)
      (hprom : ∀ a ∈ Q, b ≤ s.maxBal a) (hshow : ShowsSafe s Q b v) :
      Next s { s with prop := Function.update s.prop b (some v) }
  -- Phase 2: acceptor `a` votes for the proposal of ballot `b`, unless it promised a higher ballot.
  | vote (a : Fin n) (b : ℕ) (v : V) (h : s.maxBal a ≤ b) (hnone : s.votes a b = none)
      (hprop : s.prop b = some v) :
      Next s { s with
        maxBal := Function.update s.maxBal a b
        votes := Function.update s.votes a (Function.update (s.votes a) b (some v)) }

-- Some run of zero or more steps leads from an initial state to `s`.
def Reachable {n : ℕ} {V : Type} (s : St n V) : Prop :=
  ∃ s₀, Init s₀ ∧ Relation.ReflTransGen Next s₀ s

-- `v` is safe at ballot `b`: at each lower ballot `c`, every member of some majority has voted for
-- `v`, or has not voted and never will. So no other value is or will ever be chosen below `b`.
def SafeAt {n : ℕ} {V : Type} (s : St n V) (b : ℕ) (v : V) : Prop :=
  ∀ c < b, ∃ Q : Finset (Fin n), IsMajority Q ∧
    ∀ a ∈ Q, s.votes a c = some v ∨ (s.votes a c = none ∧ c < s.maxBal a)

-- `v` is chosen at ballot `b`: every member of some majority voted for `v` at `b`.
def ChosenAt {n : ℕ} {V : Type} (s : St n V) (b : ℕ) (v : V) : Prop :=
  ∃ Q : Finset (Fin n), IsMajority Q ∧ ∀ a ∈ Q, s.votes a b = some v
-- END SPEC

/- SKELETON · Inv   (milestone 1: the inductive invariant; replace `sorry` by a conjunction `… ∧ …`)
  It must hold at the start, survive each of the three steps, and imply both theorems. Theorem (1)
  alone does not survive a step: `propose` looks only at votes, so `Inv` must also say something
  about votes. Two conjuncts with these roles work (other choices work too):
    a. a vote in the state: which other field of the state must already know its value;
    b. a proposal in the state: what the proposer has ensured about it.
-/
-- MILESTONE (optional: change or delete; safeAt_of_showsSafe and inv_of_reachable use Inv)
def Inv {n : ℕ} {V : Type} (s : St n V) : Prop :=
  -- WHY: "every vote is safe" alone is not inductive: `propose` reads votes, `vote` reads `prop`.
  (∀ a b v, s.votes a b = some v → s.prop b = some v) ∧
  (∀ b v, s.prop b = some v → SafeAt s b v)

/- SKELETON · majorities_meet   (milestone 2: two majorities have a common member)
  1. Open `IsMajority` in both hypotheses                                                    R1
  2. `hne : (Q ∩ Q').Nonempty`, by counting                                                  R2 → R3 → R4
     Checkpoint (after R3): `n < Q.card + Q'.card`
  3. Take the common member out of `hne`                                                     R5, R6
-/
-- MILESTONE (optional: change or delete)
theorem majorities_meet {n : ℕ} (Q Q' : Finset (Fin n)) (h : IsMajority Q) (h' : IsMajority Q') :
    ∃ a, a ∈ Q ∧ a ∈ Q' := by
  unfold IsMajority at h h'
  have hne : (Q ∩ Q').Nonempty := by
    apply Finset.inter_nonempty_of_card_lt_card_add_card (Finset.subset_univ _) (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, ha⟩ := hne
  exact ⟨a, Finset.mem_inter.1 ha⟩

/- SKELETON · safeAt_of_showsSafe   (milestone 3: the phase-1 lemma, the heart of Paxos)
  1. Split `hinv` into its conjuncts, and fix a ballot `c` with `hc : c < b`                 R5, R7
     Checkpoint: `∃ Q, IsMajority Q ∧ ∀ a ∈ Q, s.votes a c = some v ∨ s.votes a c = none ∧ c < s.maxBal a`
  2. Which side of the max-vote rule was used?                                               R8
  3. Nobody in `Q` voted below `b`: the majority `Q` itself is the witness                   R9, R7, R10, R11
  4. Somebody in `Q` voted for `v` at the highest ballot `k`: first collect what `Inv` says
     about that vote. Then compare `c` with `k`                                              have, R12
     Checkpoint: three goals, with `hlt : c < k`, `heq : c = k` and `hgt : k < c`.
     a. `c < k`: `Q` is of no use here, as its members may have voted for other values at `c`.
        Which older majority vouches for `v`?
     b. `c = k`: `Q` is the witness. A member of `Q` voted at `c` or it did not. If it voted
        for `w`, `Inv` must give you `w = v`                       R13, R9, R7, R14, R10, R11, R15
     c. `k < c`: like step 3                                                         R9, R7, R10, R11
  If a case needs a fact about a vote or a proposal that `Inv` does not give, strengthen `Inv`.
-/
-- MILESTONE (optional: change or delete)
theorem safeAt_of_showsSafe {n : ℕ} {V : Type} {s : St n V} (hinv : Inv s) {Q : Finset (Fin n)}
    {b : ℕ} {v : V} (hQ : IsMajority Q) (hprom : ∀ a ∈ Q, b ≤ s.maxBal a)
    (hshow : ShowsSafe s Q b v) : SafeAt s b v := by
  obtain ⟨hvp, hps⟩ := hinv
  intro c hc
  rcases hshow with hnone | ⟨k, hk, ⟨a₀, ha₀, hvote⟩, hmax⟩
  · refine ⟨Q, hQ, ?_⟩
    intro a ha
    right
    exact ⟨hnone a ha c hc, hc.trans_le (hprom a ha)⟩
  have hpk := hvp a₀ k v hvote
  rcases lt_trichotomy c k with hlt | heq | hgt
  · -- WHY: `Q` may hold votes for other values below `k`, so take the majority behind `k`'s proposal.
    exact hps k v hpk c hlt
  · subst heq
    refine ⟨Q, hQ, ?_⟩
    intro a ha
    cases hva : s.votes a c with
    | none =>
      right
      exact ⟨rfl, hc.trans_le (hprom a ha)⟩
    | some w =>
      left
      have hpw := hvp a c w hva
      rw [hpk] at hpw
      exact hpw.symm
  · refine ⟨Q, hQ, ?_⟩
    intro a ha
    right
    exact ⟨hmax a ha c hgt hc, hc.trans_le (hprom a ha)⟩

/- SKELETON · safeAt_step   (milestone 4: a value that is safe stays safe in every step)
  1. Fix a ballot `d < c`, take its majority `Q` from `hsafe`, and use the same `Q` again     R7, R5, R9
  2. Fix a member `a` of `Q`, and note what the old state says about it                      R7, have
     Checkpoint: from `hold : s.votes a d = some w ∨ s.votes a d = none ∧ d < s.maxBal a`, prove
     `s'.votes a d = some w ∨ s'.votes a d = none ∧ d < s'.maxBal a`
  3. Split the step only now, evaluate the new state, and close the three goals               R17, R18, R19
-/
-- MILESTONE (optional: change or delete)
theorem safeAt_step {n : ℕ} {V : Type} {s s' : St n V} (hstep : Next s s') {c : ℕ} {w : V}
    (hsafe : SafeAt s c w) : SafeAt s' c w := by
  intro d hd
  obtain ⟨Q, hQ, hall⟩ := hsafe d hd
  refine ⟨Q, hQ, ?_⟩
  intro a ha
  have hold := hall a ha
  cases hstep <;> simp only [Function.update_apply] <;> grind

/- SKELETON · inv_of_reachable   (milestone 5: `Inv` holds in every reachable state)
  1. Take `hs` apart, and induct on the run `hr`                                             R5, R21
     Checkpoint: two goals. `refl`: `Inv s₀`. `tail`: from `hstep : Next b✝ c✝` and
     `ih : Inv b✝`, prove `Inv c✝`.
  2. `refl`: split `h₀ : Init s₀`, and simplify with its facts                               R5, R22
  3. `tail`: one goal per conjunct of `Inv` (`refine ⟨?_, ?_⟩`). Keep `ih` whole, because
     milestone 3 needs it                                                                    R5 (`have`)
  4. The conjunct about votes: split the step, evaluate the new state, finish by cases        R17, R18, R19
  5. The conjunct about proposals: move the goal to the old state with milestone 4, then
     split the step                                                                          R23, R17
     Checkpoint (after R23): `SafeAt b✝ b v`
     `promise` and `vote` do not change `prop`: use `ih`.
     `propose`: the proposal in question is the new one or an old one                        R18, R20
     Checkpoint: two goals, with `heq : b = c, hp : some w = some v` and with
     `heq : ¬b = c, hp : b✝.prop b = some v`. The first is milestone 3.                       R13, R16
-/
-- MILESTONE (optional: change or delete)
theorem inv_of_reachable {n : ℕ} {V : Type} (s : St n V) (hs : Reachable s) : Inv s := by
  obtain ⟨s₀, h₀, hr⟩ := hs
  induction hr with
  | refl =>
    obtain ⟨hm, hv, hp⟩ := h₀
    simp [Inv, hv, hp]
  | tail _ hstep ih =>
    have ⟨hvp, hps⟩ := ih
    refine ⟨?_, ?_⟩
    · intro a b v hv
      cases hstep <;> simp only [Function.update_apply] at hv ⊢ <;> grind
    · intro b v hp
      apply safeAt_step hstep
      cases hstep with
      | promise a c h => exact hps b v hp
      | propose c w Q h hQ hprom hshow =>
        simp only [Function.update_apply] at hp
        split_ifs at hp with heq
        · subst heq
          have hwv : w = v := by simpa using hp
          rw [← hwv]
          exact safeAt_of_showsSafe ih hQ hprom hshow
        · exact hps b v hp
      | vote a c w h hnone hprop => exact hps b v hp

/- SKELETON · proposals_are_safe
  No induction here: take `Inv s` from milestone 5 and read the answer off it.               have, R5
-/
-- BEGIN SPEC
theorem proposals_are_safe {n : ℕ} {V : Type} (s : St n V) (hs : Reachable s) (b : ℕ) (v : V)
    (h : s.prop b = some v) : SafeAt s b v :=
-- END SPEC
  by
    have ⟨hvp, hps⟩ := inv_of_reachable s hs
    exact hps b v h

/- SKELETON · chosen_values_agree
  No induction here either.
  1. `Inv s`, from milestone 5                                                               have, R5
  2. The case of two different ballots, once and for both orders (W5):
       key : ∀ c c' w w', c < c' → ChosenAt s c w → ChosenAt s c' w' → w = w'
     a. Take both majorities apart. The later one has a member: it meets itself              R7, R5
     b. That member voted for `w'` at `c'`. So what does `Inv` say about `w'`?               have
     c. Use that at ballot `c`: it gives a majority, which meets the majority of `w`         R5
     d. Their common member voted for `w` at `c`. Compare                                    R15, R16
        Checkpoint: `h₂ : some w = some w' ∨ some w = none ∧ c < s.maxBal a`, goal `w = w'`.
  3. Compare `b` with `b'`, and use `key` in two of the three cases                          R12
     For `b = b'`, the two majorities have a common member, and it voted only once           R13, R5, R15, R16
-/
-- BEGIN SPEC
theorem chosen_values_agree {n : ℕ} {V : Type} (s : St n V) (hs : Reachable s) (b b' : ℕ)
    (v v' : V) (hv : ChosenAt s b v) (hv' : ChosenAt s b' v') : v = v' :=
-- END SPEC
  by
    have ⟨hvp, hps⟩ := inv_of_reachable s hs
    have key : ∀ c c' w w', c < c' → ChosenAt s c w → ChosenAt s c' w' → w = w' := by
      intro c c' w w' hlt hw hw'
      obtain ⟨Q, hQ, hall⟩ := hw
      obtain ⟨Q', hQ', hall'⟩ := hw'
      obtain ⟨a', ha', _⟩ := majorities_meet Q' Q' hQ' hQ'
      have hsafe := hps c' w' (hvp a' c' w' (hall' a' ha'))
      obtain ⟨R, hR, hallR⟩ := hsafe c hlt
      obtain ⟨a, ha, haR⟩ := majorities_meet Q R hQ hR
      have h₁ := hall a ha
      have h₂ := hallR a haR
      rw [h₁] at h₂
      simpa using h₂
    rcases lt_trichotomy b b' with hlt | heq | hgt
    · exact key b b' v v' hlt hv hv'
    · subst heq
      obtain ⟨Q, hQ, hall⟩ := hv
      obtain ⟨Q', hQ', hall'⟩ := hv'
      obtain ⟨a, ha, ha'⟩ := majorities_meet Q Q' hQ hQ'
      have h₁ := hall a ha
      have h₂ := hall' a ha'
      rw [h₁] at h₂
      simpa using h₂
    · have h := key b' b v' v hgt hv' hv
      exact h.symm

end H134

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Work backwards from `safeAt_of_showsSafe`. At the highest ballot `k`, somebody voted for `v`. A
    vote is only cast for a proposal, and by theorem (1) an older proposal is already safe. So `Inv`
    needs a link from votes to proposals (role a) and theorem (1) itself (role b). `SafeAt` never
    breaks once it holds, because votes are never changed and `maxBal` only grows.
H2. The three zones of `safeAt_of_showsSafe` (R12), for a ballot `c < b`:
      `k < c`: no member of `Q` voted at `c`, and all promised `b > c`. Witness `Q`, `right`.
      `c = k`: the members of `Q` that voted at `k` voted for the one proposal of `k`, which is `v`;
               the others promised `b > k`. Witness `Q`, then `cases hva : s.votes a c with` (R14).
      `c < k`: the proposal at `k` is safe, and that is exactly a statement about this `c`. No `Q`.
    `safeAt_step`: do R5, R9 and R7 before `cases hstep`: each goal is then about one acceptor.
    `chosen_values_agree`: a vote at the later ballot gives a proposal there, which is safe; the
    majority of `SafeAt` at the earlier ballot and the majority that chose `w` share a member.
H3. The invariant:
      `(∀ a b v, s.votes a b = some v → s.prop b = some v) ∧ (∀ b v, s.prop b = some v → SafeAt s b v)`
    With its parts `hvp` and `hps`, and the vote `hvote : s.votes a₀ k = some v`:
      zone `c < k`: `exact hps k v (hvp a₀ k v hvote) c hlt`.
    `safeAt_step`, after `have hold := hall a ha`:
      `cases hstep <;> simp only [Function.update_apply] <;> grind`.
    `propose`, new proposal: `subst heq`, get `w = v` from `hp` with `simpa`, rewrite with it, then
      `exact safeAt_of_showsSafe ih hQ hprom hshow`.
-/
