/- H133 | Paxos voting: chosen values agree | 1-1.5 h | distributed, protocol, consensus, Paxos, quorum, state machine, Function.update, Relation.ReflTransGen, inductive invariant, stability, Finset.card, le_total, grind, mathlib
GOAL
  Consensus: `n` acceptors, `Fin n = {0, …, n - 1}`, vote for values of an arbitrary type `V` in numbered
  rounds (ballots, `b : ℕ`), and must never choose two different values. State `s : St n V`:
  `s.votes a b` is the value acceptor `a` voted for at ballot `b` (`none`: no vote), and `a` will never
  again vote below ballot `s.maxBal a`. A majority is a set `Q` of acceptors with `n < 2 * Q.card`;
  `v : V` is chosen at `b` (`ChosenAt s b v`) when all members of some majority voted for `v` at `b`.
  One atomic step `Next s s'`: an acceptor moves to a higher ballot, or votes for a value that is safe at
  its ballot (`SafeAt s b v`: at every lower ballot, each member of some majority voted for `v`, or did
  not vote and no longer can). `Reachable s`: finitely many steps lead from a state with no votes to `s`.
  Prove for every reachable state:
  (1) once `v` is chosen at `b`, every vote at `b` or at a higher ballot is for `v`;
  (2) any two chosen values, at any ballots, are equal.
  This is the voting core of Paxos: the full protocol adds the messages that establish a vote's guards.
  You find the inductive invariant yourself. A crashed acceptor is one that takes no more steps, so the
  theorem covers crashes.

GUIDE
  Entries R1–R25: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H133

-- BEGIN SPEC
-- Acceptors are `Fin n`; a quorum is a finite set of acceptors.
-- A majority quorum holds strictly more than half of the `n` acceptors.
def IsMajority {n : ℕ} (Q : Finset (Fin n)) : Prop := n < 2 * Q.card

-- `maxBal a`: acceptor `a` will not vote below this ballot any more.
-- `votes a b`: the value `a` voted for at ballot `b`, or `none` if it has not voted there.
structure St (n : ℕ) (V : Type) where
  maxBal : Fin n → ℕ
  votes : Fin n → ℕ → Option V

-- Initially nobody has voted, and every ballot is still open to everybody.
def Init {n : ℕ} {V : Type} (s : St n V) : Prop :=
  (∀ a, s.maxBal a = 0) ∧ ∀ a b, s.votes a b = none

-- `v` is safe at ballot `b`: at each lower ballot `c`, every member of some majority has voted for
-- `v`, or has not voted and never will. So no other value is or will ever be chosen below `b`.
def SafeAt {n : ℕ} {V : Type} (s : St n V) (b : ℕ) (v : V) : Prop :=
  ∀ c < b, ∃ Q : Finset (Fin n), IsMajority Q ∧
    ∀ a ∈ Q, s.votes a c = some v ∨ (s.votes a c = none ∧ c < s.maxBal a)

-- `Next s s'`: one atomic action of one acceptor `a` leads from `s` to `s'`.
-- `advance`: `a` moves to a higher ballot `b` without voting.
-- `vote`: `a` votes for `v` at ballot `b`. The guards: `a` has not moved past `b`, it has not voted
-- at `b`, all votes already cast at `b` are for `v`, and `v` is safe at `b`.
inductive Next {n : ℕ} {V : Type} (s : St n V) : St n V → Prop
  | advance (a : Fin n) (b : ℕ) (h : s.maxBal a < b) :
      Next s { maxBal := Function.update s.maxBal a b, votes := s.votes }
  | vote (a : Fin n) (b : ℕ) (v : V) (h : s.maxBal a ≤ b) (hnone : s.votes a b = none)
      (hsame : ∀ a' w, s.votes a' b = some w → w = v) (hsafe : SafeAt s b v) :
      Next s { maxBal := Function.update s.maxBal a b,
               votes := Function.update s.votes a (Function.update (s.votes a) b (some v)) }

-- Some run of zero or more steps leads from an initial state to `s`.
def Reachable {n : ℕ} {V : Type} (s : St n V) : Prop :=
  ∃ s₀, Init s₀ ∧ Relation.ReflTransGen Next s₀ s

-- `v` is chosen at ballot `b`: every member of some majority voted for `v` at `b`.
def ChosenAt {n : ℕ} {V : Type} (s : St n V) (b : ℕ) (v : V) : Prop :=
  ∃ Q : Finset (Fin n), IsMajority Q ∧ ∀ a ∈ Q, s.votes a b = some v
-- END SPEC

-- MILESTONE (optional: change or delete)
/- SKELETON · majorities_meet   (milestone 1: used in milestone 2 and in both theorems)
  1. Turn both hypotheses into inequalities between numbers:                R1
       h : n < 2 * Q.card,  h' : n < 2 * Q'.card
  2. State and prove the fact `hne : (Q ∩ Q').Nonempty` by counting inside the
     set of all acceptors, which contains both majorities:                  R2, with R3 for each
       ⊢ Finset.univ.card < Q.card + Q'.card                                R4 → R5 → R6
  3. Take a member `a` of the intersection; it is in both sets:             R7, R8
-/
theorem majorities_meet {n : ℕ} (Q Q' : Finset (Fin n)) (h : IsMajority Q) (h' : IsMajority Q') :
    ∃ a, a ∈ Q ∧ a ∈ Q' := by
  unfold IsMajority at h h'
  have hne : (Q ∩ Q').Nonempty := by
    apply Finset.inter_nonempty_of_card_lt_card_add_card (Finset.subset_univ Q) (Finset.subset_univ Q')
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, ha⟩ := hne
  exact ⟨a, Finset.mem_inter.1 ha⟩

-- MILESTONE (optional: change or delete)
/- SKELETON · chosen_eq_safe   (milestone 2: used in later_votes_agree)
  `v` is chosen at `b`, and `v'` is safe at a higher ballot `b'`. No induction.
  1. Take `hc` apart: a majority `Q` whose members all voted `v` at `b`      R9
  2. Use `hsafe` at the lower ballot `b`: a majority `Q'`                    R9
     Checkpoint: `hall : ∀ a ∈ Q', s.votes a b = some v' ∨ s.votes a b = none ∧ b < s.maxBal a`
  3. Milestone 1 gives an acceptor `a` in both majorities                    R7
  4. Write down what each majority says about `a`                            R10 twice
     Checkpoint: `h₁ : s.votes a b = some v`,
     `h₂ : s.votes a b = some v' ∨ s.votes a b = none ∧ b < s.maxBal a`, goal `v = v'`
  5. Finish by cases on `h₂`                                                 R11
-/
theorem chosen_eq_safe {n : ℕ} {V : Type} {s : St n V} {b b' : ℕ} {v v' : V} (hlt : b < b')
    (hc : ChosenAt s b v) (hsafe : SafeAt s b' v') : v = v' := by
  obtain ⟨Q, hQ, hvote⟩ := hc
  obtain ⟨Q', hQ', hall⟩ := hsafe b hlt
  obtain ⟨a, ha, ha'⟩ := majorities_meet Q Q' hQ hQ'
  have h₁ := hvote a ha
  have h₂ := hall a ha'
  grind

-- MILESTONE (optional: change or delete)
/- SKELETON · safeAt_step   (milestone 3: used in milestone 5)
  One step keeps every safe value safe: a vote is never withdrawn, `maxBal` never goes
  down, and an acceptor never votes below its `maxBal`. The same majority still works.
  1. Fix a lower ballot `d` with `hd : d < c`                                R12
  2. Take the majority `Q` that the old state has for `d`, and offer it for
     the new state                                                          R9, R13
  3. Fix a member `a` of `Q`, and write down what the old state says of it   R12, R10
     Checkpoint: `hold : s.votes a d = some w ∨ s.votes a d = none ∧ d < s.maxBal a`
     ⊢ s'.votes a d = some w ∨ s'.votes a d = none ∧ d < s'.maxBal a
  4. One goal per action                                                    R14
  5. In each: evaluate the new state at `a`, then finish by cases            R15 → R16
     Checkpoint (`advance k b …`, after R15):
     ⊢ s.votes a d = some w ∨ s.votes a d = none ∧ d < if a = k then b else s.maxBal a
-/
theorem safeAt_step {n : ℕ} {V : Type} {s s' : St n V} (hstep : Next s s') {c : ℕ} {w : V}
    (hs : SafeAt s c w) : SafeAt s' c w := by
  intro d hd
  obtain ⟨Q, hQ, hall⟩ := hs d hd
  refine ⟨Q, hQ, ?_⟩
  intro a ha
  have hold := hall a ha
  cases hstep with
  | advance k b h =>
    simp only [Function.update_apply]
    grind
  | vote k b v h hnone hsame hsafe =>
    -- WHY: if `a = k`, then `maxBal a ≤ b`; so `d < maxBal a` gives `d ≠ b`: no new vote at `d`.
    simp only [Function.update_apply]
    grind

-- MILESTONE (optional: change or delete; inv_reachable uses Inv)
/- SKELETON · Inv   (milestone 4: the invariant, for you to find)
  "Chosen values agree" is not inductive: it says nothing about votes for values that are
  not chosen yet. Read what you need off the proof of `later_votes_agree`. There `v` is chosen
  at `b`, and somebody voted for `w` at `b'`:
    - if `b < b'`, milestone 2 finishes, provided that `w` is safe at `b'`;
    - if `b = b'`, a voter for `v` and a voter for `w` at one ballot must not disagree.
  So `Inv s` is a conjunction of two parts, both about single votes, not about chosen values:
  1. every vote ever cast is justified: what its guard checked about safety still holds in `s`;
  2. two votes at the same ballot, by any two acceptors, never conflict.
-/
def Inv {n : ℕ} {V : Type} (s : St n V) : Prop :=
  (∀ a b w, s.votes a b = some w → SafeAt s b w) ∧
  ∀ a a' b w w', s.votes a b = some w → s.votes a' b = some w' → w = w'

-- MILESTONE (optional: change or delete)
/- SKELETON · inv_reachable   (milestone 5: needs milestones 3 and 4)
  1. Take `hs` apart: `s₀`, `h₀ : Init s₀`, and the run `hr`                 R9
  2. Induct on the run                                                      R17
     Checkpoint: two goals. `refl`: `Inv s₀`. `tail`: from `hstep : Next b✝ c✝` and
     `ih : Inv b✝`, prove `Inv c✝`.
  3. `refl`: take `h₀` apart; there are no votes, so `simp` with `Inv` and
     the half of `h₀` about votes                                           R9, R18
  4. `tail`: take `ih` apart, and split the goal into the two parts of `Inv`   R9, R19
  5. Part 1, "still justified": introduce the vote `hw : c✝.votes a b = some w`.
     Go back to the old state with milestone 3, BEFORE the cases             R12, R20
       ⊢ SafeAt b✝ b w
     then one goal per action. The name `b` is taken now: call the ballot of the step `c`.
     `advance k c h` changes no vote. For `vote k c v …`, evaluate `hw`: either it is an
     old vote, or it is the new one, whose guard is in the context          R14, R21, R16
     Checkpoint: `hw : (if a = k then Function.update (b✝.votes k) c (some v) else b✝.votes a) b = some w`
  6. Part 2, "no conflict": introduce the two votes, one goal per action, and evaluate both;
     the guard `hsame` compares the new vote with the old ones               R12, R14, R21, R16
-/
theorem inv_reachable {n : ℕ} {V : Type} {s : St n V} (hs : Reachable s) : Inv s := by
  obtain ⟨s₀, h₀, hr⟩ := hs
  induction hr with
  | refl =>
    obtain ⟨hm, hv⟩ := h₀
    simp [Inv, hv]
  | tail _ hstep ih =>
    obtain ⟨ihsafe, ihone⟩ := ih
    refine ⟨?_, ?_⟩
    · intro a b w hw
      -- WHY: this uses `hstep`, and `cases hstep` would consume it.
      apply safeAt_step hstep
      cases hstep with
      | advance k c h => exact ihsafe a b w hw
      | vote k c v h hnone hsame hsafe =>
        simp only [Function.update_apply] at hw
        grind
    · intro a a' b w w' hw hw'
      cases hstep with
      | advance k c h => exact ihone a a' b w w' hw hw'
      | vote k c v h hnone hsame hsafe =>
        simp only [Function.update_apply] at hw hw'
        grind

/- SKELETON · later_votes_agree   (needs milestones 1, 2 and 5)
  No induction here: use the invariant.
  1. The two parts of `Inv s`, from milestone 5                             R9
  2. Split `b ≤ b'`                                                         R22
     Checkpoint: two goals `v = w`, one with `hlt : b < b'`, one with `heq : b = b'`.
  3. `b < b'`: part 1 of `Inv`, for the vote `hw`, makes `w` safe at `b'`; milestone 2   R10
  4. `b = b'`: make them one ballot                                         R23
     Take a majority that voted for `v`. It has a member, since milestone 1 also applies
     to a majority and itself. Compare its vote with `hw` by part 2 of `Inv`   R9, R7, R10
-/
-- BEGIN SPEC
theorem later_votes_agree {n : ℕ} {V : Type} (s : St n V) (hs : Reachable s) (b b' : ℕ) (v w : V)
    (a : Fin n) (hv : ChosenAt s b v) (hle : b ≤ b') (hw : s.votes a b' = some w) : v = w :=
-- END SPEC
  by
    obtain ⟨hsafe, hone⟩ := inv_reachable hs
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact chosen_eq_safe hlt hv (hsafe a b' w hw)
    · subst heq
      obtain ⟨Q, hQ, hall⟩ := hv
      -- WHY: a majority meets itself, so it has a member.
      obtain ⟨c, hc, -⟩ := majorities_meet Q Q hQ hQ
      exact hone c a b v w (hall c hc) hw

/- SKELETON · chosen_values_agree
  No invariant here: use the theorem above.
  1. One of the two ballots is the lower one                                R24
     Checkpoint: two goals `v = v'`, one with `hle : b ≤ b'`, one with `hle : b' ≤ b`.
  2. `b ≤ b'`: `v'` is chosen at `b'`, so some acceptor voted for it there (milestone 1, as
     in step 4 above). The theorem above applies to that vote                R9, R7, R10
  3. `b' ≤ b`: the same with the roles exchanged. This proves `v' = v`       R25
-/
-- BEGIN SPEC
theorem chosen_values_agree {n : ℕ} {V : Type} (s : St n V) (hs : Reachable s) (b b' : ℕ)
    (v v' : V) (hv : ChosenAt s b v) (hv' : ChosenAt s b' v') : v = v' :=
-- END SPEC
  by
    rcases le_total b b' with hle | hle
    · obtain ⟨Q', hQ', hall'⟩ := hv'
      obtain ⟨a, ha, -⟩ := majorities_meet Q' Q' hQ' hQ'
      exact later_votes_agree s hs b b' v v' a hv hle (hall' a ha)
    · obtain ⟨Q, hQ, hall⟩ := hv
      obtain ⟨a, ha, -⟩ := majorities_meet Q Q hQ hQ
      exact (later_votes_agree s hs b' b v' v a hv' hle (hall a ha)).symm

end H133

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Work backwards from `later_votes_agree`. If `v` is chosen at `b` and somebody voted for `w` at
    `b' > b`, look at a common acceptor of the majority that chose `v` and the majority that
    `SafeAt s b' w` promises for the ballot `b`. What must hold of every vote for this to work? That is
    the first part of `Inv`; the case `b = b'` asks for the second.
H2. Milestone 2: `obtain` both majorities (`hsafe b hlt` gives the second one), then R7, R10 twice, `grind`.
    Milestone 3: keep the same majority, `cases hstep`, then `simp only [Function.update_apply]` and
    `grind` for each action (R12–R16). Milestone 5: induct on the run (R17). For part 1, use
    milestone 3 first and `cases hstep` afterwards (R20, R14); evaluate the votes with R21.
    The theorems: `rcases Nat.lt_or_eq_of_le hle with hlt | heq` (R22), then `rcases le_total b b'` (R24).
H3. `Inv s` is `(∀ a b w, s.votes a b = some w → SafeAt s b w) ∧
      ∀ a a' b w w', s.votes a b = some w → s.votes a' b = some w' → w = w'`.
    Case `b < b'` of `later_votes_agree`, with `hsafe` the first part of `Inv s`:
    `exact chosen_eq_safe hlt hv (hsafe a b' w hw)`. A member of a majority `Q` with `hQ : IsMajority Q`:
    `obtain ⟨c, hc, -⟩ := majorities_meet Q Q hQ hQ`.
-/
