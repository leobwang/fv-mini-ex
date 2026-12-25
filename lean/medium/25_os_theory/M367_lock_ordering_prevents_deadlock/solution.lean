/- M367 | Acquiring locks in order prevents circular wait | 10-15 min | operating systems, deadlock, locks, Relation.TransGen, induction, Option, Finset, mathlib
GOAL
  A thread that wants a lock held by another thread is blocked until it is released. Thread `t` waits for thread `u` if
  `t` wants a lock that the kernel's owner record gives to `u`. A circular wait is a chain of such links from a thread
  back to itself: a deadlock. The lock order rule: number the locks, and want only a lock above all the locks you hold.
  Prove (1) that a state has no circular wait if every thread keeps to the rule and the owner record is right (a
  recorded owner does hold the lock); (2) that without the rule a circular wait can happen: the state "AB-BA" (A holds
  lock 0 and wants 1, B holds 1 and wants 0) has a right record, breaks the rule and has a circular wait.
  Model: one state, no steps. A lock is a number in `ℕ`; a thread wants at most one. The record may miss a holder, and
  a lock with two holders is not excluded. Left out: how a state is reached, releasing locks, scheduling.

GUIDE
  Entries R1–R10: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used.
  A `sorry` directly after `:=` is replaced by `by` and a tactic block. The `sorry` in `ChainFact` is replaced by a
  statement about `s`, `t` and `u`.
-/
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Relation

namespace M367

-- BEGIN SPEC
/-- Who holds which locks, who wants which lock, and the kernel's record of each lock's owner. -/
structure St (T : Type) where
  held : T → Finset ℕ
  want : T → Option ℕ
  owner : ℕ → Option T

/-- The owner records are right: a thread recorded as the owner of lock `l` does hold `l`. -/
def Consistent {T : Type} (s : St T) : Prop :=
  ∀ l u, s.owner l = some u → l ∈ s.held u

/-- The rule: a thread that wants lock `l` holds only locks with smaller numbers. -/
def Ordered {T : Type} (s : St T) : Prop :=
  ∀ t l, s.want t = some l → ∀ l' ∈ s.held t, l' < l

/-- Thread `t` wants a lock whose recorded owner is `u`. -/
def WaitsFor {T : Type} (s : St T) (t u : T) : Prop :=
  ∃ l, s.want t = some l ∧ s.owner l = some u

/-- The two threads of the example. -/
inductive Th
  | A | B
  deriving DecidableEq

/-- The AB-BA state: A holds lock 0 and wants 1, B holds lock 1 and wants 0. -/
def abba : St Th where
  held | .A => {0} | .B => {1}
  want | .A => some 1 | .B => some 0
  owner | 0 => some .A | 1 => some .B | _ => none
-- END SPEC

/- SKELETON · ChainFact   (milestone: what is true of both ends of a chain; you choose the statement)
  The theorem is about a chain from `t` back to `t`. Induction needs a statement about a chain from `t` to ANY
  thread `u`. Ask what gets larger from one thread of a chain to the next. Your statement must
    (a) hold for one link `WaitsFor s t u`,
    (b) survive one more link at the end: from `u` to some `v`,
    (c) be impossible when `u` is `t`.
  Decide what it says when `u` wants no lock. The first thread of a chain always wants one: can you use that?
-/
-- MILESTONE (optional: change or delete; chain_fact uses ChainFact)
def ChainFact {T : Type} (s : St T) (t u : T) : Prop :=
  ∃ l, s.want t = some l ∧ ∀ l', s.want u = some l' → l < l'

/- SKELETON · chain_fact   (milestone: `ChainFact` holds along every chain)
  1. Induction on the chain, which grows at its end:                               R1
     Checkpoint: two goals, `ChainFact s t b✝` with `hr : WaitsFor s t b✝`,
     and `ChainFact s t c✝` with `hr : WaitsFor s b✝ c✝` and `ih : ChainFact s t b✝`.
  2. In both goals, take the link `hr` (and in the second also `ih`) apart:        R2
  3. The lock of the link is in the hands of the thread at its end: use `hc`,
     then compare it with what that thread wants: use `ho`:                        R3
  4. Build `ChainFact` for the longer chain:                                       R4, in the second goal with R5
-/
-- MILESTONE (optional: change or delete)
theorem chain_fact {T : Type} {s : St T} (hc : Consistent s) (ho : Ordered s) {t u : T}
    (h : Relation.TransGen (WaitsFor s) t u) : ChainFact s t u := by
  induction h with
  | single hr =>
    obtain ⟨l, hl, hu⟩ := hr
    exact ⟨l, hl, fun l' hl' => ho _ _ hl' _ (hc _ _ hu)⟩
  | tail _ hr ih =>
    obtain ⟨m, hm, hu⟩ := hr
    obtain ⟨l, hl, hlt⟩ := ih
    exact ⟨l, hl, fun l' hl' => (hlt m hm).trans (ho _ _ hl' _ (hc _ _ hu))⟩

/- SKELETON · no_circular_wait
  1. Assume a chain from `t` to `t`:                                               intro
     Checkpoint: `h : Relation.TransGen (WaitsFor s) t t ⊢ False`
  2. Use chain_fact on it, and take the result apart:                              R2
  3. Both ends are the same thread, so some number is smaller than itself:         R3, R6
-/
-- BEGIN SPEC
theorem no_circular_wait {T : Type} (s : St T) (hc : Consistent s) (ho : Ordered s) (t : T) :
    ¬ Relation.TransGen (WaitsFor s) t t :=
-- END SPEC
  by
    intro h
    obtain ⟨l, hl, hlt⟩ := chain_fact hc ho h
    exact lt_irrefl l (hlt l hl)

/- SKELETON · abba_circular_wait
  1. Prove two of the three parts first, as facts:                                 have
       hc : Consistent abba        lock 0, lock 1 or a larger one? which thread?   intro, R7, R8
         Checkpoint, after both case splits: six goals. The first is
         `h : abba.owner 0 = some Th.A ⊢ 0 ∈ abba.held Th.A`
       hw : Relation.TransGen (WaitsFor abba) .A .A      two links                 R9, R10
  2. Put the three parts together. For the middle one, `¬ Ordered abba`, ask what
     would follow if `abba` did keep to the rule.
-/
-- BEGIN SPEC
theorem abba_circular_wait :
    Consistent abba ∧ ¬ Ordered abba ∧ Relation.TransGen (WaitsFor abba) .A .A :=
-- END SPEC
  by
    have hc : Consistent abba := by
      intro l u h
      rcases l with _ | _ | l <;> cases u <;> simp_all [abba]
    have hw : Relation.TransGen (WaitsFor abba) .A .A :=
      .head (b := .B) ⟨1, rfl, rfl⟩ (.single ⟨0, rfl, rfl⟩)
    -- WHY: an ordered `abba` would have no cycle, by the first theorem.
    exact ⟨hc, fun ho => no_circular_wait abba hc ho .A hw, hw⟩

end M367

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Along a chain, the wanted lock numbers go up: `t` wants a lock that `u` holds, and `u` wants only locks above those
    it holds. So compare what the two ends of the chain want. For the AB-BA state, theorem (1) does part of the work.
H2. `ChainFact s t u`: `t` wants some lock `l`, and any lock that `u` wants is above `l`. Then R1 on the chain. For one
    link, `hc` and `ho` (R3) give the comparison. For one more link, `ih` compares `t` with the thread before the last,
    `hc` and `ho` compare that thread with the last one, and R5 joins the two.
    `¬ Ordered abba`: if it were ordered, `no_circular_wait` would contradict the cycle.
H3. `ChainFact s t u` is `∃ l, s.want t = some l ∧ ∀ l', s.want u = some l' → l < l'`. For a link with lock `m` and
    `hu : s.owner m = some _`, the comparison is `ho _ _ hl' _ (hc _ _ hu) : m < l'`.
    `Consistent abba`: name the lock, the thread and the hypothesis, split the first two (R7), and close every case
    with R8, as in W2. The cycle: lock 1 is the link from A to B, lock 0 the link from B to A. Build it as in W3.
-/
