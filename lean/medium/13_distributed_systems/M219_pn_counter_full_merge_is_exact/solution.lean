/- M219 | PN-counter: the full merge is exact, a single replica is not | 15-20 min | distributed, CRDT, PN-counter, protocol, state machine, inductive invariant, invariant discovery, Relation.ReflTransGen, Function.update, split_ifs, grind, Finset.sup, Finset.sup_le, Finset.le_sup, decide, mathlib
GOAL
  A PN-counter is a replicated counter that can go up and down. Each of three replicas,
  `Fin 3 = {0, 1, 2}`, keeps a state `c : PNState`: `c.P j` and `c.N j` are the increments and decrements
  made at replica `j` that `c` has seen, and `value c = ∑ j, c.P j - ∑ j, c.N j` (in ℤ) is the count it
  reports. In one step a replica counts one increment or decrement in its own slot, or pulls another
  replica's state and merges it in: the larger number in every slot (`⊔`). `s.inc j`, `s.dec j` are the
  true totals made at `j`, which no replica can read; `trueCount s` is their difference. `Reachable s`:
  finitely many steps (`Relation.ReflTransGen Next`) lead to `s` from the all-zero state. Prove:
  (1) in every reachable state, the merge of all three replicas reports exactly `trueCount s`: however
      they pulled from each other, nothing is lost or counted twice. You find the inductive invariant;
  (2) one replica alone is no bound in either direction: in some reachable state one replica reports
      more than `trueCount s` and another reports less.

GUIDE
  Entries R1–R19: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M219

-- BEGIN SPEC
-- What one replica stores: per replica `j`, the increments (`P j`) and decrements (`N j`) it has seen.
structure PNState where
  P : Fin 3 → ℕ
  N : Fin 3 → ℕ

-- The count that a replica in state `c` reports.
def value (c : PNState) : ℤ := ∑ j, (c.P j : ℤ) - ∑ j, (c.N j : ℤ)

-- Merging takes the larger number in every slot, of `P` and of `N`.
def merge (a b : PNState) : PNState := { P := a.P ⊔ b.P, N := a.N ⊔ b.N }

-- `r i`: the state of replica `i`. `inc j`, `dec j`: the true totals made at `j` (ghost: only for the proof).
structure St where
  r : Fin 3 → PNState
  inc : Fin 3 → ℕ
  dec : Fin 3 → ℕ

-- Initially nothing has been counted: every slot and every total is 0.
def zeroSt : St :=
  { r := fun _ => { P := fun _ => 0, N := fun _ => 0 }, inc := fun _ => 0, dec := fun _ => 0 }
def Init (s : St) : Prop := s = zeroSt

-- `Next s s'`: one atomic action leads from `s` to `s'`. Every action is always allowed, so no guards.
-- `incr k`, `decr k`: replica `k` counts one increment or decrement, in its own slot `k`.
-- `pull k l`: replica `k` merges in replica `l`'s state. This is one atomic read: no message is in flight.
inductive Next (s : St) : St → Prop
  | incr (k : Fin 3) :
      Next s { r := Function.update s.r k
                 { P := Function.update (s.r k).P k ((s.r k).P k + 1), N := (s.r k).N }
               inc := Function.update s.inc k (s.inc k + 1)
               dec := s.dec }
  | decr (k : Fin 3) :
      Next s { r := Function.update s.r k
                 { P := (s.r k).P, N := Function.update (s.r k).N k ((s.r k).N k + 1) }
               inc := s.inc
               dec := Function.update s.dec k (s.dec k + 1) }
  | pull (k l : Fin 3) :
      Next s { r := Function.update s.r k (merge (s.r k) (s.r l)), inc := s.inc, dec := s.dec }

-- Some run of zero or more steps leads from an initial state to `s`.
def Reachable (s : St) : Prop := ∃ s₀, Init s₀ ∧ Relation.ReflTransGen Next s₀ s

-- The merge of all three replicas: the least upper bound of their `P`s and of their `N`s.
def fullMerge (s : St) : PNState :=
  { P := Finset.univ.sup fun i => (s.r i).P, N := Finset.univ.sup fun i => (s.r i).N }

-- The true count: all increments ever made minus all decrements ever made.
def trueCount (s : St) : ℤ := ∑ j, (s.inc j : ℤ) - ∑ j, (s.dec j : ℤ)
-- END SPEC

/- SKELETON · Inv   (milestone 1: you find it)
  Say how the replicas' slots relate to the true totals. Two roles, each for `P` with `inc` and for
  `N` with `dec`:
  1. Knowledge bound: what any replica can have seen of slot `j`, against what was made at `j`.
  2. Own slot: what replica `j` itself knows about slot `j`.
  Neither role is enough for theorem (1). Role 2 alone is not even kept by every action:
     Checkpoint (`pull k l`, with role 2 only, for replica `j = k`, once `⊔` is computed):
     `max ((b✝.r k).P j) ((b✝.r l).P j) = b✝.inc j ∧ …`, and nothing is known about `(b✝.r l).P j`.
-/
-- MILESTONE (optional: change or delete; inv_of_reachable uses Inv)
def Inv (s : St) : Prop :=
  (∀ i j, (s.r i).P j ≤ s.inc j ∧ (s.r i).N j ≤ s.dec j) ∧
    ∀ j, (s.r j).P j = s.inc j ∧ (s.r j).N j = s.dec j

/- SKELETON · inv_of_reachable   (milestone 2: used by full_merge_exact)
  1. Take `hs` apart: the initial state `s₀`, `h₀ : Init s₀`, and the run `hr`:            R1
  2. Induct on the run:                                                                 R2
     Checkpoint: two goals. `refl`: `Inv s₀`. `tail`: from `hstep : Next b✝ c✝` and
     `ih : Inv b✝`, prove `Inv c✝`.
  3. `refl`: put `zeroSt` for `s₀`; then every slot and every total is 0:                 R3, simp [Inv, zeroSt]
  4. `tail`: split `ih` into your conjuncts, then one goal per action:                    R1, R4
  5. In each action, one goal per conjunct of `Inv`:                                     R5
     In each of those, fix the replica and the slot, evaluate the new state there, ask
     whether this replica is the one that moved, and finish:                             intro, R6 → R7 → R8
     For `pull`, also give `merge` to the evaluation step, and tell the last step how a
     `⊔` of functions is computed:                                                      R9
     Checkpoint (`incr k`, the bound for replica `i` at slot `j`, after R6). If your bound joins `P`
     and `N` with `∧`, so does the goal: `(… ≤ …) ∧ …`. In its `P` half, the left side is
     `(if i = k then { P := Function.update (b✝.r k).P k ((b✝.r k).P k + 1), N := (b✝.r k).N } else b✝.r i).P j`
     and the right side is `if j = k then b✝.inc k + 1 else b✝.inc j`. In its `N` half, the left side
     is the same `if`, read at `.N j`, and the right side is `b✝.dec j`.
  6. Get one action through first. The version of step 5 for `pull` also works for the other two, so
     the three actions can share one proof:                                             R4 (second example)
-/
-- MILESTONE (optional: change or delete)
theorem inv_of_reachable (s : St) (hs : Reachable s) : Inv s := by
  obtain ⟨s₀, h₀, hr⟩ := hs
  induction hr with
  | refl =>
    subst h₀
    simp [Inv, zeroSt]
  | tail _ hstep ih =>
    obtain ⟨hle, hown⟩ := ih
    -- The three actions share one proof: `merge` and `Pi.sup_apply` matter only for `pull`.
    cases hstep with
    | incr k | decr k | pull k l =>
      constructor
      · intro i j
        simp only [Function.update_apply, merge]
        -- WHY: `grind` fails on this goal until the `if` between two replica states is split.
        split_ifs <;> grind [Pi.sup_apply]
      · intro j
        -- WHY: `pull` keeps the own slot exact because `l`'s copy of it is bounded by the total (`hle`).
        simp only [Function.update_apply, merge]
        split_ifs <;> grind [Pi.sup_apply]

/- SKELETON · sup_eq_totals   (milestone 3: used twice by full_merge_exact)
  Read `f i j` as "what replica `i` knows about slot `j`" and `t j` as the true total of slot `j`.
  1. Two inequalities between functions, `Finset.univ.sup f ≤ t` and `t ≤ Finset.univ.sup f`:   R10
  2. The first: a least upper bound is below every upper bound, so take one replica `i`:    R11, intro
       ⊢ f i ≤ t
     and then one slot:                                                                 R12
  3. The second: fix a slot `j` (R12). What replica `j` knows is below the bound:          R13
       h : f j ≤ Finset.univ.sup f
     Write `t j` as `f j j`, then use `h` at slot `j`:                                   rw [← …], R12
-/
-- MILESTONE (optional: change or delete)
theorem sup_eq_totals (f : Fin 3 → Fin 3 → ℕ) (t : Fin 3 → ℕ)
    (hle : ∀ i j, f i j ≤ t j) (hown : ∀ j, f j j = t j) : Finset.univ.sup f = t := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi j
    exact hle i j
  · intro j
    have h := Finset.le_sup (f := f) (Finset.mem_univ j)
    rw [← hown j]
    exact h j

/- SKELETON · full_merge_exact
  No induction here: use the milestones. (`:=` ends the spec, so start the proof with `by`.)
  1. Get `Inv s` from milestone 2 and split it into your conjuncts:                      R1
  2. Prove, with milestone 3, that the merged slots are the true totals:                 R14, R15
       hP : (Finset.univ.sup fun i => (s.r i).P) = s.inc
       hN : (Finset.univ.sup fun i => (s.r i).N) = s.dec
  3. Replace `value`, `fullMerge` and `trueCount` by their bodies, then rewrite:         R16, rw [hP, hN]
-/
-- BEGIN SPEC
theorem full_merge_exact (s : St) (hs : Reachable s) : value (fullMerge s) = trueCount s :=
-- END SPEC
  by
    obtain ⟨hle, hown⟩ := inv_of_reachable s hs
    have hP : (Finset.univ.sup fun i => (s.r i).P) = s.inc := by
      apply sup_eq_totals
      · intro i j
        exact (hle i j).1
      · intro j
        exact (hown j).1
    have hN : (Finset.univ.sup fun i => (s.r i).N) = s.dec := by
      apply sup_eq_totals
      · intro i j
        exact (hle i j).2
      · intro j
        exact (hown j).2
    unfold value fullMerge trueCount
    rw [hP, hN]

/- SKELETON · single_replica_not_exact
  1. On paper, find a short run after which one replica has seen only an increment and another
     only a decrement. No pull is needed.
  2. Give the witnesses: the state, the replica that reports too much, the one that reports too
     little. Write the state as `_`: Lean reads it off the run that you give for `Reachable`.    R17
     The run starts at `zeroSt` (`rfl` proves `Init zeroSt`) and has one constructor of `Next`
     per step:                                                                          R18
     Checkpoint: two goals are left, `trueCount … < value …` and `value … < trueCount …`. Each
     prints the whole state, about 100 lines. Do not read or simplify them.
  3. Both compare two concrete integers:                                               R19
-/
-- BEGIN SPEC
theorem single_replica_not_exact : ∃ (s : St) (i j : Fin 3),
    Reachable s ∧ trueCount s < value (s.r i) ∧ value (s.r j) < trueCount s :=
-- END SPEC
  by
    refine ⟨_, 0, 1, ⟨zeroSt, rfl, .tail (.single (.incr 0)) (.decr 1)⟩, ?_, ?_⟩
    · decide
    · decide

end M219

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) Compare each slot with the true total of that slot. Can a replica ever know more increments
    made at `j` than were made? Which replica always knows all of them? Those two answers, for `P`
    and for `N`, are the invariant. (2) Let one replica increment and a different one decrement.
H2. (1) `Inv` has a bound for every replica and slot (`≤`), and an equation for each replica's own slot.
    Prove it by induction on the run (R1, R2), one goal per action (R4), then R5–R9. The largest known
    value of a slot is at most the total by the bound (R11), and the owner reaches it (R13).
    (2) `refine ⟨_, 0, 1, ⟨zeroSt, rfl, …⟩, ?_, ?_⟩`, where `…` is a run of two steps (R17, R18).
H3. `Inv s` is `(∀ i j, (s.r i).P j ≤ s.inc j ∧ (s.r i).N j ≤ s.dec j) ∧
      ∀ j, (s.r j).P j = s.inc j ∧ (s.r j).N j = s.dec j`.
    Each conjunct of each action: `intro`, `simp only [Function.update_apply, merge]`, then
    `split_ifs <;> grind [Pi.sup_apply]`. The run in (2): `.tail (.single (.incr 0)) (.decr 1)`.
-/
