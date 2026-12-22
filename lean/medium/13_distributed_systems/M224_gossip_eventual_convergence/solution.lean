/- M224 | Fair gossip makes CRDT replicas converge | 20 min | distributed, CRDT, gossip, liveness, trace, fairness, eventual convergence, SemilatticeSup, ⊔, Nat.le_induction, Function.update, split_ifs, Finset.sup, choose, le_antisymm, mathlib
GOAL
  `n` replicas, numbered by `Fin n`, each hold a copy of one CRDT (conflict-free replicated data type).
  States have a type `α` with an order `≤` ("has seen no more than"), a least state `⊥`, and a merge
  `a ⊔ b`, the least state above `a` and `b`. Updates have stopped and the replicas only gossip. Time is a
  step number `t : ℕ`. `σ t i` is the state of replica `i` at time `t`, so `σ` is a trace, an infinite run.
  `sch t = (i, j)` says that at step `t` replica `i` pushes its state to replica `j`, which merges it into
  its own; all other replicas keep their state (`IsGossip`). Every scheduled push arrives, in one atomic
  step; a push that the network loses is simply left out of the schedule `sch`. A push from a replica to
  itself changes nothing and serves as an idle step. The schedule is fair (`IsFair`): for any two
  different replicas `i`, `j`, the push from `i` to `j` happens at least once.
  Prove eventual convergence: from some time `T` on, every replica holds the join of all the initial
  states, `Finset.univ.sup (σ 0)` (the least state above every `σ 0 i`), and never leaves it. This is the
  liveness half of a CRDT: merging in any order is safe, and fair gossip makes the replicas agree.

GUIDE
  Entries R1–R17: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M224

-- BEGIN SPEC
-- One gossip step per time unit: with `sch t = (i, j)`, replica `j` merges the state of replica `i`
-- into its own, and nobody else changes. `(sch t).1` is the sender `i`, `(sch t).2` the receiver `j`.
def IsGossip {n : ℕ} {α : Type} [SemilatticeSup α]
    (σ : ℕ → Fin n → α) (sch : ℕ → Fin n × Fin n) : Prop :=
  ∀ t, σ (t + 1) = Function.update (σ t) (sch t).2 (σ t (sch t).2 ⊔ σ t (sch t).1)

-- Fairness: every replica pushes to every other replica at some time. Once is enough, because no
-- new updates arrive.
def IsFair {n : ℕ} (sch : ℕ → Fin n × Fin n) : Prop :=
  ∀ i j, i ≠ j → ∃ t, sch t = (i, j)
-- END SPEC

-- MILESTONE (optional: change or delete)
/- SKELETON · gossip_mono   (MILESTONE: a replica never forgets; gossip_converges uses it twice)
  1. Induct on `t`, starting at `s` instead of 0:                           R1
       Checkpoint:  case base   ⊢ σ s i ≤ σ s i
                    case succ   ih : σ s i ≤ σ t i
                                ⊢ σ s i ≤ σ (t + 1) i
  2. base: both sides are the same:                                         R2
  3. succ: replace the state at `t + 1` by what the step computes:          R3 → R4
       ⊢ σ s i ≤ if i = (sch t).2 then σ t (sch t).2 ⊔ σ t (sch t).1 else σ t i
     Is `i` the receiver of step `t`? One goal per answer:                  R5
       yes, hi : i = (sch t).2    write `i` for the receiver, then `ih`
                                  bounds the left part of the merge:        rw [← hi], R6
       no                         the goal is `ih`
-/
theorem gossip_mono {n : ℕ} {α : Type} [SemilatticeSup α] {σ : ℕ → Fin n → α}
    {sch : ℕ → Fin n × Fin n} (hstep : IsGossip σ sch) {s t : ℕ} (hst : s ≤ t) (i : Fin n) :
    σ s i ≤ σ t i := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t hst ih =>
    rw [hstep t, Function.update_apply]
    split_ifs with hi
    · rw [← hi]
      exact le_sup_of_le_left ih
    · exact ih

-- MILESTONE (optional: change or delete)
/- SKELETON · gossip_le_join   (MILESTONE: no replica ever holds more than the join)
  1. Induct on `t`, for all replicas at once, because a merge involves two: R7
       Checkpoint:  case zero   ⊢ σ 0 i ≤ Finset.univ.sup (σ 0)
                    case succ   ih : ∀ (i : Fin n), σ t i ≤ Finset.univ.sup (σ 0)
                                ⊢ σ (t + 1) i ≤ Finset.univ.sup (σ 0)
  2. zero: one of the states is below the join of all of them:              R8
  3. succ: compute the step and split on the receiver, as in gossip_mono:   R3 → R4 → R5
       receiver    ⊢ σ t (sch t).2 ⊔ σ t (sch t).1 ≤ Finset.univ.sup (σ 0)
                   both parts of the merge are below it:                    R9, `ih` twice
       others      `ih`
-/
theorem gossip_le_join {n : ℕ} {α : Type} [SemilatticeSup α] [OrderBot α] {σ : ℕ → Fin n → α}
    {sch : ℕ → Fin n × Fin n} (hstep : IsGossip σ sch) (t : ℕ) (i : Fin n) :
    σ t i ≤ Finset.univ.sup (σ 0) := by
  -- WHY `generalizing i`: the merge needs the bound for the sender as well as for the receiver.
  induction t generalizing i with
  | zero => exact Finset.le_sup (Finset.mem_univ i)
  | succ t ih =>
    rw [hstep t, Function.update_apply]
    split_ifs with hi
    · apply sup_le
      · exact ih _
      · exact ih _
    · exact ih i

/- SKELETON · gossip_converges
  No induction here: use the two milestones.
  1. First the "eventually" fact, for one pair p = (sender, receiver):
       hreach : ∀ p : Fin n × Fin n, ∃ t, σ 0 p.1 ≤ σ t p.2
     Fix `p`. Are its two replicas the same?                                intro p, R10
       hp : p.1 = p.2     time 0 will do:                                   refine ⟨0, ?_⟩, rw [hp]
       hp : ¬p.1 = p.2    `hfair` gives the time `t` of the push:           R11
                            ht : sch t = (p.1, p.2)
                          The receiver has merged it one step later, at `t + 1`:
                                                                            refine ⟨t + 1, ?_⟩
                          compute that step:                                R3, rw [ht], R12
                            ⊢ σ 0 p.1 ≤ σ t (p.1, p.2).2 ⊔ σ t (p.1, p.2).1
                          the right part of the merge is enough:            R6
                          and that is gossip_mono from 0 to `t`
  2. Turn `hreach` into a function `τ` that gives a time for each pair:     R13
       hτ : ∀ (p : Fin n × Fin n), σ 0 p.1 ≤ σ (τ p) p.2
  3. The answer `T` is the latest of these finitely many times:             refine ⟨Finset.univ.sup τ, ?_⟩
     Name the time, its bound and the replica:                              R14
       ht : t ≥ Finset.univ.sup τ
       ⊢ σ t j = Finset.univ.sup (σ 0)
  4. Two inequalities:                                                      R15
       first     gossip_le_join
       second    fix one initial state, that of replica `i`:                R16, R14
                   ⊢ σ 0 i ≤ σ t j
                 the push from `i` to `j` is over by time `t`:              R8, R17
                   hle : τ (i, j) ≤ t
                 so it was in the state of `j` at time `τ (i, j)`, and `j`
                 has not forgotten it:                                      R17 with hτ, gossip_mono
-/
-- BEGIN SPEC
theorem gossip_converges {n : ℕ} {α : Type} [SemilatticeSup α] [OrderBot α]
    (σ : ℕ → Fin n → α) (sch : ℕ → Fin n × Fin n) (hstep : IsGossip σ sch) (hfair : IsFair sch) :
    ∃ T, ∀ t ≥ T, ∀ j, σ t j = Finset.univ.sup (σ 0) :=
-- END SPEC
  by
    have hreach : ∀ p : Fin n × Fin n, ∃ t, σ 0 p.1 ≤ σ t p.2 := by
      intro p
      by_cases hp : p.1 = p.2
      · refine ⟨0, ?_⟩
        rw [hp]
      · obtain ⟨t, ht⟩ := hfair p.1 p.2 hp
        refine ⟨t + 1, ?_⟩
        rw [hstep t, ht, Function.update_self]
        exact le_sup_of_le_right (gossip_mono hstep (Nat.zero_le t) p.1)
    choose τ hτ using hreach
    refine ⟨Finset.univ.sup τ, ?_⟩
    intro t ht j
    apply le_antisymm
    · exact gossip_le_join hstep t j
    · apply Finset.sup_le
      intro i _
      have hle : τ (i, j) ≤ t := le_trans (Finset.le_sup (Finset.mem_univ (i, j))) ht
      exact le_trans (hτ (i, j)) (gossip_mono hstep hle j)

end M224

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Fairness gives one time per pair of replicas, and the theorem wants one time for all of them. What
    lets you wait for the last pair without losing what the first pairs achieved? A replica's state only
    grows. And why does a replica not grow past the join? Prove these two facts first.
H2. Both milestones: induction on the time (R1, R7), then `rw [hstep t]`, `Function.update_apply` and
    `split_ifs` (R3–R5). Main theorem: `hreach` for one pair (R10–R12), `choose` (R13), and
    `T := Finset.univ.sup τ`. Then `le_antisymm` (R15), `Finset.sup_le` (R16), and `Finset.le_sup` (R8) for
    `τ (i, j) ≤ T`.
H3. After `choose τ hτ using hreach`: `refine ⟨Finset.univ.sup τ, ?_⟩`, `intro t ht j`, `apply le_antisymm`.
    In the second goal, after `apply Finset.sup_le` and `intro i _`:
    `have hle : τ (i, j) ≤ t := le_trans (Finset.le_sup (Finset.mem_univ (i, j))) ht`, and then chain
    `hτ (i, j)` with `gossip_mono hstep hle j`.
-/
