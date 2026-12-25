/- M220 | OR-set: fresh tags make a concurrent add win | 15-20 min | distributed, CRDT, OR-set, state machine, Relation.ReflTransGen, inductive invariant, Finset, Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Function.update_apply, split, grind, mathlib [R44]
GOAL
  A set of elements of type `α` is replicated on three replicas, `Fin 3 = {0, 1, 2}`. In an OR-set
  (observed-remove set) every add gets a new number, its *tag*, and a replica `r` keeps two finite sets
  (type `Finset`) of entries `(x, t)` (element, tag): `r.adds`, the entries added, and `r.rems`, the
  entries removed (the *tombstones*). `lookup x r`, "x is in the set", means that some entry of `x` is
  in `r.adds` and not in `r.rems`. A state `s` has the replicas `s.rep` and the next unused tag
  `s.clock`. One atomic step `Next s s'` is one of:
    `addAt s i x`       replica `i` adds `x` with tag `s.clock`, and the clock goes up by 1;
    `removeAt s i x`    replica `i` tombstones the entries of `x` that it has in its own `adds`;
    `mergeInto s i j`   replica `i` unions the state of replica `j` into its own, set by set. It reads
                        `j`'s current state directly: there is no message channel.
  `Reachable s`: finitely many steps lead to `s` from a state with clock 0 and empty replicas.
  Prove that a concurrent add wins: from any reachable state, if replica `i` adds `x`, then another
  replica `j` removes `x` without having seen that add, and then `i` merges `j`'s state, `x` is still in
  the set at `i`. The theorem is about these three steps in a row, with no other step in between.

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M220

-- BEGIN SPEC
-- One replica's state: the entries `(x, t)` it knows were added, and those it knows were removed.
structure ORSet (α : Type) where
  adds : Finset (α × ℕ)
  rems : Finset (α × ℕ)

-- `x` is in the set: some entry of `x` was added and is not tombstoned.
def lookup {α : Type} (x : α) (r : ORSet α) : Prop := ∃ t, (x, t) ∈ r.adds ∧ (x, t) ∉ r.rems

-- Add `x` with tag `t`.
def add {α : Type} [DecidableEq α] (x : α) (t : ℕ) (r : ORSet α) : ORSet α :=
  { adds := insert (x, t) r.adds, rems := r.rems }

-- Remove `x`: tombstone every entry of `x` that this replica has seen, and no other.
def remove {α : Type} [DecidableEq α] (x : α) (r : ORSet α) : ORSet α :=
  { adds := r.adds, rems := r.rems ∪ r.adds.filter (fun p => p.1 = x) }

-- Merge two states: union the added entries, and union the tombstones.
def merge {α : Type} [DecidableEq α] (a b : ORSet α) : ORSet α :=
  { adds := a.adds ∪ b.adds, rems := a.rems ∪ b.rems }

-- The system: three replicas, and the next unused tag. One global counter stands for any scheme that
-- never issues a tag twice (in practice a tag is a pair: replica name, local counter).
structure St (α : Type) where
  rep : Fin 3 → ORSet α
  clock : ℕ

-- The state after replica `i` adds `x` with the next unused tag.
def addAt {α : Type} [DecidableEq α] (s : St α) (i : Fin 3) (x : α) : St α :=
  { rep := Function.update s.rep i (add x s.clock (s.rep i)), clock := s.clock + 1 }

-- The state after replica `i` removes `x`.
def removeAt {α : Type} [DecidableEq α] (s : St α) (i : Fin 3) (x : α) : St α :=
  { rep := Function.update s.rep i (remove x (s.rep i)), clock := s.clock }

-- The state after replica `i` merges the state of replica `j` into its own. There is no channel: the
-- atomic read of `j` stands for a message with `j`'s state (an older copy would hold fewer entries).
def mergeInto {α : Type} [DecidableEq α] (s : St α) (i j : Fin 3) : St α :=
  { rep := Function.update s.rep i (merge (s.rep i) (s.rep j)), clock := s.clock }

-- Initially no tag is used and every replica is empty.
def Init {α : Type} (s : St α) : Prop :=
  s.clock = 0 ∧ ∀ i, (s.rep i).adds = ∅ ∧ (s.rep i).rems = ∅

-- `Next s s'`: one atomic action leads from `s` to `s'`. No action has a guard.
inductive Next {α : Type} [DecidableEq α] (s : St α) : St α → Prop
  | add (i : Fin 3) (x : α) : Next s (addAt s i x)
  | remove (i : Fin 3) (x : α) : Next s (removeAt s i x)
  | merge (i j : Fin 3) : Next s (mergeInto s i j)

-- Some run of zero or more steps leads from an initial state to `s`.
def Reachable {α : Type} [DecidableEq α] (s : St α) : Prop :=
  ∃ s₀, Init s₀ ∧ Relation.ReflTransGen Next s₀ s
-- END SPEC

/- SKELETON · Inv   (milestone 1: the inductive invariant; replace `sorry` by a statement about `s`)
  It must hold in the initial state, survive each of the three actions (`inv_of_reachable`), and be
  strong enough for `concurrent_add_wins`. Its role: it relates the tags the replicas hold to the clock.
  1. Do steps 1-3 of `concurrent_add_wins` first. The state you reach there lists what the theorem
     needs to know about one single tag.
  2. That alone is not inductive: `addAt` moves the clock on to the next tag. Find a statement about
     every entry that a replica holds, which gives step 1's facts and which `addAt` keeps true.     W2
  3. One replica set feeds the other: `remove` copies entries from `adds` into `rems`. So speak
     about both.
  Shape: `∀ (k : Fin 3) (p : α × ℕ), … → …`, with `p.2` for the tag of the entry `p`.
-/
-- MILESTONE (optional: change or delete; inv_of_reachable uses Inv)
def Inv {α : Type} (s : St α) : Prop :=
  ∀ (k : Fin 3) (p : α × ℕ), p ∈ (s.rep k).adds ∨ p ∈ (s.rep k).rems → p.2 < s.clock

/- SKELETON · inv_of_reachable   (milestone 2)
  1. Take `hs` apart: the initial state `s₀`, `h₀ : Init s₀`, and the run `hr`                R1
  2. Induct on the run                                                                       R2
     Checkpoint: two goals. `refl`: `Inv s₀`. `tail`: from `hstep : Next b✝ c✝` and
     `ih : Inv b✝`, prove `Inv c✝`.
  3. `refl`: split `h₀` (R1), fix a replica and an entry, and see that no entry is there     R3 → R4
     (R12 can replace R4)
  4. `tail`: one goal per action                                                             R5
     Checkpoint: `Inv (addAt b✝ i x)`, `Inv (removeAt b✝ i x)`, `Inv (mergeInto b✝ i j)`.
  5. In each of the three:
       fix a replica `k` and an entry `p`, with `hp`: replica `k` holds `p`                  R3
       take the old invariant at `p` for `k`, and in `mergeInto` also for `j`                R6
       evaluate the new state at `k`, in `hp` and in the goal                                R7
       split on whether `k` is the replica that moved                                        R8
       in the "moved" case, unfold the set operation in `hp`: `add`, `remove` or `merge`.
       `grind` needs that. The membership lemmas, in the same call, only make `hp` readable  R9–R11
       finish both cases                                                                     R12
     Checkpoint (`add i x`, "moved" case, after R9; `hp` if `Inv` speaks about both sets):
     `hp : (p = (x, b✝.clock) ∨ p ∈ (b✝.rep i).adds) ∨ p ∈ (b✝.rep i).rems`
-/
-- MILESTONE (optional: change or delete)
theorem inv_of_reachable {α : Type} [DecidableEq α] (s : St α) (hs : Reachable s) : Inv s := by
  obtain ⟨s₀, h₀, hr⟩ := hs
  induction hr with
  | refl =>
    obtain ⟨hc, he⟩ := h₀
    intro k p hp
    simp [he] at hp
  | tail _ hstep ih =>
    cases hstep with
    | add i x =>
      intro k p hp
      have hk := ih k p
      simp only [addAt, Function.update_apply] at hp ⊢
      split at hp
      · simp only [add, Finset.mem_insert] at hp
        grind
      · grind
    | remove i x =>
      intro k p hp
      have hk := ih k p
      simp only [removeAt, Function.update_apply] at hp ⊢
      split at hp
      · -- WHY: a new tombstone comes from `adds`, so the invariant must cover `adds` too.
        simp only [remove, Finset.mem_union, Finset.mem_filter] at hp
        grind
      · grind
    | merge i j =>
      intro k p hp
      have hk := ih k p
      have hj := ih j p
      simp only [mergeInto, Function.update_apply] at hp ⊢
      split at hp
      · simp only [merge, Finset.mem_union] at hp
        grind
      · grind

/- SKELETON · concurrent_add_wins
  No induction here: use the milestones above.
  1. `hinv : Inv s`, from `inv_of_reachable`                                                 have
  2. `lookup` is an `∃`: give the tag of the entry that survives. One goal says that the
     entry was added, one that it is not tombstoned                                          R13
  3. Compute both goals: unfold the three actions and the three set operations. The replica
     that `removeAt` changes is not `i`; tell `simp` so in both directions                    R14
     Checkpoint: the first goal is closed. The second is
     ⊢ (x, s.clock) ∉ (s.rep i).rems ∧ (x, s.clock) ∉ (s.rep j).rems ∧ (x, s.clock) ∉ (s.rep j).adds
  4. The invariant of `s` at this entry, for replica `i` and for replica `j`                 R6 twice
  5. Finish                                                                                  R12
-/
-- BEGIN SPEC
theorem concurrent_add_wins {α : Type} [DecidableEq α] (s : St α) (hs : Reachable s)
    (i j : Fin 3) (hij : i ≠ j) (x : α) :
    lookup x ((mergeInto (removeAt (addAt s i x) j x) i j).rep i) :=
-- END SPEC
  by
    have hinv := inv_of_reachable s hs
    refine ⟨s.clock, ?_, ?_⟩
    · simp [mergeInto, removeAt, addAt, merge, remove, add, hij]
    · simp [mergeInto, removeAt, addAt, merge, remove, add, hij, hij.symm]
      have h₁ := hinv i (x, s.clock)
      have h₂ := hinv j (x, s.clock)
      grind

end M220

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Which entry of `x` survives? The one replica `i` has just added. Replica `j` could only have
    tombstoned it by knowing its tag, and that tag had never been used. "Never used" is a fact about
    all runs that lead to `s`, so it needs an invariant.
H2. Do the last theorem first, with the tag `s.clock` as witness (R13) and
    `simp [mergeInto, removeAt, addAt, merge, remove, add, hij, hij.symm]` (R14). What is left says that
    no replica holds the tag `s.clock`. As an invariant that is too weak: after an `add` the clock is
    `s.clock + 1`, and nothing rules that tag out. Compare every tag held with the clock by an
    inequality, for `adds` and for `rems` (W2 does the same on a toy).
H3. `Inv s` is `∀ (k : Fin 3) (p : α × ℕ), p ∈ (s.rep k).adds ∨ p ∈ (s.rep k).rems → p.2 < s.clock`.
    Action `add i x`: `intro k p hp`, `have hk := ih k p`,
    `simp only [addAt, Function.update_apply] at hp ⊢`, `split at hp`; in the first case
    `simp only [add, Finset.mem_insert] at hp` (unfolding `add` is the part that `grind` needs);
    `grind` finishes both. `merge i j` also needs `ih j p`.
    Last step of `concurrent_add_wins`: `have h₁ := hinv i (x, s.clock)`,
    `have h₂ := hinv j (x, s.clock)`, `grind`.
-/
