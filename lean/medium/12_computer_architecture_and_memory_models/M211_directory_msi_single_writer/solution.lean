/- M211 | Directory MSI keeps a single writer | 10-15 min | cache coherence, MSI, directory protocol, state machine, inductive invariant, counterexample to induction, Relation.ReflTransGen, induction, cases, if-then-else, Option, Fin n, grind, mathlib
GOAL
  `n` caches may each hold a copy of one memory block. In the MSI protocol a copy is in one of three
  states: `M` (modified: this cache may write), `S` (shared: read only), `I` (invalid: no copy). A
  directory records who holds the block: the `owner`, which is the cache in `M`, if any, and the
  `sharers`. A request looks only at the directory, never at the other caches.
  `DStep s s'`: one request leads from the state `s` to `s'`. `Relation.ReflTransGen DStep (init n) s`:
  zero or more requests lead from the start (no copies, empty directory) to `s`.
  `SWMR s` (single writer, multiple readers): if a cache is in `M`, every other cache is in `I`. Prove
  (1) `SWMR` alone is not inductive: from some state where it holds, a request breaks it;
  (2) the stronger `Inv`, which ties the directory to the caches, is kept by every request;
  (3) `SWMR` holds in every reachable state, for every `n`. So no run reaches the state in (1).
  Model: each request, with all its invalidations, is one atomic step. No message is lost,
  delayed or reordered, and no component crashes. The data in the block are not modeled.
BANNED: bv_decide

GUIDE
  Entries R1–R10: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Logic.Relation

namespace M211

-- BEGIN SPEC
-- The state of one cache's copy: modified, shared, or invalid (no copy).
inductive MSI
  | M
  | S
  | I
  deriving DecidableEq

-- `st i`: the state of cache `i`. `owner` and `sharers`: the directory's record of who holds the block.
structure Sys (n : Nat) where
  st : Fin n → MSI
  owner : Option (Fin n)
  sharers : Fin n → Bool

-- The start: no cache has a copy, and the directory is empty.
def init (n : Nat) : Sys n := { st := fun _ => .I, owner := none, sharers := fun _ => false }

-- Cache `i` asks to read. The owner, if there is one, drops to `S`. Then `i` and the old owner are sharers.
def getS {n : Nat} (i : Fin n) (s : Sys n) : Sys n where
  st j := if j = i ∨ s.owner = some j then .S else s.st j
  owner := none
  sharers j := if j = i ∨ s.owner = some j then true else s.sharers j

-- Cache `i` asks to write. The directory invalidates the caches that it has on record, and only those.
def getM {n : Nat} (i : Fin n) (s : Sys n) : Sys n where
  st j := if j = i then .M else if s.sharers j = true ∨ s.owner = some j then .I else s.st j
  owner := some i
  sharers _ := false

-- Cache `i` gives up its copy and tells the directory.
def evict {n : Nat} (i : Fin n) (s : Sys n) : Sys n where
  st j := if j = i then .I else s.st j
  owner := if s.owner = some i then none else s.owner
  sharers j := if j = i then false else s.sharers j

-- `DStep s s'`: one request leads from `s` to `s'`. The guard `h` says that cache `i` needs the request.
inductive DStep {n : Nat} (s : Sys n) : Sys n → Prop
  | getS (i : Fin n) (h : s.st i = .I) : DStep s (getS i s)
  | getM (i : Fin n) (h : s.st i ≠ .M) : DStep s (getM i s)
  | evict (i : Fin n) : DStep s (evict i s)

-- Single writer, multiple readers: next to a cache in `M`, every other cache is in `I`.
def SWMR {n : Nat} (s : Sys n) : Prop := ∀ i j, i ≠ j → s.st i = .M → s.st j = .I

-- The directory agrees with the caches: the owner is exactly the cache in `M`, every cache in `S` is
-- on record as a sharer, and while there is an owner no cache is in `S`.
def Inv {n : Nat} (s : Sys n) : Prop :=
  (∀ j, s.st j = .M ↔ s.owner = some j) ∧
  (∀ j, s.st j = .S → s.sharers j = true) ∧
  (∀ o, s.owner = some o → ∀ j, s.st j ≠ .S)
-- END SPEC

/- SKELETON · swmr_not_inductive
  1. On paper: two caches, 0 and 1. Find a state `w` where `SWMR` holds but the directory is wrong
     about some cache, and a request that then leaves a writer next to another copy. No run reaches
     `w`, and that is the point: `SWMR w` does not say that the directory is right.
  2. Give `w` and the request; Lean computes the next state from the request                  R1
     Checkpoint: three goals, `SWMR w`, the guard of the request, and `¬SWMR (… w)` for the new state.
  3. Close each by computation, naming the definitions                                        R2
-/
-- BEGIN SPEC
theorem swmr_not_inductive : ∃ s s' : Sys 2, SWMR s ∧ DStep s s' ∧ ¬ SWMR s' :=
-- END SPEC
  by
    -- WHY: cache 0 is in `M` but the directory does not know it, so `getM 1` does not invalidate it.
    refine ⟨{ st := fun j => if j = 0 then .M else .I, owner := none, sharers := fun _ => false },
      _, ?_, .getM 1 ?_, ?_⟩ <;> simp [SWMR, getM]

/- SKELETON · inv_step
  1. One goal per request                                                                     R3
     Checkpoint: `Inv (getS i s)`, `Inv (getM i s)`, `Inv (evict i s)`; the first two have their
     guard in the context. `hinv : Inv s` stays there too.
  2. One goal per clause of `Inv`, so nine in all                                             R4
     Checkpoint, the first one for `getM`:
     `⊢ ∀ (j : Fin n), (getM i s).st j = MSI.M ↔ (getM i s).owner = some j`
  3. Close all nine from `hinv` and the definitions                                           R5
     To see why one of them holds, evaluate the new state and split its `if`s by hand          R6, R7
-/
-- BEGIN SPEC
theorem inv_step {n : Nat} (s s' : Sys n) (hinv : Inv s) (hstep : DStep s s') : Inv s' :=
-- END SPEC
  by
    cases hstep <;> refine ⟨?_, ?_, ?_⟩ <;> grind [Inv, getS, getM, evict]

/- SKELETON · swmr
  1. Prove `hinv : Inv s` first, by induction on the run `hr`                                 R8
     Checkpoint: two goals. `refl`: `Inv (init n)`. `tail`: from `hstep : DStep b✝ c✝` and
     `ih : Inv b✝`, prove `Inv c✝`.
     `refl`: by computation                                                                   R9
     `tail`: this is `inv_step`
  2. Now `SWMR s` follows from `Inv s`, with no second induction. Introduce the two caches and
     the two hypotheses                                                                       intro
     Checkpoint: `hij : i ≠ j`, `hi : s.st i = MSI.M ⊢ s.st j = MSI.I`
  3. Split on the state of cache `j`, and keep the equation                                   R10
     Checkpoint: three goals. The first is `hj : s.st j = MSI.M ⊢ MSI.M = MSI.I`.
  4. Close each from `Inv`: `M` and `S` are impossible, by different clauses                  R5
-/
-- BEGIN SPEC
theorem swmr {n : Nat} (s : Sys n) (hr : Relation.ReflTransGen DStep (init n) s) : SWMR s :=
-- END SPEC
  by
    have hinv : Inv s := by
      induction hr with
      | refl => simp [Inv, init]
      | tail _ hstep ih => exact inv_step _ _ ih hstep
    intro i j hij hi
    cases hj : s.st j <;> grind [Inv]

end M211

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) A request changes only the requester and the caches on the directory's record. So look for a
    copy that the directory does not know about. (2) Cut the goal into small ones, first by request and
    then by clause. (3) Induction on `SWMR` gets stuck, by (1). Induct on `Inv`.
H2. (1) Cache 0 is in `M`, but the directory is empty. Then cache 1 asks for a copy (R1, R2).
    (2) `cases`, then `refine` with three `?_`, then `grind` with the names of the invariant and the
    three requests (R3, R4, R5).
    (3) `have hinv : Inv s := by`, then R8 and R9. After `intro i j hij hi`, `grind` still fails until
    you split on `s.st j` (R10): it does not try the three states by itself.
H3. (1) `refine ⟨{ st := fun j => if j = 0 then .M else .I, owner := none, sharers := fun _ => false },
    _, ?_, .getM 1 ?_, ?_⟩`, then `simp [SWMR, getM]` on all three goals.
    (2) `cases hstep <;> refine ⟨?_, ?_, ?_⟩ <;> grind [Inv, getS, getM, evict]`.
    (3) `cases hj : s.st j <;> grind [Inv]`.
-/
