/- H228 | BFS layers decide reachability in a finite configuration space | 45-75 min | planning, breadth-first search, Relation.ReflTransGen, induction on a relation, Finset.biUnion, Finset.card, pigeonhole, decide, mathlib
GOAL
  A robot moves in a finite set `σ` of *configurations*. `nbr x` is the finite set of configurations it can move to
  from `x` in one step; moves need not be reversible. `Reach nbr s0 s` says that some finite sequence of moves leads
  from the start `s0` to `s`. *Breadth-first search* computes layers: layer 0 is `{s0}`, and layer `k + 1` is layer `k`
  together with every neighbor of a member of layer `k`. `Fintype.card σ` is the number of configurations.
  Prove that `s` is reachable exactly when it is in layer number `Fintype.card σ`: the planner finds a goal whenever
  one is reachable, and that many rounds are always enough. Then let the planner decide two 4×4 maps: a full wall in
  column 2 separates the corners `(0, 0)` and `(3, 3)`, and one open door in it connects them.
  The model: a known, fixed map; a cell is `(row, column)`; one move goes one cell up, down, left or right.

GUIDE
  Entries R1–R26: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H228

-- BEGIN SPEC
/-- `Reach nbr s0 s`: zero or more moves lead from `s0` to `s`. One move goes from `x` to some `y ∈ nbr x`. -/
def Reach {σ : Type} (nbr : σ → Finset σ) (s0 : σ) : σ → Prop :=
  Relation.ReflTransGen (fun x y => y ∈ nbr x) s0

/-- The set that breadth-first search has found after `k` rounds. -/
def layer {σ : Type} [DecidableEq σ] (nbr : σ → Finset σ) (s0 : σ) : ℕ → Finset σ
  | 0 => {s0}
  | k + 1 => layer nbr s0 k ∪ (layer nbr s0 k).biUnion nbr
-- END SPEC

/- SKELETON · layer_mono   (milestone 1: layers only grow; used by milestone 3 and the theorem)
  Replace the `sorry` by tactics, here and in every milestone.
  1. Induction on the hypothesis `h : k ≤ j`:                                 R2
  2. `j` is `k`: a set is a subset of itself:                                 R4
  3. From `m` to `m + 1`: unfold the larger layer once:                       R3
       checkpoint: ⊢ layer nbr s0 k ⊆ layer nbr s0 m ∪ (layer nbr s0 m).biUnion nbr
       (Lean prints `m✝` for `m` as long as you give it no name)
     then go through layer `m`:                                               R4 → R5
  `try?` also proves this milestone, and milestone 4 once milestone 3 stands above it. It fails on milestones 2 and 3
  and on the three theorems. The steps by hand are a rehearsal for milestone 2.
-/
-- MILESTONE (optional: change or delete)
theorem layer_mono {σ : Type} [DecidableEq σ] (nbr : σ → Finset σ) (s0 : σ) {k j : ℕ} (h : k ≤ j) :
    layer nbr s0 k ⊆ layer nbr s0 j := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    rw [layer]
    exact ih.trans Finset.subset_union_left

/- SKELETON · layer_sound   (milestone 2: BFS finds only reachable configurations; used by the theorem)
  W1 has the same shape.
  1. Induction on `k`, BEFORE you introduce `s`:                              R1
  2. Layer 0: read the membership as an equation and substitute it:           R3 → R6
     the empty sequence of moves is enough:                                   R10
  3. Layer `k + 1`: read what the membership says:                            R3 → R7 → R8
       hs : s ∈ layer nbr s0 k ∨ ∃ a ∈ layer nbr s0 k, s ∈ nbr a
     Two cases:                                                               R9
       a. `s` was there before:                                               the induction hypothesis
       b. `s` is a neighbor of an earlier `x`: reach `x`, then one move:      R11
-/
-- MILESTONE (optional: change or delete)
theorem layer_sound {σ : Type} [DecidableEq σ] (nbr : σ → Finset σ) (s0 : σ) (k : ℕ) :
    ∀ s ∈ layer nbr s0 k, Reach nbr s0 s := by
  induction k with
  | zero =>
    intro s hs
    rw [layer, Finset.mem_singleton] at hs
    subst hs
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro s hs
    rw [layer, Finset.mem_union, Finset.mem_biUnion] at hs
    rcases hs with hs | ⟨x, hx, hxs⟩
    · exact ih s hs
    · exact Relation.ReflTransGen.tail (ih x hx) hxs

/- SKELETON · layer_grows   (milestone 3: the search has stopped, or every round so far found something new)
  Used by milestone 4. `A.card` is the number of elements of `A`.
  1. Induction on `k`:                                                        R1
  2. `k = 0`: which side of the `∨` is always true? Choose it, then compute:  R12 → R3 → R13
       checkpoint: ⊢ 0 < 1                                                    R20
  3. `k + 1`: did round `k + 1` find something?                               R14
       heq : layer nbr s0 (k + 1) = layer nbr s0 k      (or its negation)
     a. No. Then round `k + 2` finds nothing either:                          R12
          unfold it, replace layer `k + 1` by layer `k`, and fold it back     R3 → rw [heq] → R16
          checkpoint: ⊢ layer nbr s0 k.succ = layer nbr s0 k
     b. Yes:                                                                  R12
          hlt : k < (layer nbr s0 k).card                                     R15
          hss : layer nbr s0 k ⊂ layer nbr s0 (k + 1)                         milestone 1 with `Nat.le_succ k`, R17
          hcard : (layer nbr s0 k).card < (layer nbr s0 (k + 1)).card         R18
        Write out the types of `hss` and `hcard` as above. Then linear
        arithmetic finishes (W2):                                             R20
-/
-- MILESTONE (optional: change or delete)
theorem layer_grows {σ : Type} [DecidableEq σ] (nbr : σ → Finset σ) (s0 : σ) (k : ℕ) :
    layer nbr s0 (k + 1) = layer nbr s0 k ∨ k < (layer nbr s0 k).card := by
  induction k with
  | zero =>
    right
    rw [layer, Finset.card_singleton]
    omega
  | succ k ih =>
    by_cases heq : layer nbr s0 (k + 1) = layer nbr s0 k
    · left
      rw [layer, heq, ← layer]
      exact heq
    · right
      have hlt : k < (layer nbr s0 k).card := ih.resolve_left heq
      have hss : layer nbr s0 k ⊂ layer nbr s0 (k + 1) :=
        (layer_mono nbr s0 (Nat.le_succ k)).ssubset_of_ne (Ne.symm heq)
      have hcard : (layer nbr s0 k).card < (layer nbr s0 (k + 1)).card := Finset.card_lt_card hss
      omega

/- SKELETON · layer_saturates   (milestone 4: after `Fintype.card σ` rounds the search has stopped)
  Used by the theorem. This is the pigeonhole step.
  1. Milestone 3 for one well chosen `k` gives two cases:                     R9
  2. The search has stopped: this is the goal.
  3. Otherwise a layer has more elements than `σ`. That is impossible:        R19 → R20
-/
-- MILESTONE (optional: change or delete)
theorem layer_saturates {σ : Type} [Fintype σ] [DecidableEq σ] (nbr : σ → Finset σ) (s0 : σ) :
    layer nbr s0 (Fintype.card σ + 1) = layer nbr s0 (Fintype.card σ) := by
  rcases layer_grows nbr s0 (Fintype.card σ) with h | h
  · exact h
  · have hle := Finset.card_le_univ (layer nbr s0 (Fintype.card σ))
    omega

/- SKELETON · bfs_complete   (after the milestones)
  Replace the `sorry` by `by` and indented tactics.
  1. Two directions, in the order of steps 2 and 3:                           R21
  2. First goal, from path to layer: induction on the path (W3):              R22
     a. No moves. `s0` is in layer 0, and so in every later layer:            milestone 1 with `Nat.zero_le _`, R23
          checkpoint: ⊢ s0 ∈ layer nbr s0 0                                   R3 → R6
     b. A path to `x`, then one move from `x` to `y`:
          hxy : y ∈ nbr x
          ih : x ∈ layer nbr s0 (Fintype.card σ)
        `y` is certainly in the NEXT layer. Milestone 4, right to left, turns
        the goal into that; then unfold the next layer:                       rw [← …] → R3
          checkpoint: ⊢ y ∈ layer nbr s0 (Fintype.card σ) ∪ (layer nbr s0 (Fintype.card σ)).biUnion nbr
        Choose the right part of the union and give the witness:              R24 → R8 → R25
  3. Second goal, from layer to path: milestone 2.
-/
-- BEGIN SPEC
theorem bfs_complete {σ : Type} [Fintype σ] [DecidableEq σ] (nbr : σ → Finset σ) (s0 s : σ) :
    Reach nbr s0 s ↔ s ∈ layer nbr s0 (Fintype.card σ) :=
-- END SPEC
  by
    constructor
    · intro h
      induction h with
      | refl =>
        apply layer_mono nbr s0 (Nat.zero_le _)
        rw [layer]
        exact Finset.mem_singleton_self s0
      | @tail x y _ hxy ih =>
        -- WHY: the goal must name the next layer before it is unfolded; layer `card σ` itself has no `k + 1` form.
        rw [← layer_saturates, layer]
        apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        exact ⟨x, ih, hxy⟩
    · exact layer_sound nbr s0 _ s

-- BEGIN SPEC
/-- The free cells one step up, down, left or right of `c`. A cell is `(row, column)`. -/
def nbr4 (free : Fin 4 × Fin 4 → Bool) (c : Fin 4 × Fin 4) : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun d => free d = true ∧
    ((c.1 = d.1 ∧ (c.2.val + 1 = d.2.val ∨ d.2.val + 1 = c.2.val)) ∨
     (c.2 = d.2 ∧ (c.1.val + 1 = d.1.val ∨ d.1.val + 1 = c.1.val)))

/-- Free cells of the first map: all of column 2 is a wall. -/
def wallMap (c : Fin 4 × Fin 4) : Bool := c.2 != 2

/-- Free cells of the second map: the same wall with a door at `(3, 2)`. -/
def doorMap (c : Fin 4 × Fin 4) : Bool := c.2 != 2 || c == (3, 2)
-- END SPEC

/- SKELETON · wall_blocks
  "No path" speaks about infinitely many sequences of moves. The planner's answer is one finite computation.
  1. Replace `Reach` by membership in a layer (W4):                           R26
       checkpoint: ⊢ (3, 3) ∉ layer (nbr4 wallMap) (0, 0) (Fintype.card (Fin 4 × Fin 4))
  2. Run the search:                                                          R26
-/
-- BEGIN SPEC
theorem wall_blocks : ¬ Reach (nbr4 wallMap) (0, 0) (3, 3) :=
-- END SPEC
  by
    rw [bfs_complete]
    decide

/- SKELETON · door_opens
  You do not have to write down a path. The same two steps as in `wall_blocks`:  R26
-/
-- BEGIN SPEC
theorem door_opens : Reach (nbr4 doorMap) (0, 0) (3, 3) :=
-- END SPEC
  by
    rw [bfs_complete]
    decide

end H228

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The hard direction needs a set that contains `s0` and that no move can leave. A layer is such a set as soon as the
    next round adds nothing. Until that happens, every round adds at least one configuration, and there are only
    `Fintype.card σ` of them.
H2. Milestone 3 by induction (R1), with `by_cases` (R14) on whether the round changed anything. If it did not, the next
    one does not either (R3, R16). If it did, a strict subset has fewer elements (R17, R18). Milestone 4 is milestone 3
    at `k = Fintype.card σ` with R19. In the theorem, use induction on the path (R22). For the last move, first
    rewrite the goal with milestone 4 from right to left, so that it asks for the next layer.
H3. Milestone 1: `exact ih.trans Finset.subset_union_left` after `rw [layer]`.
    Milestone 2, last case: `exact Relation.ReflTransGen.tail (ih x hx) hxs`.
    Milestone 3, no change: `rw [layer, heq, ← layer]`, then `exact heq`. Change:
    `(layer_mono nbr s0 (Nat.le_succ k)).ssubset_of_ne (Ne.symm heq)`, then `Finset.card_lt_card`, then `omega`.
    Theorem, no moves: `apply layer_mono nbr s0 (Nat.zero_le _)`. Last move:
    `rw [← layer_saturates, layer]`, `apply Finset.mem_union_right`, `rw [Finset.mem_biUnion]`.
    Maps: `rw [bfs_complete]`, then `decide`.
-/
