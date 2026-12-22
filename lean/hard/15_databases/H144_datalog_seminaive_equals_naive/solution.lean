/- H144 | Semi-naive Datalog evaluation equals naive evaluation | 1-1.5 h | Datalog, semi-naive evaluation, Function.iterate, strengthened induction, set difference, Set.mem_iUnion, OrderHom.lfp, mathlib
GOAL
  Datalog is a query language of recursive rules `head :- body` ("the head holds if the body holds"; a comma
  in the body means "and"). `V` is the type of nodes, possibly infinite, and `E` is a stored edge table: a
  set of pairs of nodes. The program here computes the set `T` of the pairs joined by a path in `E`. For
  nodes `x`, `y`, `z`:
      T(x, z) :- E(x, z).        T(x, z) :- E(x, y), T(y, z).
  To join `E` with a set of pairs means to compute what the second rule derives when `T` is that set.
  `TP E T` applies both rules once to the pairs `T`. The answer of the program is the least fixed point
  `OrderHom.lfp (TP E)`: the smallest set `T` with `TP E T = T`.
  Naive evaluation starts from `∅` and applies `TP E` again and again; `naive E k` is the result of `k`
  rounds. Every round derives all the old pairs once more. Semi-naive evaluation, the method that database
  engines use, avoids that: next to the pairs found so far it keeps the delta, which is the set of pairs
  that are new since the round before, and it joins `E` with the delta only.
  Prove that the shortcut is correct: (1) after every round, both methods have the same pairs; (2) all
  rounds together give the answer of the program; (3) the stopping test is right: if the delta is empty
  after at least one round, the pairs found so far are the answer.

GUIDE
  Entries R1–R26: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H144

-- BEGIN SPEC
-- The body of the recursive rule, `E(x, y), T(y, z)`: an edge, then a pair of `T` that starts
-- where the edge ends. For a pair `p`, `p.1` and `p.2` are its first and second component.
def J {V : Type} (E T : Set (V × V)) : Set (V × V) :=
  {p | ∃ y, (p.1, y) ∈ E ∧ (y, p.2) ∈ T}

-- One round of both rules (the "immediate-consequence operator"). `→o` is the type of monotone
-- functions: a function `toFun` with a proof `monotone'` that a larger `T` gives a larger result.
def TP {V : Type} (E : Set (V × V)) : Set (V × V) →o Set (V × V) where
  toFun T := E ∪ J E T
  monotone' := by
    rintro S T hST p (hE | ⟨y, hy, hS⟩)
    · exact Or.inl hE
    · exact Or.inr ⟨y, hy, hST hS⟩

-- Naive evaluation: `k` rounds, starting from no pairs. `f^[k] x` is `f` applied `k` times to `x`.
def naive {V : Type} (E : Set (V × V)) (k : ℕ) : Set (V × V) :=
  (TP E)^[k] ∅

-- Semi-naive evaluation. The result of `k` rounds is a pair `(T, Δ)`: `.1` is the set `T` of all
-- pairs found so far, `.2` is the delta `Δ`, the pairs found for the first time in the last round.
-- Round 1 finds the edges. A later round joins `E` with `Δ`, not with `T`, and removes (`\`) the pairs
-- that are already in `T`. What is left is the new delta, and it is added to `T`.
def semi {V : Type} (E : Set (V × V)) : ℕ → Set (V × V) × Set (V × V)
  | 0 => (∅, ∅)
  | 1 => (E, E)
  | k + 2 => ((semi E (k + 1)).1 ∪ (J E (semi E (k + 1)).2 \ (semi E (k + 1)).1),
              J E (semi E (k + 1)).2 \ (semi E (k + 1)).1)
-- END SPEC

/- SKELETON · naive_succ   (milestone 1: one more round; used by milestones 2, 4, 5 and theorems 2, 3)
  1. Replace the name `naive` on the left by its body:                                 R1
  2. `k + 1` applications are one application to the result of `k`:                     R2
       checkpoint   ⊢ (TP E) ((⇑(TP E))^[k] ∅) = E ∪ J E (naive E k)
  3. Both sides are now the same by definition:                                        R3
-/
-- MILESTONE (optional: change or delete)
theorem naive_succ {V : Type} (E : Set (V × V)) (k : ℕ) :
    naive E (k + 1) = E ∪ J E (naive E k) := by
  rw [naive]
  rw [Function.iterate_succ_apply']
  rfl

/- SKELETON · naive_mono   (milestone 2: a round never loses a pair)
  1. Induct on `k`:                                                                    R4
       checkpoint   case zero ⊢ naive E 0 ⊆ naive E (0 + 1)
                    case succ, ih : naive E k ⊆ naive E (k + 1) ⊢ naive E (k + 1) ⊆ naive E (k + 1 + 1)
  2. Case zero: the left side computes to `∅`:                                         R5
  3. Case succ: rewrite both sides with milestone 1, for `k` and for `k + 1`:           rw
       checkpoint   ⊢ E ∪ J E (naive E k) ⊆ E ∪ J E (naive E (k + 1))
     This is one round, applied to the two sides of `ih`:                               R6
-/
-- MILESTONE (optional: change or delete)
theorem naive_mono {V : Type} (E : Set (V × V)) (k : ℕ) : naive E k ⊆ naive E (k + 1) := by
  induction k with
  | zero => exact Set.empty_subset _
  | succ k ih =>
    rw [naive_succ E k, naive_succ E (k + 1)]
    exact (TP E).monotone ih

/- SKELETON · J_union   (milestone 3: the reason why joining with the delta is enough)
  1. Take a pair `p`; one goal per direction:                                          R7
  2. Each direction: take the membership apart. Whether the pair `(y, p.2)` is in `A` or in `B`
     gives two goals. In each, build the other membership from the same `y`:            R8 → R9
       checkpoint   hy : (p.1, y) ∈ E, hA : (y, p.2) ∈ A ⊢ p ∈ J E A ∪ J E B
-/
-- MILESTONE (optional: change or delete)
theorem J_union {V : Type} (E A B : Set (V × V)) : J E (A ∪ B) = J E A ∪ J E B := by
  ext p
  constructor
  · rintro ⟨y, hy, hA | hB⟩
    · exact Or.inl ⟨y, hy, hA⟩
    · exact Or.inr ⟨y, hy, hB⟩
  · rintro (⟨y, hy, hA⟩ | ⟨y, hy, hB⟩)
    · exact ⟨y, hy, Or.inl hA⟩
    · exact ⟨y, hy, Or.inr hB⟩

/- SKELETON · semi_invariant   (milestone 4: the heart of the proof; used by theorems 1 and 3)
  The plain induction on theorem 1 gets stuck: the next round uses the delta, and the induction
  hypothesis says nothing about it. The simplest remedy is to say what the delta is.   (see W1)
  1. Induct on `k`:                                                                    R4
  2. Case zero. Two facts, then rewrite the goal with them:
       h0 : naive E 0 = ∅                                                              R3
       h1 : naive E (0 + 1) = E       milestone 1, then h0, then `E ∪ J E ∅ = E`:
                                      a join with no pairs is empty                    R11 → R8 → R12
       checkpoint, after R13   ⊢ (semi E (0 + 1)).1 = E ∧ (semi E (0 + 1)).2 = E
     Both parts hold by computation:                                                   R3
  3. Case succ. Take `ih` apart:                                                       R10
       ih₁ : (semi E (k + 1)).1 = naive E (k + 1)
       ih₂ : (semi E (k + 1)).2 = naive E (k + 1) \ naive E k
  4. Before you touch `semi`, prove two facts about `naive` alone:
     a. The pairs of stage `k + 1` are those of stage `k` plus the delta, so (milestone 3, from
        right to left, then milestone 2):                                              rw [←], R14
          hJ : J E (naive E (k + 1)) = J E (naive E k) ∪ J E (naive E (k + 1) \ naive E k)
     b. So one more round adds only the join with the delta. Milestone 1 for `k + 1`, then hJ, then
        regroup, then milestone 1 for `k` from right to left:                          rw, R15, rw [←]
          hN : naive E (k + 1 + 1) = naive E (k + 1) ∪ J E (naive E (k + 1) \ naive E k)
  5. Compute the round of `semi`, then rewrite with ih₁, ih₂, hN:                       R16, rw
       checkpoint, after R16   ⊢ (semi E (k + 1)).1 ∪ J E (semi E (k + 1)).2 \ (semi E (k + 1)).1 =
                                     naive E (k + 1 + 1) ∧
                                 J E (semi E (k + 1)).2 \ (semi E (k + 1)).1 =
                                     naive E (k + 1 + 1) \ naive E (k + 1)
  6. What is left is set algebra, one law per part:                                    constructor, R17, R18
-/
-- MILESTONE (optional: change or delete)
theorem semi_invariant {V : Type} (E : Set (V × V)) (k : ℕ) :
    (semi E (k + 1)).1 = naive E (k + 1) ∧ (semi E (k + 1)).2 = naive E (k + 1) \ naive E k := by
  induction k with
  | zero =>
    have h0 : naive E 0 = ∅ := rfl
    have h1 : naive E (0 + 1) = E := by
      rw [naive_succ, h0, Set.union_eq_left]
      rintro p ⟨y, hy, h⟩
      exact False.elim h
    rw [h1, h0, Set.sdiff_empty]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    -- WHY: `J` distributes over `∪`, and the join with stage `k` is already part of stage `k + 1`.
    have hJ : J E (naive E (k + 1)) = J E (naive E k) ∪ J E (naive E (k + 1) \ naive E k) := by
      rw [← J_union, Set.union_sdiff_cancel (naive_mono E k)]
    have hN : naive E (k + 1 + 1) = naive E (k + 1) ∪ J E (naive E (k + 1) \ naive E k) := by
      rw [naive_succ E (k + 1), hJ, ← Set.union_assoc, ← naive_succ]
    simp only [semi]
    rw [ih₁, ih₂, hN]
    constructor
    · rw [Set.union_sdiff_self]
    · rw [Set.union_sdiff_left]

/- SKELETON · semi_eq_naive   (theorem 1)
  1. Milestone 4 speaks about round `k + 1`. Is `k` zero or a successor?                R19
  2. Zero: both sides compute to `∅`:                                                  R3
  3. Successor: the first half of milestone 4:                                         `(semi_invariant E k).1`
-/
-- BEGIN SPEC
theorem semi_eq_naive {V : Type} (E : Set (V × V)) (k : ℕ) : (semi E k).1 = naive E k :=
-- END SPEC
  by
    cases k with
    | zero => rfl
    | succ k => exact (semi_invariant E k).1

/- SKELETON · naive_le_lfp   (milestone 5: used by theorems 2 and 3)
  1. Induct on `k`; case zero is as in milestone 2:                                    R4, R5
  2. Case succ: milestone 1 on the left; on the right, unroll one round of the least fixed point:
                                                                                       rw, R20
       checkpoint   ⊢ E ∪ J E (naive E k) ⊆ (TP E) (OrderHom.lfp (TP E))
     Again one round, applied to the two sides of `ih`:                                 R6
-/
-- MILESTONE (optional: change or delete)
theorem naive_le_lfp {V : Type} (E : Set (V × V)) (k : ℕ) :
    naive E k ⊆ OrderHom.lfp (TP E) := by
  induction k with
  | zero => exact Set.empty_subset _
  | succ k ih =>
    rw [naive_succ, ← OrderHom.map_lfp]
    exact (TP E).monotone ih

/- SKELETON · naive_union_eq_lfp   (theorem 2)
  1. Equality → two inclusions:                                                        R21
  2. First inclusion: one stage at a time, and that is milestone 5:                    R22
  3. Second inclusion: show that one more round does not leave the union:              R23
       checkpoint   ⊢ (TP E) (⋃ k, naive E k) ⊆ ⋃ k, naive E k
  4. Take a pair on the left; one goal per rule that produces it:                      R8
  5. First rule, `hE : p ∈ E`. In which stage is `p`? Name it, then use milestone 1:    R24 → rw → R9
  6. Second rule. The pair `(y, p.2)` is in the union, so it is in some stage `k`:      R24
       checkpoint   hy : (p.1, y) ∈ E, hk : (y, p.2) ∈ naive E k ⊢ ∃ i, p ∈ naive E i
     In which stage is `p`? Name it, then use milestone 1:                              R24 → rw → R9
-/
-- BEGIN SPEC
theorem naive_union_eq_lfp {V : Type} (E : Set (V × V)) :
    (⋃ k, naive E k) = OrderHom.lfp (TP E) :=
-- END SPEC
  by
    apply le_antisymm
    · apply Set.iUnion_subset
      exact naive_le_lfp E
    · apply OrderHom.lfp_le
      rintro p (hE | ⟨y, hy, hT⟩)
      · rw [Set.mem_iUnion]
        refine ⟨1, ?_⟩
        rw [naive_succ]
        exact Or.inl hE
      · -- WHY: the rule uses only one pair of `T`, so one stage `k` that contains it is enough.
        rw [Set.mem_iUnion] at hT ⊢
        obtain ⟨k, hk⟩ := hT
        refine ⟨k + 1, ?_⟩
        rw [naive_succ]
        exact Or.inr ⟨y, hy, hk⟩

/- SKELETON · semi_stop   (theorem 3)
  1. Take milestone 4 for `k` apart, and use its two halves to turn `h` and the goal into facts
     about `naive`:                                                                    R10, rw, R25
       checkpoint   h : naive E (k + 1) ⊆ naive E k ⊢ naive E (k + 1) = OrderHom.lfp (TP E)
  2. Equality → two inclusions. The first is milestone 5:                              R21
  3. Second inclusion: go through stage `k`, with milestone 2 for the other half:       R26
       checkpoint   ⊢ OrderHom.lfp (TP E) ⊆ naive E k
     Stage `k` must be closed under one more round. That is what `h` says, after you rewrite it
     with milestone 1:                                                                 R23, rw at h
-/
-- BEGIN SPEC
theorem semi_stop {V : Type} (E : Set (V × V)) (k : ℕ) (h : (semi E (k + 1)).2 = ∅) :
    (semi E (k + 1)).1 = OrderHom.lfp (TP E) :=
-- END SPEC
  by
    obtain ⟨h₁, h₂⟩ := semi_invariant E k
    rw [h₂, Set.sdiff_eq_empty] at h
    rw [h₁]
    apply le_antisymm
    · exact naive_le_lfp E (k + 1)
    · -- WHY: stage `k` is already closed under the rules, so it contains the least fixed point.
      refine Set.Subset.trans ?_ (naive_mono E k)
      apply OrderHom.lfp_le
      rw [naive_succ] at h
      exact h

end H144

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The body of the recursive rule mentions `T` once, so joining with a union is the union of the joins
    (`J_union`). Split the pairs of stage `k + 1` into those of stage `k` and the delta: the join with
    stage `k` was already done one round ago, and only the join with the delta can give new pairs. For the
    induction, say what both components of `semi` are (W1). For theorems 2 and 3, a set that one round
    does not leave contains the least fixed point (R23).
H2. `naive_succ` (R1–R3) replaces every look inside `naive`. `semi_invariant`, case succ: first
    `hJ` with `← J_union` and `Set.union_sdiff_cancel (naive_mono E k)` (R14), then `hN` with
    `naive_succ E (k + 1)`, `hJ`, `← Set.union_assoc` (R15), `← naive_succ`; then `simp only [semi]` (R16),
    the rewrites, and one law per half (R17, R18). Theorem 2: the stages are `1` for the first rule and
    `k + 1` for the second (R24). Theorem 3: `h` becomes `naive E (k + 1) ⊆ naive E k` (R25), so stage `k`
    is closed, and `lfp ⊆ naive E k ⊆ naive E (k + 1)` (R26).
H3. `hN` is `rw [naive_succ E (k + 1), hJ, ← Set.union_assoc, ← naive_succ]`. After it:
    `simp only [semi]`, `rw [ih₁, ih₂, hN]`, `constructor`, then `rw [Set.union_sdiff_self]` and
    `rw [Set.union_sdiff_left]`.
    Theorem 2, second rule: `rw [Set.mem_iUnion] at hT ⊢`, `obtain ⟨k, hk⟩ := hT`, `refine ⟨k + 1, ?_⟩`,
    `rw [naive_succ]`, `exact Or.inr ⟨y, hy, hk⟩`.
    Theorem 3, after `obtain ⟨h₁, h₂⟩ := semi_invariant E k`: `rw [h₂, Set.sdiff_eq_empty] at h`,
    `rw [h₁]`; second inclusion: `refine Set.Subset.trans ?_ (naive_mono E k)`, `apply OrderHom.lfp_le`,
    `rw [naive_succ] at h`, `exact h`.
-/
