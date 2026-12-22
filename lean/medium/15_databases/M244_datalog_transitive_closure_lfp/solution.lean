/- M244 | Datalog transitive closure is the least fixed point | 10-15 min | Datalog, OrderHom.lfp, Relation.TransGen, head_induction_on, mathlib
GOAL
  Datalog is a query language of recursive rules `head :- body` ("the head holds if the body holds").
  The program here computes the pairs `T` of nodes joined by a path in a stored edge table `E`:
      T(x, z) :- E(x, z).        T(x, z) :- E(x, y), T(y, z).
  `TP E T` is the result of applying both rules once to the pairs `T`. The answer of the program is
  the least fixed point of `TP E`, written `OrderHom.lfp (TP E)`: the smallest set `T` with
  `TP E T = T`. Prove that it is exactly the set of pairs `(x, z)` such that a path of one or more
  edges leads from `x` to `z`.

GUIDE
  Entries R1–R11: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M244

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
-- END SPEC

/- SKELETON · tc_eq_lfp
  1. Equality → two inclusions:                                                R1
  2. First inclusion, `lfp ⊆ paths`: it is enough that one round of the rules
     does not leave the set of paths:                                          R2
       checkpoint   ⊢ (TP E) {p | Relation.TransGen (fun a b => (a, b) ∈ E) p.1 p.2} ⊆
                        {p | Relation.TransGen (fun a b => (a, b) ∈ E) p.1 p.2}
  3. Take a pair in the left set. One goal per rule that can produce it:       R4 with R3
       first rule: the edge is a path                                          R5
       second rule: the edge, followed by a path, is a path                    R6
  4. Second inclusion, `paths ⊆ lfp`. Take a pair, name both components, and
     turn the hypothesis into a path between two variables:                    R4 → R7
       checkpoint   hxz : Relation.TransGen (fun a b => (a, b) ∈ E) x z ⊢ (x, z) ∈ OrderHom.lfp (TP E)
  5. Induct on the path, taking edges off its FRONT:                           R8
  6. In both cases, unroll the least fixed point once, then say which rule
     produces the pair:
       the path is one edge: first rule                                        R9 → R10
       an edge, then a shorter path: second rule, with the edge and the IH     R9 → R10 → R11
-/
-- BEGIN SPEC
theorem tc_eq_lfp {V : Type} (E : Set (V × V)) :
    OrderHom.lfp (TP E) = {p | Relation.TransGen (fun a b => (a, b) ∈ E) p.1 p.2} :=
-- END SPEC
  by
    apply le_antisymm
    · -- WHY: `lfp_le` needs only `TP E T ⊆ T` ("closed under the rules"), not `TP E T = T`.
      apply OrderHom.lfp_le
      rintro ⟨x, z⟩ (hE | ⟨y, hxy, hyz⟩)
      · exact Relation.TransGen.single hE
      · exact Relation.TransGen.head hxy hyz
    · rintro ⟨x, z⟩ hxz
      simp only [Set.mem_setOf_eq] at hxz
      -- WHY: plain `induction` takes the last edge off, but the recursive rule adds a first edge.
      induction hxz using Relation.TransGen.head_induction_on with
      | single h =>
        rw [← OrderHom.map_lfp]
        exact Or.inl h
      | head hxy hyz ih =>
        rw [← OrderHom.map_lfp]
        exact Or.inr ⟨_, hxy, ih⟩

end M244

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove two inclusions (R1). "Least" gives the first one: the least fixed point is contained in every
    set that the rules do not leave (R2). "Fixed point" gives the second: a pair that one round of the
    rules produces from the least fixed point is already in it (R9).
H2. `lfp ⊆ paths`: R2, then take the pair apart by rule (R3, R4), then R5 or R6. `paths ⊆ lfp`: R4, R7,
    then the induction that keeps the end point fixed (R8), because the recursive rule puts the edge
    first. In each case start with `rw [← OrderHom.map_lfp]` (R9), then choose a side of the union (R10).
H3. First inclusion: `apply OrderHom.lfp_le; rintro ⟨x, z⟩ (hE | ⟨y, hxy, hyz⟩)`. Second inclusion, after
    `induction hxz using Relation.TransGen.head_induction_on with`, the case `| head hxy hyz ih =>` is
    `rw [← OrderHom.map_lfp]`, then `exact Or.inr ⟨_, hxy, ih⟩`.
-/
