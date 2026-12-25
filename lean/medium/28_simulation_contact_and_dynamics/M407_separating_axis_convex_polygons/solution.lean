/- M407 | Separating axis theorem for convex polygons | 15-20 min | collision detection, convexHull, half-planes, Hahn-Banach, toDual, EuclideanSpace, mathlib
GOAL
  A polygon is given by its finite set of vertices, points of the plane `V2`. `solid A` is the filled polygon:
  the convex hull of `A`, the smallest convex set that contains every vertex (convex: it contains the segment
  between any two of its points). The inner product `⟪v, a⟫_ℝ` is the position of `a` along the direction `v`,
  up to the factor `‖v‖`. `Separates v A B` says that along `v` every vertex of `A` comes before every vertex of
  `B`; such a `v` is a separating axis. A collision test computes only these numbers. Prove that they decide the
  collision, if all directions `v` are allowed: some `v` separates the vertices exactly when the filled polygons have no common point.
  Not claimed: which finite list of directions is enough to try. For a segment against a polygon, the normals of
  the polygon's edges are not enough; the segment's own normal must be tried too.

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open scoped InnerProductSpace

namespace M407

-- BEGIN SPEC
abbrev V2 : Type := EuclideanSpace ℝ (Fin 2)

def solid (A : Finset V2) : Set V2 := convexHull ℝ (A : Set V2)

def Separates (v : V2) (A B : Finset V2) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ⟪v, a⟫_ℝ < ⟪v, b⟫_ℝ
-- END SPEC

/- SKELETON · separating_axis_iff
  1. Unfold both definitions, then split the `↔`:                               R1 → R2
  2. (→) Take the direction `v` out of the `∃`, and assume a common point `x`:  R3 → R4
       hv : ∀ a ∈ A, ∀ b ∈ B, ⟪v, a⟫_ℝ < ⟪v, b⟫_ℝ
       hxA : x ∈ (convexHull ℝ) ↑A,  hxB : x ∈ (convexHull ℝ) ↑B  ⊢ False
  3. `hv` is about vertices, `x` is not one. To learn something about `x`, find a convex set that contains
     all the vertices; then it contains the hull, and `x`.
       First replace the vertex `a` by `x`, for each vertex `b` of `B`. Which convex set do you need?
         state the inclusion as a `have`, prove it                              R5 → R6, R7
         apply it to `hxA`                                                      R8
       Then replace the vertex `b` by `x` in the same way, with `hxB`.          R5 → R6, R7 → R8
  4. What you now know about `x` is impossible. Display it, then use it:        R6 → R9
  5. (←) Collect what the separation theorem asks for: both hulls are convex, the first is compact, the
     second is closed:                                                          R10, R11, R12
  6. Apply it. You get a function and two numbers, not yet a direction:         R13
       h1 : ∀ a ∈ (convexHull ℝ) ↑A, f a < s,  h2 : s < t,  h3 : ∀ b ∈ (convexHull ℝ) ↑B, t < f b
  7. Name the vector whose inner product is `f`, and rewrite the goal to `f`:   R14
       ha : a ∈ A,  hb : b ∈ B  ⊢ f a < f b
  8. `h1` and `h3` are about points of the hulls, `a` and `b` are vertices:     R15 → R8, then R16
-/
-- BEGIN SPEC
theorem separating_axis_iff (A B : Finset V2) :
    (∃ v, Separates v A B) ↔ Disjoint (solid A) (solid B) :=
-- END SPEC
  by
    unfold Separates solid
    constructor
    · rintro ⟨v, hv⟩
      rw [Set.disjoint_left]
      intro x hxA hxB
      -- WHY: one half-plane per vertex `b`, so no largest or smallest position is needed.
      have h1 : ∀ b ∈ B, ⟪v, x⟫_ℝ < ⟪v, b⟫_ℝ := by
        intro b hb
        have hsub : convexHull ℝ (A : Set V2) ⊆ {y | ⟪v, y⟫_ℝ < ⟪v, b⟫_ℝ} := by
          refine convexHull_min ?_ ?_
          · intro a ha
            exact hv a ha b hb
          · exact convex_halfSpace_lt (innerₛₗ ℝ v).isLinear _
        exact hsub hxA
      have hsub : convexHull ℝ (B : Set V2) ⊆ {y | ⟪v, x⟫_ℝ < ⟪v, y⟫_ℝ} := by
        refine convexHull_min ?_ ?_
        · intro b hb
          exact h1 b hb
        · exact convex_halfSpace_gt (innerₛₗ ℝ v).isLinear _
      have hx := hsub hxB
      rw [Set.mem_setOf_eq] at hx
      exact lt_irrefl _ hx
    · intro hd
      have hcA : IsCompact (convexHull ℝ (A : Set V2)) := A.finite_toSet.isCompact_convexHull ℝ
      have hcB : IsCompact (convexHull ℝ (B : Set V2)) := B.finite_toSet.isCompact_convexHull ℝ
      obtain ⟨f, s, t, h1, h2, h3⟩ := geometric_hahn_banach_compact_closed
        (convex_convexHull ℝ _) hcA (convex_convexHull ℝ _) hcB.isClosed hd
      -- WHY: `f` is a linear function, the goal wants a vector; `toDual.symm f` is the vector `f` comes from.
      refine ⟨(InnerProductSpace.toDual ℝ V2).symm f, ?_⟩
      intro a ha b hb
      rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
      have ha' := h1 a (subset_convexHull ℝ _ ha)
      have hb' := h3 b (subset_convexHull ℝ _ hb)
      linarith

end M407

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (→) Along `v`, the points that come before a fixed position form an open half-plane, and a half-plane is
    convex. (←) Two disjoint convex sets, one compact and one closed, can be separated by a linear function;
    in the plane every linear function is the inner product with some vector.
H2. (→) For a fixed `b ∈ B` the half-plane is `{y | ⟪v, y⟫_ℝ < ⟪v, b⟫_ℝ}`: it contains `A`, so it contains
    `x` (R5, R7, R8). Prove this for every `b`. The second half-plane is `{y | ⟪v, x⟫_ℝ < ⟪v, y⟫_ℝ}`: it
    contains `B`, so it contains `x`, and `x` comes before itself (R6, R9).
    (←) R13 needs R12, R10, R12, R11 and the disjointness, in that order. The axis is the vector of R14.
H3. (→) `have h1 : ∀ b ∈ B, ⟪v, x⟫_ℝ < ⟪v, b⟫_ℝ`; inside it, after `intro b hb`,
    `have hsub : convexHull ℝ (A : Set V2) ⊆ {y | ⟪v, y⟫_ℝ < ⟪v, b⟫_ℝ}` by `refine convexHull_min ?_ ?_`.
    The first goal is `hv`, the second is `convex_halfSpace_lt (innerₛₗ ℝ v).isLinear _`.
    (←) `refine ⟨(InnerProductSpace.toDual ℝ V2).symm f, ?_⟩`, `intro a ha b hb`, then
    `rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]`.
    Finish with `h1 a (subset_convexHull ℝ _ ha)`, the same for `b` with `h3`, and `linarith`.
-/
