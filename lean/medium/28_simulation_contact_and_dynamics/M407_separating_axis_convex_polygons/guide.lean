/- Guide for M407 (Separating axis theorem for convex polygons).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became. When a
step changes the context, the goal is a bare `G`.
Part W: worked combinations on objects that are NOT the exercise's (a disk, one point with a linear
function, two half-planes).
`E` is any real vector space with an inner product; the exercise's `V2` is one.
Assumed: Lean basics.
-/
import Mathlib

open scoped InnerProductSpace

namespace M407Guide

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! # Part R · Reference entries -/

/-! ## Opening the statement -/

/-! ### R1. `unfold f` · goal: the name `f` → its body -/
def Near (a b : E) : Prop := ‖a - b‖ < 1
example (a b : E) (P : Prop → Prop) (h : P (‖a - b‖ < 1)) : P (Near a b) := by
  unfold Near
  exact h

/-! ### R2. `constructor` · goal list: `↔` → its two directions -/
example (A B : Prop) (h1 : A → B) (h2 : B → A) : A ↔ B := by
  constructor
  · exact h1
  · exact h2

/-! ### R3. `rintro ⟨x, hx⟩` · goal loses the `∃`; context gains the witness `x` and its property `hx` -/
example (α : Type) (Q : α → Prop) (G : Prop) (h : ∀ x, Q x → G) : (∃ x, Q x) → G := by
  rintro ⟨x, hx⟩
  exact h x hx

/-! ### R4. `Set.disjoint_left`, then `intro` · goal: "disjoint" → "a common point gives `False`"
`x ∉ T` is the function `x ∈ T → False`, so `intro` works on it too. -/
example (S T : Set E) (h : ∀ x, x ∈ S → x ∈ T → False) : Disjoint S T := by
  rw [Set.disjoint_left]
  intro x hS hT
  exact h x hS hT

/-! ## From the vertices to the hull -/

/-! ### R5. `convexHull_min` · goal: `convexHull ℝ S ⊆ T` → `S ⊆ T` and `Convex ℝ T` -/
example (S T : Set E) (h1 : S ⊆ T) (h2 : Convex ℝ T) : convexHull ℝ S ⊆ T := by
  refine convexHull_min ?_ ?_
  · exact h1
  · exact h2

/-! ### R6. `intro a ha` · goal: `S ⊆ {y | Q y}` → the property `Q` for one point `a` of `S`
`a ∈ {y | Q y}` means `Q a`. `exact` accepts a proof of `Q a` directly; `rw` displays it. -/
example (S : Set E) (Q : E → Prop) (h : ∀ a, a ∈ S → Q a) : S ⊆ {y | Q y} := by
  intro a ha
  rw [Set.mem_setOf_eq]
  exact h a ha

/-! The same step when the points are a `Finset`. `intro` gives `ha : a ∈ ↑S`, and `h` asks for `a ∈ S`.
The two mean the same thing by definition, so `h a ha` is accepted without a conversion. -/
example (S : Finset E) (Q : E → Prop) (h : ∀ a ∈ S, Q a) : (S : Set E) ⊆ {y | Q y} := by
  intro a ha
  exact h a ha

/-! ### R7. `convex_halfSpace_lt`, `convex_halfSpace_gt` · close "an open half-space is convex"
`innerₛₗ ℝ a` is the inner product with `a` held fixed, the function `y ↦ ⟪a, y⟫_ℝ`, packaged as a linear
map. `(innerₛₗ ℝ a).isLinear` is the proof that it is linear. The last `_` is the number `r`. -/
example (a y : E) : innerₛₗ ℝ a y = ⟪a, y⟫_ℝ := by
  rfl

example (a : E) (r : ℝ) : Convex ℝ {y | ⟪a, y⟫_ℝ < r} := by
  exact convex_halfSpace_lt (innerₛₗ ℝ a).isLinear _

example (a : E) (r : ℝ) : Convex ℝ {y | r < ⟪a, y⟫_ℝ} := by
  exact convex_halfSpace_gt (innerₛₗ ℝ a).isLinear _

/-! ### R8. `hsub hx` · context: from `S ⊆ T` and `x ∈ S` get `x ∈ T` -/
example (S T : Set E) (x : E) (G : Prop) (hsub : S ⊆ T) (hx : x ∈ S) (g : x ∈ T → G) : G := by
  have h := hsub hx
  exact g h

/-! ### R9. `lt_irrefl _ h` · closes `False` from `h : r < r` -/
example (r : ℝ) (h : r < r) : False := by
  exact lt_irrefl _ h

/-! ## Facts about the hull of finitely many points -/

/-! ### R10. `Set.Finite.isCompact_convexHull` · context: the hull of a finite set is compact
`S.finite_toSet` says that the `Finset` `S`, seen as a set `↑S`, is finite. -/
example (S : Finset E) (G : Prop) (g : IsCompact (convexHull ℝ (S : Set E)) → G) : G := by
  have hc : IsCompact (convexHull ℝ (S : Set E)) := S.finite_toSet.isCompact_convexHull ℝ
  exact g hc

/-! ### R11. `hc.isClosed` (lemma `IsCompact.isClosed`) · context: a compact set is closed -/
example (S : Set E) (G : Prop) (hc : IsCompact S) (g : IsClosed S → G) : G := by
  have hcl := hc.isClosed
  exact g hcl

/-! ### R12. `convex_convexHull` · closes "a hull is convex" -/
example (S : Set E) : Convex ℝ (convexHull ℝ S) := by
  exact convex_convexHull ℝ _

/-! ## Separation -/

/-! ### R13. `geometric_hahn_banach_compact_closed` · context: a linear function `f` with a gap `r < q`
Arguments: `S` convex, `S` compact, `T` convex, `T` closed, disjoint. -/
example (S T : Set E) (G : Prop) (h1 : Convex ℝ S) (h2 : IsCompact S) (h3 : Convex ℝ T)
    (h4 : IsClosed T) (hd : Disjoint S T)
    (g : ∀ (f : StrongDual ℝ E) (r q : ℝ), (∀ a ∈ S, f a < r) → r < q → (∀ b ∈ T, q < f b) → G) :
    G := by
  obtain ⟨f, r, q, hS, hrq, hT⟩ := geometric_hahn_banach_compact_closed h1 h2 h3 h4 hd
  exact g f r q hS hrq hT

/-! ### R14. `InnerProductSpace.toDual_symm_apply` · goal: inner product with `f`'s vector → `f`
`(InnerProductSpace.toDual ℝ E).symm f` is the vector whose inner product with every `a` is `f a`. -/
example [CompleteSpace E] (f : StrongDual ℝ E) (a : E) (P : ℝ → Prop) (h : P (f a)) :
    P ⟪(InnerProductSpace.toDual ℝ E).symm f, a⟫_ℝ := by
  rw [InnerProductSpace.toDual_symm_apply]
  exact h

/-! ### R15. `subset_convexHull` · context: a point of `S` is a point of the hull -/
example (S : Set E) (a : E) (G : Prop) (ha : a ∈ S) (g : a ∈ convexHull ℝ S → G) : G := by
  have h := subset_convexHull ℝ _ ha
  exact g h

/-! The same step from a `Finset`: `ha : a ∈ S` is accepted where `a ∈ ↑S` is expected (see R6). -/
example (S : Finset E) (a : E) (G : Prop) (ha : a ∈ S) (g : a ∈ convexHull ℝ (S : Set E) → G) : G := by
  have h := subset_convexHull ℝ _ ha
  exact g h

/-! ### R16. `linarith` · closes a goal that is a linear combination of hypotheses -/
example (x y r q : ℝ) (h1 : x < r) (h2 : r < q) (h3 : q < y) : x < y := by
  linarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. From the points of `S` to a point of its hull: R5, R6, R8, with a disk as the convex set
`Metric.closedBall c r` is the set of points at distance at most `r` from `c`. The choice of the convex
set is the only idea: it must contain `S`, and membership in it must be the fact you want about `y`. -/
example (S : Set E) (c y : E) (r : ℝ) (hS : ∀ a ∈ S, dist a c ≤ r) (hy : y ∈ convexHull ℝ S) :
    dist y c ≤ r := by
  have hsub : convexHull ℝ S ⊆ Metric.closedBall c r := by
    refine convexHull_min ?_ ?_
    · intro a ha
      exact hS a ha
    · exact convex_closedBall c r
  exact hsub hy

/-! ### W2. From a linear function to a vector: name the vector (R14), then rewrite -/
example [CompleteSpace E] (f : StrongDual ℝ E) (c : E) (hc : f c = 1) : ∃ w : E, ⟪w, c⟫_ℝ = 1 := by
  refine ⟨(InnerProductSpace.toDual ℝ E).symm f, ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact hc

/-! ### W3. Two sets with no common point: R4, then each membership is an inequality (R6), then R16 -/
example (c : E) : Disjoint {y : E | ⟪c, y⟫_ℝ < 0} {y : E | 1 < ⟪c, y⟫_ℝ} := by
  rw [Set.disjoint_left]
  intro x h0 h1
  rw [Set.mem_setOf_eq] at h0 h1
  linarith

end M407Guide
