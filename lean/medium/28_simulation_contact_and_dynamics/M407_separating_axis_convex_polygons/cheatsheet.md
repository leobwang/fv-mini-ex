# M407 · Separating axis theorem for convex polygons: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033) and the inner product `⟪·, ·⟫_ℝ` on `EuclideanSpace` (E192).
**New here:** convex hulls and half-planes in Mathlib, the separation theorem for convex sets (Hahn–Banach), and
the vector that represents a linear function (`InnerProductSpace.toDual`).

**What the model leaves out.** The test is stated for all directions `v`. The theorem does not say which finite
list of directions a program should try. Polygons that only touch count as colliding: their hulls share a point.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger
  goal. When a step changes the context instead, the goal is a bare `G`.
- `E` is any real vector space with an inner product: `{E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]`.
  `V2` is one. `S T : Set E` are sets of points.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.
- The hole is a term. Replace `sorry` by `by` and put the tactics on the lines below it.

## Reading the goals

| You see | It means |
|---|---|
| `V2` | `EuclideanSpace ℝ (Fin 2)`, the plane |
| `⟪v, a⟫_ℝ` | the inner product of `v` and `a`: the position of `a` along `v`, times `‖v‖` |
| `↑A` | the finite set `A : Finset V2`, seen as a `Set V2` |
| `a ∈ ↑A` | the same as `a ∈ A`, by definition: a proof of one is accepted where the other is expected |
| `(convexHull ℝ) ↑A` | the convex hull of the vertices: the filled polygon |
| `Convex ℝ T` | `T` contains the segment between any two of its points |
| `{y \| ⟪v, y⟫_ℝ < r}` | the open half-plane of the points whose position along `v` is before `r` |
| `(innerₛₗ ℝ) v` | the function `y ↦ ⟪v, y⟫_ℝ`, packaged as a linear map; you write `innerₛₗ ℝ v` (R7) |
| `Disjoint S T` | `S` and `T` have no common point |
| `x ∉ T` | the function `x ∈ T → False` |
| `f : StrongDual ℝ V2` | a continuous linear function from `V2` to `ℝ` |
| `(InnerProductSpace.toDual ℝ V2).symm f` | the vector `w` with `⟪w, a⟫_ℝ = f a` for every `a` |

---

## Part 1 · `separating_axis_iff`

Statement: `(∃ v, Separates v A B) ↔ Disjoint (solid A) (solid B)`. Left to right, a separating axis for the
vertices proves that the filled polygons do not collide. Right to left, filled polygons that do not collide
always have a separating axis, so the test never misses one.

### Opening the statement

**R1 · `unfold f`** changes the **goal**: a defined name is replaced by its body. `unfold f g` opens two names.
Placeholders: `Near` defined by `def Near (a b : E) : Prop := ‖a - b‖ < 1`, `(P : Prop → Prop)`.

| Before | After |
|---|---|
| `⊢ P (Near a b)` | `⊢ P (‖a - b‖ < 1)` |

**R2 · `constructor`** changes the **goal list**: `↔` splits into its two directions. Placeholders:
`(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R3 · `rintro ⟨x, hx⟩`** changes the **goal and the context**: it assumes the left side of `→` and takes the
`∃` apart. Placeholders: `(α : Type) (Q : α → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ (∃ x, Q x) → G` | `x : α, hx : Q x ⊢ G` |

**R4 · `rw [Set.disjoint_left]`, then `intro x hS hT`** changes the **goal and the context**. The lemma is
`Disjoint S T ↔ ∀ ⦃a⦄, a ∈ S → a ∉ T`. The last `intro` name works because `x ∉ T` is `x ∈ T → False`.
Placeholders: `(S T : Set E)`.

| Before | After `rw` | After `intro x hS hT` |
|---|---|---|
| `⊢ Disjoint S T` | `⊢ ∀ ⦃a : E⦄, a ∈ S → a ∉ T` | `x : E, hS : x ∈ S, hT : x ∈ T ⊢ False` |

### From the vertices to the hull

**R5 · `refine convexHull_min ?_ ?_`** changes the **goal list**. The lemma is
`S ⊆ T → Convex ℝ T → convexHull ℝ S ⊆ T`: a convex set that contains the points contains their hull.
Placeholders: `(S T : Set E)`. You choose `T`, by stating the inclusion yourself with `have`.

| Before | After |
|---|---|
| `⊢ (convexHull ℝ) S ⊆ T` | `⊢ S ⊆ T`, `⊢ Convex ℝ T` |

**R6 · `intro a ha`, then `rw [Set.mem_setOf_eq]`** change the **goal and the context**. `S ⊆ T` is a statement
about every point `a ∈ S`, and `a ∈ {y | Q y}` means `Q a`. The `rw` only displays that: `exact` accepts a
proof of `Q a` without it. `rw [Set.mem_setOf_eq] at h` does the same to a hypothesis (W3). Placeholders:
`(S : Set E) (Q : E → Prop)`.

| Before | After `intro a ha` | After `rw` |
|---|---|---|
| `⊢ S ⊆ {y \| Q y}` | `a : E, ha : a ∈ S ⊢ a ∈ {y \| Q y}` | `a : E, ha : a ∈ S ⊢ Q a` |

When the points are a `Finset`, `intro` gives `ha : a ∈ ↑S`, while a fact such as `h : ∀ a ∈ S, Q a` asks for
`a ∈ S`. Write `exact h a ha` anyway: the two mean the same by definition, so no conversion lemma is needed.
Placeholders: `(S : Finset E) (Q : E → Prop)`.

| Before | After `intro a ha` |
|---|---|
| `⊢ ↑S ⊆ {y \| Q y}` | `a : E, ha : a ∈ ↑S ⊢ a ∈ {y \| Q y}` |

**R7 · `exact convex_halfSpace_lt (innerₛₗ ℝ a).isLinear _`** **closes** the goal that an open half-space is
convex. The lemma takes a proof that the function is linear. `innerₛₗ ℝ a` is the inner product with `a` held
fixed, the function `y ↦ ⟪a, y⟫_ℝ`, packaged as a linear map; `(innerₛₗ ℝ a).isLinear` is the proof that it is
linear. Copy the name from here: its last two characters are subscripts. The `_` is the bound `r`, which Lean
finds. `convex_halfSpace_gt` is the same lemma for the other side. Placeholders: `(a : E) (r : ℝ)`.

| Goal | Closed by |
|---|---|
| `⊢ Convex ℝ {y \| ⟪a, y⟫_ℝ < r}` | `convex_halfSpace_lt (innerₛₗ ℝ a).isLinear _` |
| `⊢ Convex ℝ {y \| r < ⟪a, y⟫_ℝ}` | `convex_halfSpace_gt (innerₛₗ ℝ a).isLinear _` |

**R8 · `have h := hsub hx`** changes the **context**. A proof of `S ⊆ T` is a function from `x ∈ S` to `x ∈ T`.
Placeholders: `(S T : Set E) (x : E)`.

| Before | After |
|---|---|
| `hsub : S ⊆ T, hx : x ∈ S ⊢ G` | `h : x ∈ T ⊢ G` |

**R9 · `exact lt_irrefl _ h`** **closes** `False` when `h` says that a number is less than itself. Placeholders:
`(r : ℝ)`.

| Before | After |
|---|---|
| `h : r < r ⊢ False` | no goals |

### Facts about the hull of finitely many points

**R10 · `Set.Finite.isCompact_convexHull`** changes the **context**. The hull of a finite set is compact (closed
and bounded). `S.finite_toSet : (↑S).Finite` says that a `Finset` is finite as a set. Placeholders:
`(S : Finset E)`.

| Before | After `have hc : IsCompact (convexHull ℝ (S : Set E)) := S.finite_toSet.isCompact_convexHull ℝ` |
|---|---|
| `⊢ G` | `hc : IsCompact ((convexHull ℝ) ↑S) ⊢ G` |

**R11 · `hc.isClosed`** (lemma `IsCompact.isClosed`) changes the **context**: a compact set is closed.
Placeholders: `(S : Set E)`.

| Before | After `have hcl := hc.isClosed` |
|---|---|
| `hc : IsCompact S ⊢ G` | `hcl : IsClosed S ⊢ G` |

**R12 · `exact convex_convexHull ℝ _`** **closes** the goal that a hull is convex. Placeholders: `(S : Set E)`.

| Goal | Closed by |
|---|---|
| `⊢ Convex ℝ ((convexHull ℝ) S)` | `convex_convexHull ℝ _` |

### Separation

**R13 · `geometric_hahn_banach_compact_closed`** changes the **context**. For two disjoint convex sets, the
first compact and the second closed, it gives a continuous linear function `f` and two numbers `r < q` with
`f < r` on the first set and `q < f` on the second. The arguments come in this order: `h1 : Convex ℝ S`,
`h2 : IsCompact S`, `h3 : Convex ℝ T`, `h4 : IsClosed T`, `hd : Disjoint S T`. Take the result apart with
`obtain ⟨f, r, q, hS, hrq, hT⟩ := …`. Placeholders: `(S T : Set E)`.

| Before | After |
|---|---|
| `hd : Disjoint S T ⊢ G` | `f : StrongDual ℝ E, r q : ℝ, hS : ∀ a ∈ S, f a < r, hrq : r < q, hT : ∀ b ∈ T, q < f b ⊢ G` |

**R14 · `rw [InnerProductSpace.toDual_symm_apply]`** changes the **goal**. Every continuous linear function `f`
is the inner product with one vector, `(InnerProductSpace.toDual ℝ E).symm f`. The lemma replaces that inner
product by `f a`. One `rw` handles one point `a`; name the lemma twice for two points. Placeholders:
`[CompleteSpace E]` (`V2` qualifies), `(f : StrongDual ℝ E) (a : E)`.

| Before | After |
|---|---|
| `⊢ P ⟪(InnerProductSpace.toDual ℝ E).symm f, a⟫_ℝ` | `⊢ P (f a)` |

**R15 · `have h := subset_convexHull ℝ _ ha`** changes the **context**: a point of `S` is a point of the hull.
The lemma is the inclusion `S ⊆ convexHull ℝ S`, applied as in R8. Placeholders: `(S : Set E) (a : E)`.

| Before | After |
|---|---|
| `ha : a ∈ S ⊢ G` | `h : a ∈ (convexHull ℝ) S ⊢ G` |

With `(S : Finset E)` the same line works on `ha : a ∈ S`, although the lemma is about the set `↑S` (R6):

| Before | After |
|---|---|
| `ha : a ∈ S ⊢ G` | `h : a ∈ (convexHull ℝ) ↑S ⊢ G` |

**R16 · `linarith`** **closes** a goal that follows from the hypotheses by adding them up. Here it chains three
inequalities. Placeholders: `(x y r q : ℝ)`.

| Before | After |
|---|---|
| `h1 : x < r, h2 : r < q, h3 : q < y ⊢ x < y` | no goals |

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1: from the points to their hull, with a disk.** Every point of `S` is within distance `r` of `c`. Then so is
every point `y` of the hull. The convex set is the disk `Metric.closedBall c r` (R5), and R8 applies the
inclusion to `y`:

| Before | After `have hsub : convexHull ℝ S ⊆ Metric.closedBall c r := by …` |
|---|---|
| `hy : y ∈ (convexHull ℝ) S ⊢ dist y c ≤ r` | `hsub : (convexHull ℝ) S ⊆ Metric.closedBall c r ⊢ dist y c ≤ r` |

The exercise needs another convex set. Choose it so that membership of `x` is the fact you want about `x`.

**W2: from a linear function to a vector.** Given `f c = 1`, find `w` with `⟪w, c⟫_ℝ = 1`. Name the vector, then
rewrite (R14):

```lean-goal
⊢ ∃ w, ⟪w, c⟫_ℝ = 1
⊢ ⟪(InnerProductSpace.toDual ℝ E).symm f, c⟫_ℝ = 1
⊢ f c = 1
```

**W3: two half-spaces with no common point.** R4 gives a common point `x`. R6 with `at` turns both memberships
into inequalities, and R16 closes `False`.

---

## Traps

- `hv` compares vertices only. It says nothing about a point `x` of the hull until R5 and R8 have been used,
  once for each polygon.
- The half-plane must be open (`<`). With `≤` the last step gives `⟪v, x⟫_ℝ ≤ ⟪v, x⟫_ℝ`, which is no
  contradiction.
- `lt_irrefl _ hx` fails while `hx` is still displayed as `x ∈ {y | …}`: Lean cannot fill in the `_`. Use
  `rw [Set.mem_setOf_eq] at hx` first (R6).
- There is no lemma `isLinearMap_inner`. The linearity of `y ↦ ⟪v, y⟫_ℝ` is `(innerₛₗ ℝ v).isLinear` (R7).
- `f` from R13 is a function, but the goal `∃ v, …` wants a vector. `refine ⟨f, ?_⟩` is a type error; use the
  vector from R14.
- `v = 0` never separates two nonempty vertex sets, since `0 < 0` is false. If one set is empty, its hull is
  empty and every `v` works. The proof needs no separate case for this.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open the definitions | `unfold Separates solid` | R1 |
| split `↔` | `constructor` | R2 |
| assume an `∃` | `rintro ⟨v, hv⟩` | R3 |
| "disjoint" → a common point is absurd | `rw [Set.disjoint_left]; intro x hxA hxB` | R4 |
| hull inside a convex set | `refine convexHull_min ?_ ?_` | R5 |
| display `a ∈ {y \| Q y}` as `Q a` | `rw [Set.mem_setOf_eq]` (`at h`) | R6 |
| a half-plane is convex | `convex_halfSpace_lt (innerₛₗ ℝ v).isLinear _`, `convex_halfSpace_gt …` | R7 |
| use an inclusion | `have h := hsub hx` | R8 |
| `r < r` is absurd | `exact lt_irrefl _ h` | R9 |
| hull of a `Finset`: compact, closed | `S.finite_toSet.isCompact_convexHull ℝ`, then `.isClosed` | R10, R11 |
| a hull is convex | `convex_convexHull ℝ _` | R12 |
| separate two convex sets | `obtain ⟨f, r, q, hS, hrq, hT⟩ := geometric_hahn_banach_compact_closed h1 h2 h3 h4 hd` | R13 |
| linear function → vector | `(InnerProductSpace.toDual ℝ V2).symm f`, `rw [InnerProductSpace.toDual_symm_apply]` | R14 |
| vertex → point of the hull | `subset_convexHull ℝ _ ha` | R15 |
| chain inequalities | `linarith` | R16 |
