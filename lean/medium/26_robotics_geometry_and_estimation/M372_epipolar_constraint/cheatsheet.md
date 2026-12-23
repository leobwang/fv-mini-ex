# M372 · The epipolar constraint and the essential matrix: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's cross product `⨯₃`, the lemmas that
move scalars and matrices through `*ᵥ` and `⬝ᵥ`, and determinants of 3×3 matrices.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. A bracket such as `[AddGroup V]` is a requirement on `V` (a *type
  class*). Each entry says which familiar types meet it.
- Any `rw [lemma]` shown on the goal also works on a hypothesis: `rw [lemma] at h` (R17).
- With `open Matrix` (the exercise has it) you can drop the prefix: `mulVec_smul` is `Matrix.mulVec_smul`.

## Reading the goals

| You see | It means |
|---|---|
| `Fin 3 → ℝ` | a point or vector in 3-D: a function giving its three coordinates `v 0`, `v 1`, `v 2` |
| `(crossProduct t) v` | the cross product `t ⨯₃ v`. The infoview prints this form; you may type either |
| `skew t`, `essential R t` | the exercise's matrices: `skew t` is a literal built from `t`, `essential R t` is `skew t * R` |
| `!![a, b; c, d]`, `![a, b]` | the matrix with rows `a b` and `c d`; the vector with coordinates `a`, `b` |
| `M *ᵥ v` | matrix `M` times column vector `v` |
| `M *ᵥ N *ᵥ v` | `M *ᵥ (N *ᵥ v)` |
| `v ⬝ᵥ w` | the dot product, a real number |
| `v ⬝ᵥ M *ᵥ w` | `v ⬝ᵥ (M *ᵥ w)`: `*ᵥ` binds tighter than `⬝ᵥ` |
| `c • v` | the scalar `c` times every coordinate of `v`; for a number `a`, `c • a` is `c * a` |
| `c • v ⬝ᵥ w` against `c • (v ⬝ᵥ w)` | `(c • v) ⬝ᵥ w`: the scalar is still on the vector. In the second it is in front |
| `(fun i => i) ⟨0, ⋯⟩` | the index `0`, printed this way after `fin_cases` |
| `M.det` | the determinant |

---

## Part 1 · `skew_mulVec`

Statement: `skew t *ᵥ v = t ⨯₃ v`. Multiplying by the matrix `skew t` is the same as taking the cross product
with `t` on the left. It is an equation of vectors, so compare the three coordinates.

### A vector equation, coordinate by coordinate

**R2 · `rw [cross_apply]`** changes the **goal**: the cross product becomes a vector with three explicit
coordinates. Placeholders: `(a b : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((crossProduct a) b)` | `⊢ P ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]` |

**R3 · `ext i`** changes the **goal and the context**: two vectors are equal when every coordinate is.
Placeholders: `(v w : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `⊢ v = w` | `i : Fin 3 ⊢ v i = w i` |

**R4 · `fin_cases i`** changes the **goal list and the context**: `i` leaves the context, and there is one goal
for each value `0, 1, 2`. Placeholders: `(P : Fin 3 → Prop)`.

| Before | After |
|---|---|
| `i : Fin 3 ⊢ P i` | `⊢ P ((fun i => i) ⟨0, ⋯⟩)`, `⊢ P ((fun i => i) ⟨1, ⋯⟩)`, `⊢ P ((fun i => i) ⟨2, ⋯⟩)` |

### Evaluating one coordinate

Give R5–R7 to `simp` together with the name of your matrix:
`simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_three]`. It then reads off the entries of the literal by
itself (R8). The entries below show what each name does.

**R5 · `Matrix.mulVec`** changes the **goal**: coordinate `i` of `M *ᵥ v` becomes row `i` of `M` dotted with
`v`. Placeholders: `(M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (i : Fin 3)`.

| Before | After |
|---|---|
| `⊢ P ((M *ᵥ v) i)` | `⊢ P ((fun j => M i j) ⬝ᵥ v)` |

**R6 · `dotProduct`** changes the **goal**: a dot product becomes a sum over the index. Placeholders:
`(v w : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (v ⬝ᵥ w)` | `⊢ P (∑ i, v i * w i)` |

**R7 · `Fin.sum_univ_three`** changes the **goal**: a sum over `Fin 3` becomes three terms. Placeholders:
`(f : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1 + f 2)` |

**R8 · `simp [D]`** changes the **goal**: a named matrix is unfolded and its entry is read off. Placeholders:
`D (a b : ℝ) := !![a, b; b, a]`.

| Before | After |
|---|---|
| `⊢ P (D a b 0 1)` | `⊢ P b` |

**R9 · `ring`** **closes** an equation that holds in every commutative ring, such as two sums with the terms
and factors in a different order. Placeholders: `(a b c d : ℝ)`.

| Before | After |
|---|---|
| `⊢ -(a * b) + c * d = d * c - b * a` | no goal left |

**W1: the whole pattern on a 2×2 matrix.** `D a b *ᵥ v = ![b * v 1 + a * v 0, a * v 1 + b * v 0]`. After R3
and R4, `simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]` leaves two goals, which `ring` closes:

```lean-goal
⊢ a * v 0 + b * v 1 = b * v 1 + a * v 0
⊢ b * v 0 + a * v 1 = a * v 1 + b * v 0
```

**W2: what plain `simp [D]` leaves.** Without R5–R7 the coordinates of `v` appear as `vecHead v` (the first
one) and `vecHead (vecTail v)` (the second one). `ring` does not know that these are `v 0` and `v 1`:

```lean-goal
⊢ a * vecHead v + b * vecHead (vecTail v) = b * v 1 + a * v 0
```

---

## Part 2 · `epipolar_constraint`

Statement: if `X' = R *ᵥ X + t`, `X = z • x`, `X' = z' • x'` and both depths are nonzero, then
`x' ⬝ᵥ (essential R t *ᵥ x) = 0`. In words: `t`, `R X` and `X'` lie in one plane, so `X'` is perpendicular to
`t × (R X)`. First prove that for `X` and `X'`, then divide by the depths. No coordinates are needed. (Only
`z ≠ 0` is essential: the statement also holds for `z' = 0`. This route divides by both, so it uses `hz'` too.)

### Adding facts

**R1 · `have h : T := proof`** changes the **context**: it adds `h`. The goal stays the same. Placeholders:
`(T G : Prop)`. If you write it as `have h : T := by …`, indent the proof lines further than `have`.

| Before | After |
|---|---|
| `⊢ G` | `h : T ⊢ G` |

### The motion and the essential matrix

**R10 · `rw [add_sub_cancel_right]`** changes the **goal**. The lemma is `a + b - b = a`. Placeholders:
`{V : Type} [AddGroup V] (a b : V)`. Here `V` has `+`, `0` and `-`; the vectors `Fin 3 → ℝ` qualify.

| Before | After |
|---|---|
| `⊢ P (a + b - b)` | `⊢ P a` |

**R11 · `rw [F]`** changes the **goal**: a defined name with its arguments becomes its body. Placeholders:
`F (M N : Matrix (Fin 2) (Fin 2) ℝ) := M * N`.

| Before | After |
|---|---|
| `⊢ P (F M N)` | `⊢ P (M * N)` |

**R12 · `rw [← mulVec_mulVec]`** changes the **goal**. The lemma is `M *ᵥ (N *ᵥ v) = (M * N) *ᵥ v`, and right to
left it applies the two matrices one after the other. Placeholders:
`(M N : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((M * N) *ᵥ v)` | `⊢ P (M *ᵥ N *ᵥ v)` |

### Cross-product algebra

**R13 · `rw [map_sub]`** changes the **goal**: `u ⨯₃ ·` distributes over a difference. In Mathlib
`crossProduct u` is a linear map, so the general lemma `map_sub : f (a - b) = f a - f b` applies. Placeholders
for R13, R14 and R16: `(u v w : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((crossProduct u) (v - w))` | `⊢ P ((crossProduct u) v - (crossProduct u) w)` |

**R14 · `rw [cross_self]`** changes the **goal**: the cross product of a vector with itself is `0`.

| Before | After |
|---|---|
| `⊢ P ((crossProduct u) u)` | `⊢ P 0` |

**R15 · `rw [sub_zero]`** changes the **goal**. The lemma is `a - 0 = a`. Placeholders:
`{V : Type} [AddGroup V] (a : V)`.

| Before | After |
|---|---|
| `⊢ P (a - 0)` | `⊢ P a` |

**R16 · `rw [dot_cross_self]`** changes the **goal**: `u ⨯₃ v` is perpendicular to `v`, so the dot product is `0`.

| Before | After |
|---|---|
| `⊢ P (v ⬝ᵥ (crossProduct u) v)` | `⊢ P 0` |

**W3: dropping a multiple of `u`.** `u ⨯₃ (v + u) = u ⨯₃ v`. Here the vector is a sum, so use `map_add`, then R14,
then `add_zero`:

```lean-goal
⊢ (crossProduct u) (v + u) = (crossProduct u) v
⊢ (crossProduct u) v + (crossProduct u) u = (crossProduct u) v
⊢ (crossProduct u) v + 0 = (crossProduct u) v
```

### Taking the scale factors out of a hypothesis

**R17 · `rw [e] at h`** changes the **context**: `h` is rewritten and the goal stays the same. Placeholders:
`{α : Type} (a b : α) (Q : α → Prop) (e : a = b)`.

| Before | After |
|---|---|
| `h : Q a ⊢ G` | `h : Q b ⊢ G` |

**R18 · `rw [mulVec_smul]`** changes the **goal**: a scalar on the vector moves in front of the product.
Placeholders for R18–R20: `(M : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (v w : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (M *ᵥ c • v)` | `⊢ P (c • M *ᵥ v)` |

**R19 · `rw [smul_dotProduct]`** changes the **goal**: a scalar on the left vector moves in front of the dot
product.

| Before | After |
|---|---|
| `⊢ P (c • v ⬝ᵥ w)` | `⊢ P (c • (v ⬝ᵥ w))` |

**R20 · `rw [dotProduct_smul]`** changes the **goal**: the same for a scalar on the right vector.

| Before | After |
|---|---|
| `⊢ P (v ⬝ᵥ c • w)` | `⊢ P (c • (v ⬝ᵥ w))` |

**R21 · `rw [smul_eq_zero] at h`** changes the **context**: a product is zero only if one factor is.
Placeholders: `(c a : ℝ) (G : Prop)`.

| Before | After |
|---|---|
| `h : c • a = 0 ⊢ G` | `h : c = 0 ∨ a = 0 ⊢ G` |

**R22 · `have hB := h.resolve_left ha`** changes the **context**: when the left side of an "or" is false, the
right side holds. Placeholders: `(A B G : Prop) (ha : ¬A)`; `z ≠ 0` is `¬(z = 0)`, so it can play the role of
`ha`. As a term, `h.resolve_left ha : B` also works inside `exact`.

| Before | After |
|---|---|
| `h : A ∨ B ⊢ G` | `h : A ∨ B, hB : B ⊢ G` |

**W4: cancelling two nonzero scale factors.** With `ha : a ≠ 0` and `hb : b ≠ 0`, the hypothesis `h` changes like
this under R19, R20, R21, R21. Then `exact (h.resolve_left ha).resolve_left hb` closes the goal.

| Step | State |
|---|---|
| start | `h : a • v ⬝ᵥ b • w = 0 ⊢ v ⬝ᵥ w = 0` |
| R19 | `h : a • (v ⬝ᵥ b • w) = 0 ⊢ v ⬝ᵥ w = 0` |
| R20 | `h : a • b • (v ⬝ᵥ w) = 0 ⊢ v ⬝ᵥ w = 0` |
| R21 | `h : a = 0 ∨ b • (v ⬝ᵥ w) = 0 ⊢ v ⬝ᵥ w = 0` |
| R21 | `h : a = 0 ∨ b = 0 ∨ v ⬝ᵥ w = 0 ⊢ v ⬝ᵥ w = 0` |

---

## Part 3 · `essential_det`

Statement: `(essential R t).det = 0`. The skew factor is already singular, because `t` is sent to `t × t = 0`. In
Lean the 3×3 determinant formula is the shorter way. It uses R1, R8, R9 and R11 again.

**R23 · `det_fin_three`** changes the **goal**: a 3×3 determinant becomes its six products. In the exercise, give
it to `simp` together with the name of the matrix. Placeholders: `(M : Matrix (Fin 3) (Fin 3) ℝ)`. Before:

```lean-goal
⊢ P M.det
```

After, `P (…)` holds
`M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0`.

**R24 · `rw [det_mul]`** changes the **goal**: the determinant of a product is the product of the determinants.
Placeholders: `(M N : Matrix (Fin 3) (Fin 3) ℝ)`.

| Before | After |
|---|---|
| `⊢ P (M * N).det` | `⊢ P (M.det * N.det)` |

**R25 · `rw [zero_mul]`** changes the **goal**. The lemma is `0 * a = 0`. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (0 * a)` | `⊢ P 0` |

**W5: a singular factor makes the product singular.** `N a b := !![a, b; b * a, b * b]` has determinant `0`, and
`M` is any 2×2 matrix. After `have h : (N a b).det = 0`, apply R24, `rw [h]`, R25:

```lean-goal
⊢ (N a b * M).det = 0
⊢ (N a b).det * M.det = 0
⊢ 0 * M.det = 0
```

---

## Traps

- Replace `sorry` with `by …` on its own line; leave the `-- END SPEC` line alone. A `by` typed on the marker line
  becomes part of the comment.
- **`grind` and `try?` are banned**: after a full unfold to coordinates `grind` closes the constraint and hides the
  geometry. Use the cross-product lemmas R12–R16.
- The cross product is `⨯₃` (the character U+2A2F, then subscript 3), not `×₃` with the usual times sign. Copy it
  from the statement, or write `crossProduct t v`. The notation exists only under `open Matrix`.
- `simp [skew]` alone leaves `vecHead` and `vecTail`, and `ring` then fails (W2). Name
  `Matrix.mulVec, dotProduct, Fin.sum_univ_three` as well.
- `rw [skew_mulVec]` needs `skew t *ᵥ …` in the goal. In `(skew t * R) *ᵥ X` there is no such term yet: use R12
  first.
- `mulVec_mulVec` joins two matrices, and here you need to split them: write the `←`.
- `dot_cross_self` is `v ⬝ᵥ (u ⨯₃ v) = 0`. Its sibling `dot_self_cross` is `u ⬝ᵥ (u ⨯₃ v) = 0`, and `rw` with it
  fails here.
- `hx : X = z • x` rewrites the point `X`, not the ray `x`. The goal contains only rays, so `rw [hx]` on the goal
  fails: prove the fact for the points first, then use `rw [hx, hx'] at h`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add a fact | `have h : T := by …` | R1 |
| cross product → coordinates | `rw [cross_apply]` | R2 |
| vector equation → 3 coordinates | `ext i; fin_cases i` | R3, R4 |
| evaluate a coordinate of `M *ᵥ v` | `simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_three]` | R5–R8 |
| same terms, other order | `ring` | R9 |
| `a + b - b → a` / `a - 0 → a` | `rw [add_sub_cancel_right]` / `rw [sub_zero]` | R10, R15 |
| unfold a definition | `rw [essential]` | R11 |
| product matrix → one after the other | `rw [← mulVec_mulVec]` | R12 |
| `u × (v - w)` / `u × u` / `v · (u × v)` | `rw [map_sub]` / `rw [cross_self]` / `rw [dot_cross_self]` | R13, R14, R16 |
| rewrite a hypothesis | `rw [e] at h` | R17 |
| scalars to the front | `rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at h` | R18–R20 |
| `c • a = 0 → c = 0 ∨ a = 0` | `rw [smul_eq_zero] at h` | R21 |
| drop the impossible case | `h.resolve_left ha` | R22 |
| determinant of a 3×3 literal | `simp [D, det_fin_three]`, then `ring` | R23, R9 |
| determinant of a product / `0 * a` | `rw [det_mul]` / `rw [zero_mul]` | R24, R25 |
| see the state | infoview | |
