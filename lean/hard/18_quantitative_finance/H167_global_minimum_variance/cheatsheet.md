# H167 · The global minimum-variance portfolio: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), `linarith`
([E035](../../../easy/E035_linarith/problem.lean)), and
[M287](../../../medium/18_quantitative_finance/M287_two_asset_minimum_variance/problem.lean): variance as the
measure of a portfolio's risk and the minimum-variance idea for two assets.

**New here:** Mathlib's matrices acting on vectors (`*ᵥ`, `ᵥ*`, `⬝ᵥ`), the inverse matrix `S⁻¹`, positive
definite matrices (`Matrix.PosDef`), transposes, expanding a quadratic form, and these finance notions:

| Term | Meaning |
|---|---|
| covariance matrix `S` | `S i j` is the covariance of the returns of assets `i` and `j`; `S i i` is asset `i`'s variance |
| portfolio `w` | `w i` is the fraction of wealth in asset `i`; negative means a short sale |
| fully invested | the weights add up to 1: `∑ i, w i = 1` (the budget constraint) |
| portfolio variance | `w ⬝ᵥ (S *ᵥ w) = ∑ i, ∑ j, w i * S i j * w j`, the risk of the portfolio's return |
| positive definite | `S` is symmetric and every `w ≠ 0` has variance `> 0`: no mix of the assets is riskless |
| global minimum-variance portfolio | the fully invested portfolio of least variance, whatever the expected returns: `wStar S = c⁻¹ • (S⁻¹ *ᵥ 1)` with `c = 1 ⬝ᵥ (S⁻¹ *ᵥ 1)` |
| covariance of two portfolios | `x ⬝ᵥ (S *ᵥ y)`; it is symmetric in `x` and `y` because `S` is (milestone 3) |

The proof in one line: `S *ᵥ wStar S` is the constant vector `c⁻¹ • 1`, so any change `δ` that keeps the
budget (`∑ i, δ i = 0`) has zero covariance with `wStar S`, and the variance of `wStar S + δ` is the
variance of `wStar S` plus the variance of `δ`, which is `≥ 0`, and `> 0` unless `δ = 0`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`have`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`, or `P : (Fin k → ℝ) → Prop` for a vector). The step
  changes only the part inside `P (…)`, wherever it sits in a larger goal. `G` is any goal.
- Placeholders are written as Lean binders. `{k : ℕ}` is the number of entries, `A : Matrix (Fin k) (Fin k) ℝ`
  a square real matrix, `u v x y b : Fin k → ℝ` vectors, `t a : ℝ` numbers. `[NeZero k]` is a requirement
  (a *type class*): `k ≠ 0`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Matrix (Fin k) (Fin k) ℝ` | `k × k` real matrices, rows and columns numbered `0, …, k - 1` |
| `Fin k → ℝ` | a vector with `k` real entries (a portfolio) |
| `1` (a vector) | the all-ones vector; `1` (a matrix) is the identity matrix |
| `A *ᵥ v` | matrix times column vector: entry `i` is `∑ j, A i j * v j` |
| `x ᵥ* A` | row vector times matrix: entry `j` is `∑ i, x i * A i j` |
| `u ⬝ᵥ v` | the dot product `∑ i, u i * v i` |
| `t • v` | the scalar `t` times every entry of `v`; between two reals, `t • a` is `t * a` (R13) |
| `A⁻¹` | the inverse matrix (Lean's `Matrix.inv`; it is `0` if `A` is not invertible) |
| `Aᵀ`, `Aᴴ` | the transpose, and the conjugate transpose (the same thing over ℝ, R18) |
| `A.PosDef` | `A` is positive definite (symmetric, and `star x ⬝ᵥ A *ᵥ x > 0` for `x ≠ 0`) |
| `star x` | the conjugate of `x`; over ℝ it is `x` itself (R4) |
| `IsUnit A.det` | the determinant of `A` is invertible, i.e. `A` is invertible |
| `1 ⬝ᵥ S⁻¹ *ᵥ 1` | `1 ⬝ᵥ (S⁻¹ *ᵥ 1)`: `*ᵥ` binds tighter than `⬝ᵥ` |
| `(1 ⬝ᵥ S⁻¹ *ᵥ 1)⁻¹ • S⁻¹ *ᵥ 1` | `c⁻¹ • (S⁻¹ *ᵥ 1)`: `•` and `*ᵥ` group to the right |
| `a * 1 ⬝ᵥ v` | `a * (1 ⬝ᵥ v)`: `⬝ᵥ` binds tighter than `*` |
| `1 *ᵥ v` | the identity matrix times `v` (R10) |
| `case h` | the name of a side goal that a `rw` left behind (R9) |

---

## Part 1 · `one_dot_inv_one_pos` (milestone 1)

Statement: `0 < 1 ⬝ᵥ (S⁻¹ *ᵥ 1)`. The number `c = 1 ⬝ᵥ (S⁻¹ *ᵥ 1)` is the "variance" of the all-ones vector
under `S⁻¹`, and `S⁻¹` is positive definite because `S` is.

### Positive definite matrices

**R1 · `have h1 : (1 : Fin k → ℝ) ≠ 0 := one_ne_zero`** changes the **context**. With `[NeZero k]` the vectors
`Fin k → ℝ` have at least one entry, so the all-ones vector is not the zero vector. Write the type
`(1 : Fin k → ℝ)` out: a bare `1 ≠ 0` would be about numbers. Placeholders: `{k : ℕ} [NeZero k]`.

| Before | After |
|---|---|
| `⊢ G` | `h1 : 1 ≠ 0 ⊢ G` |

**R2 · `hA.inv`** (`Matrix.PosDef.inv`) changes the **context**: from `hA : A.PosDef`, the term `hA.inv` proves
`A⁻¹.PosDef`. Placeholders: `(A : Matrix (Fin k) (Fin k) ℝ) (hA : A.PosDef)`.

| Before | After `have hi := hA.inv` |
|---|---|
| `hA : A.PosDef ⊢ G` | `hi : A⁻¹.PosDef ⊢ G` |

**R3 · `hA.dotProduct_mulVec_pos hx`** (`Matrix.PosDef.dotProduct_mulVec_pos`) changes the **context**. The
lemma is `A.PosDef → x ≠ 0 → 0 < star x ⬝ᵥ A *ᵥ x`. Chain it after R2 to use it for `A⁻¹`:
`hA.inv.dotProduct_mulVec_pos hx`. Placeholders: `(x : Fin k → ℝ) (hx : x ≠ 0)`.

| Before | After `have h := hA.dotProduct_mulVec_pos hx` |
|---|---|
| `hx : x ≠ 0 ⊢ G` | `h : 0 < star x ⬝ᵥ A *ᵥ x ⊢ G` |

**R4 · `rw [star_trivial] at h`** changes the **context**: `star x` becomes `x` inside `h`. Mathlib states
positive definiteness for complex matrices too, where `star` conjugates; over ℝ it does nothing, but it is
still written, and `linarith` will not see through it (`exact h` does: over ℝ `star x` unfolds to `x`).
`rw [l] at h` rewrites the hypothesis `h` instead of the goal.

| Before | After |
|---|---|
| `h : 0 < star x ⬝ᵥ A *ᵥ x ⊢ 0 < x ⬝ᵥ A *ᵥ x` | `h : 0 < x ⬝ᵥ A *ᵥ x ⊢ 0 < x ⬝ᵥ A *ᵥ x` |

**W1: R3, then R4.** For a positive definite `A` and `hx : x ≠ 0`:

```lean-goal
⊢ 0 < x ⬝ᵥ A *ᵥ x
```

`have h := hA.dotProduct_mulVec_pos hx` adds `h : 0 < star x ⬝ᵥ A *ᵥ x`, `rw [star_trivial] at h` turns it
into the goal, and `exact h` closes it.

---

## Part 2 · `mulVec_wStar` (milestone 2)

Statement: `S *ᵥ wStar S = (1 ⬝ᵥ (S⁻¹ *ᵥ 1))⁻¹ • 1`. This is the first-order condition of the optimisation:
the marginal variance `S *ᵥ wStar S` is the same for every asset.

### Inverses and products with vectors

**R5 · `(isUnit_iff_isUnit_det A).1 hA.isUnit`** changes the **context**. `hA.isUnit : IsUnit A`
(`Matrix.PosDef.isUnit`) says `A` is invertible, and `Matrix.isUnit_iff_isUnit_det` turns that into the form
R9 needs, `IsUnit A.det`.

| Before | After `have hdet : IsUnit A.det := …` |
|---|---|
| `hA : A.PosDef ⊢ G` | `hdet : IsUnit A.det ⊢ G` |

**R6 · `unfold f`** changes the **goal**: the defined name `f` is replaced by its body. The guide's `tilt A b`
is `2 • (A⁻¹ *ᵥ b)`.

| Before | After `unfold tilt` |
|---|---|
| `⊢ P (tilt A b)` | `⊢ P (2 • A⁻¹ *ᵥ b)` |

**R7 · `rw [mulVec_smul]`** changes the **goal**. The lemma is `A *ᵥ (t • v) = t • A *ᵥ v`: the scalar comes
out of the product. Placeholders: `(t : ℝ) (v : Fin k → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (A *ᵥ t • v)` | `⊢ P (t • A *ᵥ v)` |

**R8 · `rw [mulVec_mulVec]`** changes the **goal**. The lemma is `A *ᵥ (B *ᵥ v) = (A * B) *ᵥ v`: two products
with a vector become one product with the matrix `A * B`. Placeholders: `(A B : Matrix (Fin k) (Fin k) ℝ)`.

| Before | After |
|---|---|
| `⊢ P (A *ᵥ B *ᵥ v)` | `⊢ P ((A * B) *ᵥ v)` |

**R9 · `rw [mul_nonsing_inv A hdet]`** changes the **goal**. The lemma is `IsUnit A.det → A * A⁻¹ = 1`. Without
the argument, `rw [mul_nonsing_inv]` leaves the side goal `IsUnit A.det` (named `case h`) after the
main one. Placeholders: `(hdet : IsUnit A.det)`.

| Before | After `rw [mul_nonsing_inv]` | After `rw [mul_nonsing_inv A hdet]` |
|---|---|---|
| `⊢ P (A * A⁻¹)` | `⊢ P 1`, then `⊢ IsUnit A.det` | `⊢ P 1` |

**R10 · `rw [one_mulVec]`** changes the **goal**: `1 *ᵥ v = v`, the identity matrix does nothing. If the goal
then reads `X = X`, `rw` closes it by itself.

| Before | After |
|---|---|
| `⊢ P (1 *ᵥ v)` | `⊢ P v` |

**W2: undoing an inverse through a scalar.** `unfold tilt`, then R7, R8, R9 (with `hdet`), R10, which also
closes the goal:

```lean-goal
⊢ A *ᵥ tilt A b = 2 • b
⊢ A *ᵥ 2 • A⁻¹ *ᵥ b = 2 • b
⊢ 2 • A *ᵥ A⁻¹ *ᵥ b = 2 • b
⊢ 2 • (A * A⁻¹) *ᵥ b = 2 • b
⊢ 2 • 1 *ᵥ b = 2 • b
```

---

## Part 3 · `wStar_budget`

Statement: `∑ i, wStar S i = 1`. The optimal portfolio is fully invested: `wStar S` is `S⁻¹ *ᵥ 1` divided by
the sum of its own weights.

### Dot products, sums and scalars

**R11 · `rw [← one_dotProduct]`** changes the **goal**. The lemma is `one_dotProduct : 1 ⬝ᵥ v = ∑ i, v i`;
right to left it turns a sum into a dot product with `1`, which the matrix lemmas understand.

| Before | After |
|---|---|
| `⊢ P (∑ i, v i)` | `⊢ P (1 ⬝ᵥ v)` |

**R12 · `rw [dotProduct_smul]`** changes the **goal**. The lemma is `v ⬝ᵥ t • u = t • (v ⬝ᵥ u)`: a scalar on the
right of a dot product comes out. Each `rw` handles one dot product (the first it finds and its copies);
repeat it for others.

| Before | After |
|---|---|
| `⊢ P (v ⬝ᵥ t • u)` | `⊢ P (t • (v ⬝ᵥ u))` |

**R13 · `rw [smul_eq_mul]`** changes the **goal**: `a • b = a * b` when both are real numbers.

| Before | After |
|---|---|
| `⊢ P (a • b)` | `⊢ P (a * b)` |

**R14 · `rw [inv_mul_cancel₀ ha]`** changes the **goal**. The lemma is `a ≠ 0 → a⁻¹ * a = 1`. Placeholders:
`(a : ℝ) (ha : a ≠ 0)`.

| Before | After |
|---|---|
| `ha : a ≠ 0 ⊢ P (a⁻¹ * a)` | `ha : a ≠ 0 ⊢ P 1` |

**R15 · `ha.ne'`** gives a term: from `ha : 0 < a`, `ha.ne' : a ≠ 0`. Use it inline, as in
`inv_mul_cancel₀ (one_dot_inv_one_pos S hS).ne'`.

| Before | After `have hne := ha.ne'` |
|---|---|
| `ha : 0 < a ⊢ G` | `hne : a ≠ 0 ⊢ G` |

**W4: the sum of a scaled vector.** R11 (right to left), R12, R13, then R11 (left to right), which closes
the goal:

```lean-goal
⊢ ∑ i, (t • v) i = t * ∑ i, v i
⊢ 1 ⬝ᵥ t • v = t * ∑ i, v i
⊢ t • (1 ⬝ᵥ v) = t * ∑ i, v i
⊢ t * 1 ⬝ᵥ v = t * ∑ i, v i
```

---

## Part 4 · `wStar_variance`

Statement: `wStar S ⬝ᵥ (S *ᵥ wStar S) = (1 ⬝ᵥ (S⁻¹ *ᵥ 1))⁻¹`. The least variance is `1 / c`. Milestone 2
replaces `S *ᵥ wStar S` by `c⁻¹ • 1`, and the dot product of `wStar S` with `1` is the sum of its weights,
which is 1 by Part 3.

**R16 · `rw [dotProduct_one]`** changes the **goal**. The lemma is `v ⬝ᵥ 1 = ∑ i, v i` (R11 with the `1` on
the other side).

| Before | After |
|---|---|
| `⊢ P (v ⬝ᵥ 1)` | `⊢ P (∑ i, v i)` |

**R17 · `rw [mul_one]`** changes the **goal**: `a * 1 = a`.

| Before | After |
|---|---|
| `⊢ P (a * 1)` | `⊢ P a` |

---

## Part 5 · `dot_mulVec_symm` (milestone 3)

Statement: `x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x)`. Moving `S` from one side of the dot product to the other
transposes it (W3), and a covariance matrix is its own transpose.

### Symmetry: transposes

**R18 · `rw [← conjTranspose_eq_transpose_of_trivial]`** changes the **goal**. The lemma is `Aᴴ = Aᵀ` (over ℝ
the conjugate transpose is the transpose). Right to left it turns `Aᵀ` into `Aᴴ`, the form that
positive definiteness speaks about. Placeholders: `(A B : Matrix (Fin k) (Fin k) ℝ)`.

| Before | After |
|---|---|
| `⊢ Aᵀ = B` | `⊢ Aᴴ = B` |

**R19 · `hA.isHermitian.eq`** closes the goal `Aᴴ = A`. `hA.isHermitian` (`Matrix.PosDef.isHermitian`) says `A`
is Hermitian, and `.eq` (`Matrix.IsHermitian.eq`) turns that into the equation.

| Before | After `exact hA.isHermitian.eq` |
|---|---|
| `hA : A.PosDef ⊢ Aᴴ = A` | no goal |

**R20 · `rw [dotProduct_mulVec]`** changes the **goal**. The lemma is `x ⬝ᵥ A *ᵥ y = x ᵥ* A ⬝ᵥ y`: the matrix
moves from the right vector to the left one. It rewrites the first match only (and its copies).

| Before | After |
|---|---|
| `⊢ P (x ⬝ᵥ A *ᵥ y)` | `⊢ P (x ᵥ* A ⬝ᵥ y)` |

**R21 · `rw [dotProduct_comm]`** changes the **goal**: `u ⬝ᵥ v = v ⬝ᵥ u`, applied to the first dot product
`rw` finds. It is in the root namespace: `Matrix.dotProduct_comm` does not exist.

| Before | After |
|---|---|
| `⊢ P (u ⬝ᵥ v)` | `⊢ P (v ⬝ᵥ u)` |

**R22 · `rw [← vecMul_transpose]`** changes the **goal**. The lemma is `x ᵥ* Aᵀ = A *ᵥ x`; right to left it
writes a column product as a row product with the transpose.

| Before | After |
|---|---|
| `⊢ P (A *ᵥ x)` | `⊢ P (x ᵥ* Aᵀ)` |

**W3: moving a matrix across a dot product transposes it.** R20, R21, then R22 left to right, which closes
the goal. With `Aᵀ = A` (R18, R19) this is the symmetry of milestone 3:

```lean-goal
⊢ x ⬝ᵥ Aᵀ *ᵥ y = y ⬝ᵥ A *ᵥ x
⊢ x ᵥ* Aᵀ ⬝ᵥ y = y ⬝ᵥ A *ᵥ x
⊢ y ⬝ᵥ x ᵥ* Aᵀ = y ⬝ᵥ A *ᵥ x
```

---

## Part 6 · `variance_split` (milestone 4)

Statement: for `hw : ∑ i, w i = 1`,
`w ⬝ᵥ (S *ᵥ w) = wStar S ⬝ᵥ (S *ᵥ wStar S) + (w - wStar S) ⬝ᵥ (S *ᵥ (w - wStar S))`. Expand the last term into
four dot products, make the two cross terms equal (milestone 3), replace `S *ᵥ wStar S` (milestone 2) and
use both budgets; `ring` finishes.

### Expanding a quadratic form

**R23 · `rw [mulVec_sub]`** changes the **goal**: `A *ᵥ (u - v) = A *ᵥ u - A *ᵥ v`.

| Before | After |
|---|---|
| `⊢ P (A *ᵥ (u - v))` | `⊢ P (A *ᵥ u - A *ᵥ v)` |

**R24 · `rw [dotProduct_sub]`, `rw [sub_dotProduct]`** change the **goal**: a difference comes out of a dot
product, on the right (`x ⬝ᵥ (u - v) = x ⬝ᵥ u - x ⬝ᵥ v`) or on the left
(`(u - v) ⬝ᵥ y = u ⬝ᵥ y - v ⬝ᵥ y`). After R23 the expansion needs `dotProduct_sub` once and
`sub_dotProduct` twice.

| Before | After `rw [dotProduct_sub]` |
|---|---|
| `⊢ P (x ⬝ᵥ (u - v))` | `⊢ P (x ⬝ᵥ u - x ⬝ᵥ v)` |

| Before | After `rw [sub_dotProduct]` |
|---|---|
| `⊢ P ((u - v) ⬝ᵥ y)` | `⊢ P (u ⬝ᵥ y - v ⬝ᵥ y)` |

**W5: expanding `(u - v) ⬝ᵥ A *ᵥ (u - v)`.** R23, then R24 three times; `ring` closes the rest (it treats each
dot product as an unknown):

```lean-goal
⊢ (u - v) ⬝ᵥ A *ᵥ (u - v) = u ⬝ᵥ A *ᵥ u - u ⬝ᵥ A *ᵥ v - v ⬝ᵥ A *ᵥ u + v ⬝ᵥ A *ᵥ v
⊢ (u - v) ⬝ᵥ (A *ᵥ u - A *ᵥ v) = u ⬝ᵥ A *ᵥ u - u ⬝ᵥ A *ᵥ v - v ⬝ᵥ A *ᵥ u + v ⬝ᵥ A *ᵥ v
⊢ u ⬝ᵥ A *ᵥ u - v ⬝ᵥ A *ᵥ u - (u ⬝ᵥ A *ᵥ v - v ⬝ᵥ A *ᵥ v) = u ⬝ᵥ A *ᵥ u - u ⬝ᵥ A *ᵥ v - v ⬝ᵥ A *ᵥ u + v ⬝ᵥ A *ᵥ v
```

In the exercise the two cross terms `wStar S ⬝ᵥ S *ᵥ w` and `w ⬝ᵥ S *ᵥ wStar S` are different unknowns to
`ring` until milestone 3 makes them equal (`rw [dot_mulVec_symm S hS (wStar S) w]`).

---

## Part 7 · `wStar_min_variance`

Statement: for `hw : ∑ i, w i = 1`, `wStar S ⬝ᵥ (S *ᵥ wStar S) ≤ w ⬝ᵥ (S *ᵥ w)`. By milestone 4 the right side
is the left side plus the variance of `w - wStar S`, which is `≥ 0`.

### Inequalities and contradiction

**R25 · `hA.posSemidef.dotProduct_mulVec_nonneg x`** changes the **context**. `hA.posSemidef`
(`Matrix.PosDef.posSemidef`) weakens positive definite to positive semidefinite, and
`Matrix.PosSemidef.dotProduct_mulVec_nonneg` gives `0 ≤ star x ⬝ᵥ A *ᵥ x` for every `x`, with no `x ≠ 0`
needed. Then R4 removes the `star`.

| Before | After `have h := hA.posSemidef.dotProduct_mulVec_nonneg x` |
|---|---|
| `hA : A.PosDef ⊢ G` | `h : 0 ≤ star x ⬝ᵥ A *ᵥ x ⊢ G` |

**R26 · `linarith`** **closes** a goal that follows linearly from hypotheses in the context (an `≤`, `<`, `=`
or `False`). It treats each non-linear piece, such as `x ⬝ᵥ A *ᵥ x`, as an unknown, so it matches pieces
only when they are written the same way: `star (w - wStar S) ⬝ᵥ …` and `(w - wStar S) ⬝ᵥ …` are different
unknowns to it.

| Before | After |
|---|---|
| `h : 0 ≤ q ⊢ a ≤ a + q` | no goal |

---

## Part 8 · `wStar_unique`

Statement: for `hw : ∑ i, w i = 1` and `h : w ⬝ᵥ (S *ᵥ w) = wStar S ⬝ᵥ (S *ᵥ wStar S)`, `w = wStar S`. After
milestone 4, `h` says the variance of `w - wStar S` is 0; if `w ≠ wStar S` it would be `> 0`.

**R27 · `by_contra hne`** changes the **goal and the context**: to prove `a = b`, assume `hne : ¬a = b` and
prove `False`.

| Before | After |
|---|---|
| `⊢ u = v` | `hne : ¬u = v ⊢ False` |

**R28 · `sub_ne_zero.2 hne`** gives a term. The lemma is `sub_ne_zero : a - b ≠ 0 ↔ a ≠ b`, and `.2` uses it
from right to left. `¬u = v` and `u ≠ v` are the same, so `hne` fits. Feed the result to R3.

| Before | After `have hd := sub_ne_zero.2 hne` |
|---|---|
| `hne : ¬u = v ⊢ G` | `hd : u - v ≠ 0 ⊢ G` |

**W6: a non-positive quadratic form forces equal vectors.** With `h : (u - v) ⬝ᵥ A *ᵥ (u - v) ≤ 0` and
`hA : A.PosDef`:
`by_contra hne` (R27), `have hpos := hA.dotProduct_mulVec_pos (sub_ne_zero.2 hne)` (R28, R3),
`rw [star_trivial] at hpos` (R4), then `linarith` (R26) closes:

```lean-goal
⊢ u = v
⊢ False
```

---

## Traps

- `dotProduct_mulVec_pos` and `dotProduct_mulVec_nonneg` are stated with `star x`. Over ℝ it changes nothing,
  and `exact` sees through it, but `linarith` sees a different term until `rw [star_trivial] at h` (R4)
  removes it.
- `∑ i, wStar S i` is a sum, not a dot product: the matrix lemmas only apply after
  `rw [← one_dotProduct]` (R11). The reverse, `v ⬝ᵥ 1`, becomes a sum with `dotProduct_one` (R16).
- `rw [mul_nonsing_inv]` with no argument leaves a side goal `IsUnit S.det`; pass `S hdet` (R9). `hdet`
  comes from `hS.isUnit` through `isUnit_iff_isUnit_det` (R5).
- `rw [dotProduct_mulVec]` and `rw [dotProduct_comm]` rewrite only the first match (and its exact copies).
  Check the infoview after each one: the other side of the equation is untouched.
- `rw [hT]` with `hT : Sᵀ = S` rewrites only `Sᵀ`. Rewriting the other way (`← hT`) would replace every `S`.
- In milestone 4, use milestone 3 before milestone 2. Once `S *ᵥ wStar S` is replaced by `c⁻¹ • 1`, the cross
  term `wStar S ⬝ᵥ S *ᵥ w` stays, and `ring` stops at
  `w ⬝ᵥ S *ᵥ w = (1 ⬝ᵥ S⁻¹ *ᵥ 1)⁻¹ + w ⬝ᵥ S *ᵥ w - wStar S ⬝ᵥ S *ᵥ w`.
- `dotProduct_comm` is in the root namespace; `Matrix.dotProduct_comm` does not exist. `*ᵥ` is notation of
  `open Matrix`; without it the infoview shows `S.mulVec v`.
- `wStar S` divides by `c`. Lean's `x⁻¹` is `0` at `x = 0`, so Part 3 needs `c ≠ 0` (milestone 1, R15) and
  `[NeZero k]` (for `k = 0` the budget sum is `0`).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| all-ones vector is nonzero | `have h1 : (1 : Fin k → ℝ) ≠ 0 := one_ne_zero` | R1 |
| `S⁻¹` is positive definite | `hS.inv` | R2 |
| `0 < x ⬝ᵥ A *ᵥ x` for `x ≠ 0` | `have h := hA.dotProduct_mulVec_pos hx` then `rw [star_trivial] at h` | R3, R4 |
| `0 ≤ x ⬝ᵥ A *ᵥ x` for every `x` | `have h := hA.posSemidef.dotProduct_mulVec_nonneg x` then R4 | R25, R4 |
| `S` is invertible | `have hdet : IsUnit S.det := (isUnit_iff_isUnit_det S).1 hS.isUnit` | R5 |
| unfold a definition | `unfold wStar` | R6 |
| scalar out of `A *ᵥ (t • v)` / `v ⬝ᵥ t • u` | `rw [mulVec_smul]` / `rw [dotProduct_smul]` | R7, R12 |
| `A *ᵥ (B *ᵥ v) → (A * B) *ᵥ v` | `rw [mulVec_mulVec]` | R8 |
| `A * A⁻¹ → 1`, `1 *ᵥ v → v` | `rw [mul_nonsing_inv A hdet, one_mulVec]` | R9, R10 |
| sum ↔ dot product with `1` | `rw [← one_dotProduct]` / `rw [dotProduct_one]` | R11, R16 |
| `•` between reals → `*` | `rw [smul_eq_mul]` | R13 |
| `a⁻¹ * a → 1`, `a * 1 → a` | `rw [inv_mul_cancel₀ ha, mul_one]` | R14, R17 |
| `0 < a` → `a ≠ 0` | `ha.ne'` | R15 |
| `Sᵀ = S` | `rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.isHermitian.eq` | R18, R19 |
| move `A` across `⬝ᵥ`, swap sides | `rw [dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose]` | R20–R22 |
| expand `(u - v) ⬝ᵥ A *ᵥ (u - v)` | `rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]` | R23, R24 |
| finish a linear (in)equality | `linarith` | R26 |
| prove `a = b` by contradiction | `by_contra hne` | R27 |
| `¬a = b` → `a - b ≠ 0` | `sub_ne_zero.2 hne` | R28 |
| see the state | infoview | |
