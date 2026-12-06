# H168 · The tangency portfolio maximises the Sharpe ratio: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033);
[M126](../../../medium/08_quantum_computing/M126_hadamard_gate/problem.lean): Mathlib matrices and
`Real.sqrt`. [H167](../H167_global_minimum_variance/problem.lean), the problem just before this one,
teaches the same positive-definite, inverse and symmetry API (`hA.inv`, `dotProduct_mulVec_pos`,
`mul_nonsing_inv`, `Aᴴ = A`); R1–R12 here repeat it briefly, so skim them if you did H167. Its
milestone `dot_mulVec_symm` is milestone 2 here.
[M287](../../../medium/18_quantitative_finance/M287_two_asset_minimum_variance/problem.lean)
is the two-asset, state-by-state version of mean-variance; it is not needed here.

**New here:** matrices as linear maps on vectors (`*ᵥ`, `ᵥ*`, `⬝ᵥ`), the inverse matrix `S⁻¹`,
positive-definite matrices (`Matrix.PosDef`) and their API, replacing a subterm by a variable
(`generalize`), `nlinarith`, square-root algebra, and helper theorems (milestones) that you prove first
and then use. The finance:

| Term | Meaning |
|---|---|
| excess return | expected return of an asset minus the riskless rate `r`: `e i = μ i - r` |
| portfolio `w` | `w i` dollars in risky asset `i`; the rest of the wealth is lent (or, if negative, borrowed) at `r`. Negative `w i` is a short sale |
| covariance matrix `S` | `S i j` is the covariance of the returns of assets `i` and `j`; the portfolio's variance is `w ⬝ᵥ (S *ᵥ w)` |
| positive definite | `S` is symmetric and `x ⬝ᵥ (S *ᵥ x) > 0` for every `x ≠ 0`: no nonzero portfolio is riskless |
| standard deviation | `√(variance)`: the portfolio's risk |
| Sharpe ratio | expected excess return divided by standard deviation: reward per unit of risk |
| tangency portfolio | here `S⁻¹ *ᵥ e`: the maximum-Sharpe direction (parts a, b). Rescaled to sum 1, which is possible when `∑ i, (S⁻¹ *ᵥ e) i > 0` (the usual case), it is the textbook tangency portfolio: the fully invested risky portfolio where the line from the riskless asset touches (is tangent to) the set of risky portfolios. A positive rescaling keeps the Sharpe ratio (part c) |
| leverage | scaling `w` by `c > 0`: more (`c > 1`) or less (`c < 1`) money in the same risky mix, the difference borrowed or lent at `r`. Part (c) says this does not change the Sharpe ratio |
| Cauchy-Schwarz | `(x ⬝ᵥ y)² ≤ (x ⬝ᵥ x)(y ⬝ᵥ y)`; here in the form `(w ⬝ᵥ e)² ≤ (w ⬝ᵥ S w)(e ⬝ᵥ S⁻¹ e)` (milestone 3) |

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means no goal is left.
- `P` is "the rest of your goal" (`P : ℝ → Prop`, or `P : (n → ℝ) → Prop` for a vector). The step
  changes only the part inside `P (…)`, wherever it sits in a larger goal. `G : Prop` is any goal.
- Placeholders are written as Lean binders. `{n : Type} [Fintype n]` is any finite index type (the
  exercise uses `Fin k`); `[DecidableEq n]` is needed for the identity matrix `1` and the inverse `A⁻¹`.
  `(A B : Matrix n n ℝ)` are square real matrices, `(x y u v z : n → ℝ)` real vectors.
- The guide's own objects are the placeholders above and `rms a b = √((a ^ 2 + b ^ 2) / 2)`. They are not
  the exercise's objects.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Matrix (Fin k) (Fin k) ℝ` | `k × k` real matrices; `Fin k → ℝ` is a real vector with `k` entries |
| `x ⬝ᵥ y` | the dot product `∑ i, x i * y i` |
| `S *ᵥ w` | the matrix times the (column) vector `w` |
| `x ᵥ* S` | the (row) vector `x` times the matrix (R9) |
| `w ⬝ᵥ S *ᵥ w` | `w ⬝ᵥ (S *ᵥ w)`: `*ᵥ` binds tighter than `⬝ᵥ`, so Lean drops the brackets |
| `S *ᵥ S⁻¹ *ᵥ e` | `S *ᵥ (S⁻¹ *ᵥ e)`: `*ᵥ` groups to the right |
| `S⁻¹ *ᵥ e ⬝ᵥ e` | `(S⁻¹ *ᵥ e) ⬝ᵥ e` |
| `w ⬝ᵥ S *ᵥ w * e ⬝ᵥ v` | `(w ⬝ᵥ (S *ᵥ w)) * (e ⬝ᵥ v)`: `⬝ᵥ` binds tighter than `*` and `/` |
| `c • w`, `c • w ⬝ᵥ e` | the vector `w` scaled by `c`; `(c • w) ⬝ᵥ e` |
| `c * w ⬝ᵥ e` | `c * (w ⬝ᵥ e)` |
| `S⁻¹`, `Sᵀ`, `Sᴴ` | the inverse, the transpose, the conjugate transpose (over `ℝ` it is the transpose, R6) |
| `S.PosDef`, `S.PosSemidef` | positive definite: `star x ⬝ᵥ S *ᵥ x > 0` for `x ≠ 0`; semidefinite: `≥ 0` for every `x` |
| `star x` | the conjugate of `x`; over `ℝ` it is `x` itself (R15) |
| `S.det`, `IsUnit S.det` | the determinant; "it has an inverse", i.e. it is nonzero (R1) |
| `√x`, `\|x\|` | `Real.sqrt x` (`0` when `x < 0`), the absolute value |

---

## Part 1 · `mulVec_inv_mulVec` (milestone 1)

Statement: `S *ᵥ (S⁻¹ *ᵥ v) = v`. The vector `S⁻¹ *ᵥ v` solves the linear system `S *ᵥ x = v`.

**R1 · `hA.isUnit` and `Matrix.isUnit_iff_isUnit_det`** change the **context** (with `have`). A
positive-definite matrix is invertible, `hA.isUnit : IsUnit A`, and
`Matrix.isUnit_iff_isUnit_det A : IsUnit A ↔ IsUnit A.det`; `.mp` reads it left to right. Write
`have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit`.
Placeholders: `(A : Matrix n n ℝ) (hA : A.PosDef)`.

| Before | After |
|---|---|
| `hA : A.PosDef ⊢ G` | `hdet : IsUnit A.det ⊢ G` |

**R2 · `rw [Matrix.mulVec_mulVec]`** changes the **goal**: `A *ᵥ (B *ᵥ v) = (A * B) *ᵥ v`, two
matrix-vector products become one product of matrices. Placeholders: `(A B : Matrix n n ℝ) (v : n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (A *ᵥ B *ᵥ v)` | `⊢ P ((A * B) *ᵥ v)` |

**R3 · `rw [Matrix.mul_nonsing_inv A hdet]`** changes the **goal**:
`Matrix.mul_nonsing_inv A : IsUnit A.det → A * A⁻¹ = 1`. Placeholders: `(A : Matrix n n ℝ)
(hdet : IsUnit A.det)`. Its mirror `Matrix.nonsing_inv_mul A hdet : A⁻¹ * A = 1` is in W1.

| Before | After |
|---|---|
| `hdet : IsUnit A.det ⊢ P (A * A⁻¹)` | `⊢ P 1` |

**R4 · `rw [Matrix.one_mulVec]`** changes the **goal**: `1 *ᵥ v = v`. Placeholders: `(v : n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (1 *ᵥ v)` | `⊢ P v` |

**W1 · the inverse on the other side** (R2, `Matrix.nonsing_inv_mul`, R4): `A⁻¹ *ᵥ (A *ᵥ v) = v` with
`hdet : IsUnit A.det`. The last `rw` closes the goal by itself (`v = v`):

```lean-goal
⊢ A⁻¹ *ᵥ A *ᵥ v = v
⊢ (A⁻¹ * A) *ᵥ v = v
⊢ 1 *ᵥ v = v
```

## Part 2 · `dot_mulVec_comm` (milestone 2)

Statement: `x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x)`. A positive-definite `S` is symmetric (`Sᵀ = S`), so it can
act on either vector.

**R5 · `hA.isHermitian.eq`** **closes** the goal `Aᴴ = A`: a positive-definite matrix is Hermitian
(`hA.isHermitian : A.IsHermitian`), and `.eq` turns that into the equation. Placeholders:
`(A : Matrix n n ℝ) (hA : A.PosDef)`.

| Before | After |
|---|---|
| `hA : A.PosDef ⊢ Aᴴ = A` | ∅ |

**R6 · `rw [← Matrix.conjTranspose_eq_transpose_of_trivial]`** changes the **goal**. The lemma says
`Aᴴ = Aᵀ` when conjugation does nothing, as over `ℝ`; right to left it turns `Aᵀ` into `Aᴴ`, the form
R5 speaks about. Placeholders: `(A : Matrix n n ℝ)`.

| Before | After |
|---|---|
| `⊢ P Aᵀ` | `⊢ P Aᴴ` |

**R7 · `have h := Matrix.vecMul_transpose A x`** changes the **context**: the lemma
`x ᵥ* Aᵀ = A *ᵥ x` (a row vector times the transpose is the matrix times the column vector), at the
given `A` and `x`. Placeholders: `(A : Matrix n n ℝ) (x : n → ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : x ᵥ* Aᵀ = A *ᵥ x ⊢ G` |

**R8 · `rw [hA] at h`** changes the **context**: it rewrites inside the hypothesis `h` instead of the
goal. Placeholders: `(hA : Aᵀ = A)`.

| Before | After |
|---|---|
| `hA : Aᵀ = A, h : x ᵥ* Aᵀ = A *ᵥ x ⊢ G` | `h : x ᵥ* A = A *ᵥ x ⊢ G` |

**R9 · `rw [Matrix.dotProduct_mulVec]`** changes the **goal**: `x ⬝ᵥ A *ᵥ y = x ᵥ* A ⬝ᵥ y`, the matrix
moves from the right vector to the left one. Placeholders: `(A : Matrix n n ℝ) (x y : n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (x ⬝ᵥ A *ᵥ y)` | `⊢ P (x ᵥ* A ⬝ᵥ y)` |

**R10 · `rw [dotProduct_comm]`** changes the **goal**: `x ⬝ᵥ y = y ⬝ᵥ x`. Plain `rw [dotProduct_comm]`
swaps the first dot product it finds (and every copy of it). To choose one, name both vectors:
`rw [dotProduct_comm u v]`. The name has no `Matrix.` prefix. Placeholders: `(x y u v : n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (x ⬝ᵥ y)` | `⊢ P (y ⬝ᵥ x)` |
| `⊢ P (x ⬝ᵥ y + u ⬝ᵥ v)` (with `rw [dotProduct_comm u v]`) | `⊢ P (x ⬝ᵥ y + v ⬝ᵥ u)` |

**W2 · a symmetric matrix moves across a dot product** (R7, R8, R9), with `hA : Aᵀ = A`. The last
`rw [h]` closes the goal by itself:

```lean-goal
⊢ A *ᵥ x ⬝ᵥ y = x ⬝ᵥ A *ᵥ y
⊢ A *ᵥ x ⬝ᵥ y = x ᵥ* A ⬝ᵥ y
```

## Part 3 · `cauchy_schwarz_S` (milestone 3)

Statement: for `e ≠ 0`, `(w ⬝ᵥ e) ^ 2 ≤ (w ⬝ᵥ (S *ᵥ w)) * (e ⬝ᵥ (S⁻¹ *ᵥ e))`. Write `v = S⁻¹ *ᵥ e`,
`m = e ⬝ᵥ v > 0`, `a = w ⬝ᵥ S *ᵥ w` and `x = w ⬝ᵥ e`. For `z = m • w - x • v`, positive
semidefiniteness gives `0 ≤ z ⬝ᵥ S *ᵥ z`, and multiplying out (with `S *ᵥ v = e` and the symmetry of `S`)
gives `z ⬝ᵥ S *ᵥ z = m * (m * a - x ^ 2)`. Since `m > 0`, `x ^ 2 ≤ a * m`. This is "completing the
square".

**R11 · `hA.inv`** changes the **context** (with `have`): the inverse of a positive-definite matrix is
positive definite. Placeholders: `(A : Matrix n n ℝ) (hA : A.PosDef)`.

| Before | After `have hB := hA.inv` |
|---|---|
| `hA : A.PosDef ⊢ G` | `hB : A⁻¹.PosDef ⊢ G` |

**R12 · `hA.dotProduct_mulVec_pos hx`** gives `0 < star x ⬝ᵥ A *ᵥ x` from `hx : x ≠ 0`. Over `ℝ`,
`star x` is `x`, so `simpa using hA.dotProduct_mulVec_pos hx` **closes** a goal
`0 < x ⬝ᵥ (A *ᵥ x)`. With `hA.inv` (R11) in place of `hA` it speaks about `A⁻¹`. Placeholders:
`(A : Matrix n n ℝ) (hA : A.PosDef) (x : n → ℝ) (hx : x ≠ 0)`.

| Before | After |
|---|---|
| `hx : x ≠ 0 ⊢ G` (with `have h := hA.dotProduct_mulVec_pos hx`) | `h : 0 < star x ⬝ᵥ A *ᵥ x ⊢ G` |
| `hx : x ≠ 0 ⊢ 0 < x ⬝ᵥ A *ᵥ x` (with `simpa using …`) | ∅ |

**R13 · `generalize B *ᵥ y = u at h ⊢`** changes the **context and the goal**: every `B *ᵥ y` in `h`
and in the goal becomes a new variable `u`. Hypotheses not listed after `at` keep `B *ᵥ y`. Use it when
only a few facts about a big expression matter: afterwards nothing can unfold it by accident, and
`nlinarith` sees one atom. Placeholders: `(B : Matrix n n ℝ) (y : n → ℝ) (P Q : (n → ℝ) → Prop)`.

| Before | After |
|---|---|
| `h : Q (B *ᵥ y) ⊢ P (B *ᵥ y)` | `u : n → ℝ, h : Q u ⊢ P u` |

**R14 · `hA.posSemidef.dotProduct_mulVec_nonneg z`** gives `0 ≤ star z ⬝ᵥ A *ᵥ z` for **every** `z`
(no `z ≠ 0` needed). `hA.posSemidef` weakens `A.PosDef` to `A.PosSemidef`. In the milestone, `z` is a
combination written out in full. Placeholders: `(A : Matrix n n ℝ) (hA : A.PosDef) (z : n → ℝ)`.

| Before | After `have h0 := hA.posSemidef.dotProduct_mulVec_nonneg z` |
|---|---|
| `hA : A.PosDef ⊢ G` | `h0 : 0 ≤ star z ⬝ᵥ A *ᵥ z ⊢ G` |

**R15 · `rw [star_trivial] at h`** changes the **context**: `star a = a` over `ℝ`. Placeholders:
`(z : n → ℝ)`.

| Before | After |
|---|---|
| `h : 0 ≤ star z ⬝ᵥ A *ᵥ z ⊢ G` | `h : 0 ≤ z ⬝ᵥ A *ᵥ z ⊢ G` |

**R16 · `rw [Matrix.mulVec_sub]`** changes the **goal** (or a hypothesis, with `at`):
`A *ᵥ (x - y) = A *ᵥ x - A *ᵥ y`. Placeholders: `(A : Matrix n n ℝ) (x y : n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (A *ᵥ (x - y))` | `⊢ P (A *ᵥ x - A *ᵥ y)` |

**R17 · `rw [Matrix.mulVec_smul]`** changes the **goal**: `A *ᵥ (c • x) = c • A *ᵥ x`, the scalar moves
out. One `rw` rewrites one pattern: `A *ᵥ (c • x)` and `A *ᵥ (d • y)` need two. Placeholders:
`(A : Matrix n n ℝ) (c : ℝ) (x : n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (A *ᵥ c • x)` | `⊢ P (c • A *ᵥ x)` |

**R18 · `simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]`**
changes the **goal** (or `h`, with `at h`): a dot product of combinations becomes numbers times dot
products. The lemmas: `x ⬝ᵥ (y - z) = x ⬝ᵥ y - x ⬝ᵥ z`, `(x - y) ⬝ᵥ z = x ⬝ᵥ z - y ⬝ᵥ z`,
`x ⬝ᵥ (c • y) = c • (x ⬝ᵥ y)`, `(c • x) ⬝ᵥ y = c • (x ⬝ᵥ y)` and `c • a = c * a` for numbers.
Placeholders: `(c d : ℝ) (x y u v : n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((c • x - y) ⬝ᵥ (d • u - v))` | `⊢ P (d * (c * x ⬝ᵥ u - y ⬝ᵥ u) - (c * x ⬝ᵥ v - y ⬝ᵥ v))` |

**R19 · `nlinarith`** **closes** a goal that follows from products of hypotheses. It multiplies pairs of
hypotheses (and the negation of the goal) together, then adds them up like `linarith`. It treats each
dot product as one unknown. Here it multiplies `hm` by the negated goal; `linarith` alone fails.
Placeholders: `(m a x : ℝ)`.

| Before | After |
|---|---|
| `hm : 0 < m, h : 0 ≤ m * (m * a - x ^ 2) ⊢ x ^ 2 ≤ a * m` | ∅ |

**W3 · expanding a quadratic form when `A *ᵥ y = u` is known** (R16, `rw [hy]`, R18), with
`hy : A *ᵥ y = u`. The `simp only` closes the goal:

```lean-goal
⊢ (x - y) ⬝ᵥ A *ᵥ (x - y) = x ⬝ᵥ A *ᵥ x - y ⬝ᵥ A *ᵥ x - (x ⬝ᵥ u - y ⬝ᵥ u)
⊢ (x - y) ⬝ᵥ (A *ᵥ x - A *ᵥ y) = x ⬝ᵥ A *ᵥ x - y ⬝ᵥ A *ᵥ x - (x ⬝ᵥ u - y ⬝ᵥ u)
⊢ (x - y) ⬝ᵥ (A *ᵥ x - u) = x ⬝ᵥ A *ᵥ x - y ⬝ᵥ A *ᵥ x - (x ⬝ᵥ u - y ⬝ᵥ u)
```

## Part 4 · `div_sqrt_le_sqrt` (milestone 4)

Statement: from `x ^ 2 ≤ a * b` and `0 < a`, `x / √a ≤ √b`. The number `x` (an excess return) may be
negative, so go through `|x|`.

**R20 · `Real.sqrt_pos`** is `0 < √x ↔ 0 < x`; `Real.sqrt_pos.2 ha` **closes** `0 < √a`. Use it as the
argument of R21. Placeholders: `(a : ℝ) (ha : 0 < a)`.

| Before | After |
|---|---|
| `ha : 0 < a ⊢ 0 < √a` | ∅ |

**R21 · `rw [div_le_iff₀ hc]`** changes the **goal**: `div_le_iff₀ (hc : 0 < c) : b / c ≤ a ↔ b ≤ a * c`.
Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ b / c ≤ a` | `⊢ b ≤ a * c` |

**R22 · `rw [← Real.sqrt_mul' x hy]`** changes the **goal**: `Real.sqrt_mul' x (hy : 0 ≤ y) :
√(x * y) = √x * √y`, used right to left to merge two roots. The condition is on the **second** factor.
Placeholders: `(x y : ℝ) (hy : 0 ≤ y)`.

| Before | After |
|---|---|
| `hy : 0 ≤ y ⊢ P (√x * √y)` | `⊢ P √(x * y)` |

**R23 · `rw [mul_comm b a]`** changes the **goal**: `b * a = a * b`. Naming the factors picks which
product to swap. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (b * a)` | `⊢ P (a * b)` |

**R24 · `le_abs_self a`** **closes** `a ≤ |a|`. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ a ≤ \|a\|` | ∅ |

**R25 · `Real.abs_le_sqrt h`** **closes** `|x| ≤ √y` from `h : x ^ 2 ≤ y`, whatever the sign of `x`.
(`Real.le_sqrt` gives `x ≤ √y` directly, but only for `0 ≤ x`.) Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `h : x ^ 2 ≤ y ⊢ \|x\| ≤ √y` | ∅ |

**R26 · `le_trans`** chains two inequalities: `le_trans : a ≤ b → b ≤ c → a ≤ c`. `exact le_trans h1 h2`
closes `a ≤ c`; `refine le_trans hab ?_` changes the **goal** to the second half. Placeholders:
`(a b c : ℝ)`.

| Before | After `refine le_trans hab ?_` |
|---|---|
| `hab : a ≤ b ⊢ a ≤ c` | `⊢ b ≤ c` |

**W4 · below a product of roots, whatever the sign of `x`** (R22, R26, R24, R25), with `hc : 0 ≤ c`
and `h : x ^ 2 ≤ b * c`:

```lean-goal
⊢ x ≤ √b * √c
⊢ x ≤ √(b * c)
⊢ |x| ≤ √(b * c)
```

## Part 5 · `sharpe_le_tangency`

Statement: for `e ≠ 0` and `w ≠ 0`, `sharpe S e w ≤ √(e ⬝ᵥ (S⁻¹ *ᵥ e))`. No portfolio beats the
Sharpe ratio `√(e ⬝ᵥ S⁻¹ e)`. The two `≠ 0` hypotheses only shorten the proof (`e ≠ 0` gives
`m > 0` in milestone 3, `w ≠ 0` gives `0 < a` below); see the last trap. After unfolding, the goal is milestone 4 with `x = w ⬝ᵥ e`,
`a = w ⬝ᵥ S *ᵥ w` and `b = e ⬝ᵥ S⁻¹ *ᵥ e`; its hypothesis `x ^ 2 ≤ a * b` is milestone 3, and `0 < a`
comes from R12.

**R27 · `unfold f`** changes the **goal**: the name `f` becomes the body of its definition. It works on
`sharpe`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (rms a b)` | `⊢ P √((a ^ 2 + b ^ 2) / 2)` |

## Part 6 · `sharpe_tangency`

Statement: `sharpe S e (S⁻¹ *ᵥ e) = √(e ⬝ᵥ (S⁻¹ *ᵥ e))`. The tangency portfolio attains the bound. Its
variance `(S⁻¹ e) ⬝ᵥ S (S⁻¹ e)` is `(S⁻¹ e) ⬝ᵥ e` by milestone 1, the same number `m` as its excess
return, and `m / √m = √m`.

**R28 · `Real.div_sqrt`** **closes** `x / √x = √x`. It holds for every real `x` (for `x ≤ 0` both sides
are `0`, because `√x = 0` and `x / 0 = 0` in Lean).

| Before | After |
|---|---|
| `⊢ x / √x = √x` | ∅ |

## Part 7 · `sharpe_smul`

Statement: for `c > 0`, `sharpe S e (c • w) = sharpe S e w`. Scaling multiplies the excess return by `c`
and the variance by `c * c`, so the standard deviation by `c`, and `c` cancels. It holds for any matrix
`S`.

**R29 · `rw [← mul_assoc]`** changes the **goal**: `mul_assoc : a * b * c = a * (b * c)`, right to left
`a * (b * c)` becomes `a * b * c` (that is `(a * b) * c`). Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a * (b * c))` | `⊢ P (a * b * c)` |

**R30 · `rw [Real.sqrt_mul hx]`** changes the **goal**: `Real.sqrt_mul (hx : 0 ≤ x) y :
√(x * y) = √x * √y`. The condition is on the **first** factor (compare R22). Placeholders:
`(x y : ℝ) (hx : 0 ≤ x)`.

| Before | After |
|---|---|
| `hx : 0 ≤ x ⊢ P √(x * y)` | `⊢ P (√x * √y)` |

**R31 · `mul_self_nonneg a`** **closes** `0 ≤ a * a`. Use it as R30's argument when the first factor is
`c * c`. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 ≤ a * a` | ∅ |

**R32 · `rw [Real.sqrt_mul_self hc.le]`** changes the **goal**: `Real.sqrt_mul_self (h : 0 ≤ a) :
√(a * a) = a`. From `hc : 0 < c`, `hc.le` is `0 ≤ c`. Placeholders: `(c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ P √(c * c)` | `⊢ P c` |

**R33 · `rw [mul_div_mul_left a b hc.ne']`** changes the **goal**: `mul_div_mul_left a b (h : c ≠ 0) :
c * a / (c * b) = a / b`. From `hc : 0 < c`, `hc.ne'` is `c ≠ 0`. `_ _` in place of `a b` also works.
Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ P (c * a / (c * b))` | `⊢ P (a / b)` |

**W5 · a positive factor squared leaves a root** (R29, R30 with R31, R32), with `hc : 0 < c`. The last
`rw` closes the goal by itself:

```lean-goal
⊢ √(c * (c * b)) = c * √b
⊢ √(c * c * b) = c * √b
⊢ √(c * c) * √b = c * √b
```

---

## Traps

- **Reading the brackets.** Lean prints `w ⬝ᵥ S *ᵥ w * e ⬝ᵥ v` for `(w ⬝ᵥ (S *ᵥ w)) * (e ⬝ᵥ v)` and
  `S⁻¹ *ᵥ e ⬝ᵥ e` for `(S⁻¹ *ᵥ e) ⬝ᵥ e` ("Reading the goals"). In your own `have`s, write the brackets.
- **`Matrix.dotProduct_comm` does not exist.** The lemma is the root-namespace `dotProduct_comm` (R10).
- **Plain `rw [dotProduct_comm]` picks the first dot product.** In milestone 3 that is the wrong one:
  name both vectors, `rw [dotProduct_comm v e] at h0`.
- **`generalize` only touches what is listed.** `generalize S⁻¹ *ᵥ e = v at h1 ⊢` leaves
  `hm : 0 < e ⬝ᵥ S⁻¹ *ᵥ e`, and `nlinarith` then fails: for it `e ⬝ᵥ S⁻¹ *ᵥ e` and `e ⬝ᵥ v` are unrelated
  unknowns. List `hm` too (R13).
- **`star` over `ℝ`.** `dotProduct_mulVec_pos` and `dotProduct_mulVec_nonneg` state `star x ⬝ᵥ …`.
  `rw [star_trivial]` (R15) or `simpa` (R12) removes it; `rw` with a fact about `x ⬝ᵥ …` will not find it
  before then.
- **`linarith` does not multiply.** From `0 ≤ m * (m * a - x ^ 2)` and `0 < m` it cannot get
  `x ^ 2 ≤ a * m`; `nlinarith` can (R19).
- **`Real.le_sqrt` needs `0 ≤ x`.** The excess return `w ⬝ᵥ e` can be negative. Go through `|x|`
  (R24, R25, R26).
- **`Real.sqrt_mul` vs `Real.sqrt_mul'`.** The first wants the first factor `≥ 0`, the second wants the
  second factor `≥ 0` (R30, R22).
- **`√` of a negative number is `0`, and `x / 0 = 0`.** That is why `Real.div_sqrt` (R28) needs no
  hypothesis. It also means `sharpe_le_tangency` would hold without `he : e ≠ 0` and `hw : w ≠ 0`:
  at `w = 0` or `e = 0` the ratio is `0 ≤ √(…)`. The spec keeps them because the proof uses them
  (`e ≠ 0` for `m > 0` in milestone 3, `w ≠ 0` for `0 < a` in R12), not because the bound fails.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `IsUnit S.det` from `hS : S.PosDef` | `(Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit` | R1 |
| `A *ᵥ (B *ᵥ v)` → `(A * B) *ᵥ v` | `rw [Matrix.mulVec_mulVec]` | R2 |
| `A * A⁻¹` → `1`; `1 *ᵥ v` → `v` | `rw [Matrix.mul_nonsing_inv A hdet]`; `rw [Matrix.one_mulVec]` | R3, R4 |
| `Aᴴ = A` | `exact hA.isHermitian.eq` | R5 |
| `Aᵀ` → `Aᴴ` (over `ℝ`) | `rw [← Matrix.conjTranspose_eq_transpose_of_trivial]` | R6 |
| `x ᵥ* Aᵀ = A *ᵥ x` as a fact | `have h := Matrix.vecMul_transpose A x` | R7 |
| rewrite inside a hypothesis | `rw [hA] at h` | R8 |
| `x ⬝ᵥ A *ᵥ y` → `x ᵥ* A ⬝ᵥ y` | `rw [Matrix.dotProduct_mulVec]` | R9 |
| swap a dot product | `rw [dotProduct_comm]`, `rw [dotProduct_comm u v]` | R10 |
| `A⁻¹` is positive definite | `hA.inv` | R11 |
| `0 < x ⬝ᵥ (A *ᵥ x)` for `x ≠ 0` | `simpa using hA.dotProduct_mulVec_pos hx` | R12 |
| replace a subterm by a variable | `generalize B *ᵥ y = u at h`, then ⊢ to include the goal | R13 |
| `0 ≤ star z ⬝ᵥ A *ᵥ z` | `have h0 := hA.posSemidef.dotProduct_mulVec_nonneg z` | R14 |
| drop `star` over `ℝ` | `rw [star_trivial] at h` | R15 |
| push `A *ᵥ` through `-`, `•` | `rw [Matrix.mulVec_sub, Matrix.mulVec_smul]` | R16, R17 |
| multiply out a dot product | `simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]` | R18 |
| finish from a product of facts | `nlinarith` | R19 |
| `0 < √a` | `Real.sqrt_pos.2 ha` | R20 |
| `b / c ≤ a` → `b ≤ a * c` | `rw [div_le_iff₀ hc]` | R21 |
| `√x * √y` → `√(x * y)` | `rw [← Real.sqrt_mul' x hy]` | R22 |
| swap a product | `rw [mul_comm b a]` | R23 |
| `x ≤ √y` for any sign of `x` | `exact le_trans (le_abs_self x) (Real.abs_le_sqrt h)` | R24, R25, R26 |
| unfold a definition | `unfold sharpe` | R27 |
| `m / √m = √m` | `exact Real.div_sqrt` | R28 |
| `a * (b * c)` → `a * b * c` | `rw [← mul_assoc]` | R29 |
| `√(c * c * q)` → `c * √q` (`c > 0`) | `rw [Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le]` | R30, R31, R32 |
| cancel `c` in `c * a / (c * b)` | `rw [mul_div_mul_left _ _ hc.ne']` | R33 |
| see the state | infoview | |
