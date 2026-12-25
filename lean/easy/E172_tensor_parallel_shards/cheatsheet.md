# E172 · Tensor-parallel shards: a column split gathers, a row split reduces: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033. The matrix facts that you need are in this sheet: `Matrix.of` (the table
below and R7), the product `*` and `Matrix.mul_apply` (R3). E174, later in the numbering, practises them on their
own; do it first if they are new to you. **New here:** the shard convention every tensor-parallel problem of this topic
uses. A dimension of size k·m split k ways is the index type `Fin k × Fin m`: index `(s, j)` is
position `j` inside shard `s`, and rank (GPU) `s` holds shard `s`. A shard is a **reindexing**, never
index arithmetic: `colShard A s i j = A i (s, j)` keeps the columns of shard `s`, and
`rowShard B s i j = B (s, i) j` keeps its rows. The two Megatron-LM layer types are the two theorems:
a column-parallel layer (split the weight's output dimension: each rank computes its own slice of the
output, and an all-gather concatenates the slices) and a row-parallel layer (split the contraction
dimension: each rank computes a full-size partial product, and an all-reduce sums them). New lemmas:
`Matrix.sum_apply` and `Fintype.sum_prod_type`, and rewriting under `∑` with `simp only`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw` or `simp only`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. `[Mul α] [AddCommMonoid α]` asks
  that `α` have a `*` and a commutative `+` with `0`; `ℤ`, `ℚ`, `ℝ` and `ℂ` qualify.
- The guide's `swapCols A` (column `(q, p)` of the result is column `(p, q)` of `A`) plays the role of
  the shards: it is a reindexing too, but not the exercise's.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Matrix (Fin d) (Fin k × Fin m) ℝ` | d × (k·m) real matrices whose column index is a pair `(s, j)`: shard `s : Fin k`, position `j : Fin m` |
| `(s, j)` | the pair index; `p.1` and `p.2` are its two components |
| `colShard A s` | the d × m block of columns `(s, 0), …, (s, m - 1)` of `A`: what rank `s` holds |
| `rowShard B s` | the m × e block of rows `(s, 0), …, (s, m - 1)` of `B` |
| `∑ s, M s` | a sum of matrices over every rank `s : Fin k` (the all-reduce) |
| `∑ p, f p` with `p : Fin k × Fin m` | a sum over all k·m pairs |
| `∑ x, ∑ y, f (x, y)` | the same sum as a double sum: over shards `x`, then positions `y` |
| `x`, `j_1`, … | names Lean picks for bound variables; the name does not matter |
| `of fun i j => e` | `Matrix.of`: the matrix with entries `e`, what `colShard`/`rowShard` unfold to |
| `v ⬝ᵥ w` | the dot product `∑ i, v i * w i` |
| `A₁.fromCols A₂`, `B₁.fromRows B₂` | `A₁` and `A₂` side by side; `B₁` stacked on `B₂` (W3) |

---

## Part 1 · `col_split_gathers`

Statement: `X * colShard A s = colShard (X * A) s`. Rank `s` holds the input `X` and its column shard
of the weight `A`; its local product is shard `s` of the full output. Since the shards `s = 0, …, k-1`
cover every column `(s, j)` exactly once, gathering them gives `X * A`, with no sum anywhere.

**R1 · `rfl`** **closes** an equation whose two sides unfold to the same term. Entry (i, j) of the left
side is by definition `∑ p, X i p * colShard A s p j`, which unfolds to `∑ p, X i p * A p (s, j)`; entry
(i, j) of the right side is `(X * A) i (s, j)`, which is the same sum. The guide's two R1 examples show
the two unfoldings, a product's entry and a reindexing's entry:

```lean-goal
⊢ (M * N) i k = ∑ j, M i j * N j k
⊢ swapCols A i (q, p) = A i (p, q)
```

**W1 · a column permutation commutes with the layer.** `X * swapCols A = swapCols (X * A)` is closed by
`rfl` alone, for the same reason: neither side needs any arithmetic.

```lean-goal
⊢ X * swapCols A = swapCols (X * A)
```

---

## Part 2 · `row_split_reduces`

Statement: `X * B = ∑ s, colShard X s * rowShard B s`. Now the split dimension is the inner one, of size
k·m. Rank `s` holds the columns of `X` and the rows of `B` with first index `s`, and its product is a
full b × e matrix that only covers the inner indices `(s, 0), …, (s, m-1)`. The output is the sum over
ranks. On one entry, the proof splits the left side's sum over pairs into a sum over ranks.

**R2 · `ext i j`** changes the **goal and the context**. It uses `Matrix.ext`: two matrices are equal when
every entry is. Placeholders: `{α : Type} {m n : ℕ} (M N : Matrix (Fin m) (Fin n) α)`.

| Before | After |
|---|---|
| `⊢ M = N` | `i : Fin m, j : Fin n ⊢ M i j = N i j` |

**R3 · `rw [Matrix.mul_apply]`** changes the **goal**: an entry of a product becomes a sum over the inner
index, here a pair. The lemma is `Matrix.mul_apply : (M * N) i k = ∑ j, M i j * N j k`. Placeholders:
`{α : Type} [Mul α] [AddCommMonoid α] {m k l n : ℕ} (M : Matrix (Fin m) (Fin k × Fin l) α)
(N : Matrix (Fin k × Fin l) (Fin n) α) (i : Fin m) (c : Fin n)`. `rw` rewrites the first product entry
it finds, so in the exercise it changes the left side only.

| Before | After |
|---|---|
| `⊢ P ((M * N) i c)` | `⊢ P (∑ j, M i j * N j c)` |

**R4 · `rw [Matrix.sum_apply]`** changes the **goal**: an entry of a sum of matrices becomes the sum of
the entries. The lemma is `Matrix.sum_apply : (∑ c ∈ s, g c) i j = ∑ c ∈ s, g c i j`, and `∑ c, …` is the
case where `s` is every `c`. Placeholders: `{α : Type} [AddCommMonoid α] {m n r : ℕ}
(g : Fin r → Matrix (Fin m) (Fin n) α) (i : Fin m) (j : Fin n)`.

| Before | After |
|---|---|
| `⊢ P ((∑ c, g c) i j)` | `⊢ P (∑ c, g c i j)` |

**R5 · `rw [Fintype.sum_prod_type]`** changes the **goal**: a sum over pairs becomes a double sum. The lemma
is `Fintype.sum_prod_type : ∑ x, f x = ∑ x, ∑ y, f (x, y)` for `f` defined on a product type. Placeholders:
`{β : Type} [AddCommMonoid β] {k l : ℕ} (f : Fin k × Fin l → β)`. It only matches a sum whose index is a
pair, so in the exercise it leaves the right side's `∑` over ranks alone.

| Before | After |
|---|---|
| `⊢ P (∑ p, f p)` | `⊢ P (∑ x, ∑ y, f (x, y))` |

**R6 · `simp only [Matrix.mul_apply]`** changes the **goal**: product entries **under a binder** become
sums. After R4, each rank's product `(M s * N s) i c` mentions the bound variable `s`, which `rw` cannot
reach; `simp only` rewrites inside `∑`. Placeholders: `{α : Type} [Mul α] [AddCommMonoid α] {r m l n : ℕ}
(M : Fin r → Matrix (Fin m) (Fin l) α) (N : Fin r → Matrix (Fin l) (Fin n) α) (i : Fin m) (c : Fin n)`.

| Before | After |
|---|---|
| `⊢ P (∑ s, (M s * N s) i c)` | `⊢ P (∑ x, ∑ j, M x i j * N x j c)` |

**R7 · `simp only [D, Matrix.of_apply]`** changes the **goal**: entries of a defined reindexing `D`, even
under binders, become the entries they point to. `D` unfolds to `of fun … => …` and `Matrix.of_apply`
reads it. In the exercise `D` is both `colShard` and `rowShard`: list both. Once both sides of the
goal are the same, `simp only` closes it. Placeholders: `{d m k : ℕ} (A : Matrix (Fin d) (Fin m × Fin k) ℝ)
(i : Fin d) (q : Fin k)`, with the guide's `swapCols`.

| Before | After |
|---|---|
| `⊢ P (∑ p, swapCols A i (q, p))` | `⊢ P (∑ x, A i (x, q))` |

**W2 · a split dot product** (guide W2). For `v w : Fin k × Fin l → ℝ`, the dot product is the sum over
shards of the per-shard dot products. Unfold `⬝ᵥ` with `rw [dotProduct]`, split the pair sum (R5), then
unfold the per-shard dot products under `∑ s` with `simp only [dotProduct]` (as in R6), which closes it:

```lean-goal
⊢ v ⬝ᵥ w = ∑ s, (fun j => v (s, j)) ⬝ᵥ fun j => w (s, j)
⊢ ∑ i, v i * w i = ∑ s, (fun j => v (s, j)) ⬝ᵥ fun j => w (s, j)
⊢ ∑ x, ∑ y, v (x, y) * w (x, y) = ∑ s, (fun j => v (s, j)) ⬝ᵥ fun j => w (s, j)
```

**W3 · the k = 2 block form** (guide W3). Mathlib states the row-parallel identity for two blocks as
`Matrix.fromCols_mul_fromRows : fromCols A₁ A₂ * fromRows B₁ B₂ = A₁ * B₁ + A₂ * B₂`. The exercise is the
same identity for k blocks of equal size m, written with the pair index instead of `fromCols`.

```lean-goal
⊢ A₁.fromCols A₂ * B₁.fromRows B₂ = A₁ * B₁ + A₂ * B₂
```

---

## Traps

- `rfl` proves Part 1 but not Part 2. A sum over all pairs and a double sum are equal by a lemma (R5),
  not by unfolding: on Part 2, `rfl` fails even after `ext i j`.
- `simp` makes no progress on either theorem, `grind` fails on both, and after `ext i j`,
  `simp [colShard, rowShard, Matrix.mul_apply]` still stops at
  `∑ j_1, X i j_1 * B j_1 j = (∑ x, (of fun i j => X i (x, j)) * of fun i j => B (x, i) j) i j`:
  without `Matrix.sum_apply` it cannot open the sum of matrices, and without `Fintype.sum_prod_type`
  the two sides do not line up.
- After R5, `rw [Matrix.mul_apply]` fails with "Did not find an occurrence of the pattern": the products
  left are `(colShard X c * rowShard B c) i j` under `∑ c`, where `rw` cannot rewrite. Use R6.
- `rw [colShard]` fails for the same reason ("Failed to rewrite using equation theorems for
  `colShard`"); R7 uses `simp only`.
- The topic's convention: a shard is a reindexing over `Fin k × Fin m`, never `Matrix.submatrix` with
  index arithmetic such as `s * m + j` on a `Fin (k * m)` index.
- The sums are over `ℝ`, where reordering a sum never changes it. On a GPU the all-reduce adds floats in
  some order, so real results can differ in the last bits; this topic states every equality over exact
  numbers.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| both sides unfold to the same term | `rfl` | R1 |
| matrix equation → entry (i, j) | `ext i j` | R2 |
| entry of a product → sum | `rw [Matrix.mul_apply]` | R3 |
| entry of a sum of matrices → sum of entries | `rw [Matrix.sum_apply]` | R4 |
| sum over pairs → double sum | `rw [Fintype.sum_prod_type]` | R5 |
| product entries under `∑` | `simp only [Matrix.mul_apply]` | R6 |
| shard entries (under `∑` too) | `simp only [colShard, rowShard, Matrix.of_apply]` | R7 |
| dot product → sum | `rw [dotProduct]` / `simp only [dotProduct]` | W2 |
| two-block form | `Matrix.fromCols_mul_fromRows` | W3 |
| column shard s of `A` | `colShard A s`, entry `A i (s, j)` | Part 1 |
| row shard s of `B` | `rowShard B s`, entry `B (s, i) j` | Part 2 |
| see the state | infoview | |
