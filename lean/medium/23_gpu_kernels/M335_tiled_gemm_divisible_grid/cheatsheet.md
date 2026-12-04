# M335 · Tiled GEMM on a CTA grid (divisible sizes): cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (E001–E033) and E174: `Matrix`, `Matrix.of`, `ext i j`, `Matrix.mul_apply`, and
the topic's model of a kernel as a function for **one thread** (`kernel …`) plus a **launch** (the matrix
`tiledGemm A B` whose entry (i, j) the owning thread stores). **New here:** shared-memory tiles as
sub-matrices (`tileA`, `tileB`), the equivalence `finProdFinEquiv : Fin g × Fin B ≃ Fin (g * B)` that
splits a flat index into (block, offset), and reindexing a sum through it (`Equiv.sum_comp`,
`Fintype.sum_prod_type`).

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp only`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. `[Fintype α]` asks that `α` be
  finite, so that `∑ a : α` makes sense; `Fin n`, products `Fin g × Fin B` and `Bool` qualify.
- Bound variables get renamed when a rewrite rebuilds a sum (`∑ t` may come back as `∑ x`). The name
  does not matter: `exact`, `rfl` and `rw` compare terms up to it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Matrix (Fin (gm * BM)) (Fin (gk * BK)) ℤ` | an integer matrix with gm·BM rows and gk·BK columns (M = gm·BM, K = gk·BK; `B` has N = gn·BN columns) |
| `Fin (g * B)` | a flat index 0, …, g·B − 1: a row, a column, or a position along K |
| `e : α ≃ β` | an equivalence: a bijection `e : α → β` with inverse `e.symm : β → α` |
| `finProdFinEquiv (t, kk)` | the flat index `kk + B * t` of offset `kk : Fin B` in block `t : Fin g`; the **first** component is the block |
| `finProdFinEquiv.symm i` | the pair (block, offset) = (i / B, i % B) that decodes `i` |
| `(finProdFinEquiv.symm i).1`, `.2` | the block `i / B` and the offset `i % B` (in `tiledGemm`: CTA index and thread index) |
| `↑x` with `x : Fin n` | the natural number `x` (W1) |
| `(p.1, p.2)` | the pair rebuilt from the two components of `p` |
| `∑ x, ∑ y, f (x, y)` | the double loop: outer `x`, inner `y` |
| `tileA A bm t` | the BM × BK shared-memory tile `As` that CTA row-block `bm` loads at step `t` |
| `(tileA A bm t * tileB B t bn) ti tj` | entry (ti, tj) of the tile product, i.e. thread (ti, tj)'s inner `kk` loop at step `t` |
| `Matrix.of (fun r c => e) i j` | entry (i, j) of the matrix with entries `e`; it is `e` with `r := i`, `c := j` |
| `x_1` | a second bound variable that Lean renamed to avoid a clash with `x` |

---

## Part 1 · `kernel_eq_mul_entry`

Statement: what thread (ti, tj) of CTA (bm, bn) accumulates over all gk K-tiles,
`∑ t, (tileA A bm t * tileB B t bn) ti tj`, equals entry (ti + BM·bm, tj + BN·bn) of `A * B`. After the
products are expanded, the left side is a double sum over (tile t, offset kk) and the right side a single
sum over the flat K index. Reindex the right side by pairs and split it; then both sides read the same
entries of `A` and `B`.

### Unfolding and expanding products

**R1 · `simp only [d]`** changes the **goal**: a defined name is replaced by its body. Unlike `rw [d]`, it
also works under `∑` and `fun`, and when the two sides then agree it closes the goal. Placeholders:
`(x : ℤ)`, with the guide's `sq x = x * x`.

| Before | After |
|---|---|
| `⊢ P (sq x)` | `⊢ P (x * x)` |

**R2 · `Matrix.mul_apply`** is the lemma `(M * N) i k = ∑ j, M i j * N j k`. Placeholders:
`{l m n : Type} [Fintype m] (M : Matrix l m ℤ) (N : Matrix m n ℤ) (i : l) (k : n)`; the index types are
any types, `m` finite (`Fin BK`, `Fin (gk * BK)`).

| Before | After `rw [Matrix.mul_apply]` |
|---|---|
| `⊢ P ((M * N) i k)` | `⊢ P (∑ j, M i j * N j k)` |

**R3 · `simp only [Matrix.mul_apply]`** changes the **goal**: R2 applied everywhere, **inside** sums too.
In `∑ t, (M t * N t) i k` the product mentions the bound variable `t`, and `rw` cannot rewrite a term that
contains a bound variable: it rewrites some other product, or reports "did not find an occurrence of the
pattern". Placeholders: `{ι l m n : Type} [Fintype ι] [Fintype m] (M : ι → Matrix l m ℤ)
(N : ι → Matrix m n ℤ) (i : l) (k : n)`. Combine with R1 in one call: `simp only [d, Matrix.mul_apply]`.

| Before | After |
|---|---|
| `⊢ P (∑ t, (M t * N t) i k)` | `⊢ P (∑ x, ∑ j, M x i j * N x j k)` |

### Reindexing the flat K sum by tiles

**R4 · `rw [← Equiv.sum_comp e]`** changes the **goal**. The lemma is
`Equiv.sum_comp : ∑ i, g (e i) = ∑ k, g k` for an equivalence `e : ι ≃ κ`: summing over `κ` is summing over
`ι` through `e`. Right to left (`←`) it turns a plain sum over `κ` into a sum over `ι`. Placeholders:
`{ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (g : κ → ℤ)`.

| Before | After |
|---|---|
| `⊢ P (∑ k, g k)` | `⊢ P (∑ i, g (e i))` |

**R5 · `finProdFinEquiv`** is the equivalence `Fin m × Fin n ≃ Fin (m * n)`, with value
`finProdFinEquiv_apply_val : ↑(finProdFinEquiv x) = ↑x.2 + n * ↑x.1`, i.e. `(a, b) ↦ b + n·a` (W1). As `e`
in R4 it turns a sum over the flat index `Fin (m * n)` into a sum over pairs (block, offset).
Placeholders: `{m n : ℕ} (g : Fin (m * n) → ℤ)`.

| Before | After `rw [← Equiv.sum_comp finProdFinEquiv]` |
|---|---|
| `⊢ P (∑ p, g p)` | `⊢ P (∑ i, g (finProdFinEquiv i))` |

**R6 · `rw [Fintype.sum_prod_type]`** changes the **goal**: a sum over pairs becomes a double sum, the
**first** component outside. The lemma is `∑ x, f x = ∑ x, ∑ y, f (x, y)`. Placeholders:
`{α β : Type} [Fintype α] [Fintype β] (f : α × β → ℤ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x, f x)` | `⊢ P (∑ x, ∑ y, f (x, y))` |

### Reading the tiles

**R7 · `simp only [Matrix.of_apply]`** changes the **goal**: the entry `Matrix.of f i j` becomes `f i j`;
when `f` is a `fun`, `i` and `j` are substituted into its body. `simp only` does this under `∑` as well
(`rw [Matrix.of_apply]`, as in E174, only outside binders). Placeholders:
`{m n : Type} [Fintype n] (g : m → n → ℤ) (i : m)`.

| Before | After |
|---|---|
| `⊢ P (∑ j, Matrix.of (fun r c => g r c * 2) i j)` | `⊢ P (∑ x, g i x * 2)` |

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1 · what `finProdFinEquiv` computes.** Block 2, offset 1, block width 4 gives 1 + 4·2 = 9:
`rw [finProdFinEquiv_apply_val]`, then `rfl`. The decode `finProdFinEquiv.symm 9 = (2, 1)` holds by `decide`.

```lean-goal
⊢ ↑(finProdFinEquiv (2, 1)) = 9
⊢ ↑(2, 1).2 + 4 * ↑(2, 1).1 = 9
```

**W2 · a tiled vector sum is the flat sum.** R4 with R5 on the right side, then R6, which closes the goal
(`rw` tries `rfl`):

```lean-goal
⊢ ∑ t, ∑ k, v (finProdFinEquiv (t, k)) = ∑ p, v p
⊢ ∑ t, ∑ k, v (finProdFinEquiv (t, k)) = ∑ i, v (finProdFinEquiv i)
```

**W3 · a tiled dot product** `tiledDot x y = ∑ t, ∑ k, x (fpf (t, k)) * y (fpf (t, k))` equals the flat one:
R1, then R4/R5, then R6 closes it. This is the shape of Part 1 after R1 and R3.

```lean-goal
⊢ tiledDot x y = ∑ p, x p * y p
⊢ ∑ t, ∑ k, x (finProdFinEquiv (t, k)) * y (finProdFinEquiv (t, k)) = ∑ p, x p * y p
⊢ ∑ t, ∑ k, x (finProdFinEquiv (t, k)) * y (finProdFinEquiv (t, k)) = ∑ i, x (finProdFinEquiv i) * y (finProdFinEquiv i)
```

---

## Part 2 · `tiledGemm_eq_mul`

Statement: the launch `tiledGemm A B = A * B`. Entry (i, j) of `tiledGemm A B` is what the thread that
`finProdFinEquiv.symm` decodes i and j to computed. Part 1 rewrites it into an entry of `A * B` at the
re-encoded indices `finProdFinEquiv ((e.symm i).1, (e.symm i).2)`; R8 and R9 show that this is `i` again
(and likewise for `j`). Go to one entry with `ext i j` and read the launch's entry with R1 (or `rw`) and R7
first, as in E174.

**R8 · `Prod.mk.eta`** changes the **goal**. The lemma is `(p.1, p.2) = p`: a pair rebuilt from its
components is the pair. Placeholders: `{α β : Type} (p : α × β)`.

| Before | After `rw [Prod.mk.eta]` |
|---|---|
| `⊢ P (p.1, p.2)` | `⊢ P p` |

**R9 · `Equiv.apply_symm_apply`** changes the **goal**. The lemma is `e (e.symm x) = x`: encoding after
decoding gives the index back. Placeholders: `{α β : Type} (e : α ≃ β) (x : β)`.

| Before | After `rw [Equiv.apply_symm_apply]` |
|---|---|
| `⊢ P (e (e.symm x))` | `⊢ P x` |

**W4 · decode, then re-encode, a flat index.** R8 (here with `simp only`), then R9, which closes the goal:

```lean-goal
⊢ v (finProdFinEquiv ((finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2)) = v p
⊢ v (finProdFinEquiv (finProdFinEquiv.symm p)) = v p
```

---

## Traps

- `simp`, `grind`, `aesop`, and even `simp [kernel, tileA, tileB, Matrix.mul_apply, Fintype.sum_prod_type,
  Equiv.sum_comp]` do not prove Part 1: none of them reindexes the flat K sum by pairs on its own. Do the
  reindexing with `rw` (R4–R6).
- After unfolding `kernel`, `rw [Matrix.mul_apply]` expands the right-hand product `(A * B) …` and
  then fails on the tile product, which sits under `∑ t` (R3). Use `simp only [kernel, Matrix.mul_apply]`.
- `rw [Equiv.sum_comp finProdFinEquiv]` (no `←`) looks for a sum `∑ i, g (finProdFinEquiv i)` and fails with
  "did not find an occurrence of the pattern". You want the other direction, on the flat sum.
- `finProdFinEquiv (a, b)` is `b + n * a`: the **first** component is the block (tile `t`, CTA `bm`), the
  second the offset (`kk`, `ti`). `Fintype.sum_prod_type` puts the first component outside, which matches
  the kernel's loop order `∑ t, ∑ kk`. `Fintype.sum_prod_type_right` puts it inside, and then the two sides
  differ by the order of summation.
- `simp only [tileA, tileB]` without `Matrix.of_apply` leaves `Matrix.of (fun ti kk => …) ti x_1` entries
  on the left. Add R7 to the same call.
- In Part 2, `rw [tiledGemm, kernel_eq_mul_entry]` fails: after `rw [tiledGemm]` the goal holds
  `Matrix.of (fun i j => kernel …) i j`, and `kernel …` appears only after R7.
- `simp only [Equiv.apply_symm_apply]` alone makes no progress on `finProdFinEquiv ((e.symm i).1, (e.symm i).2)`:
  the argument is a rebuilt pair, not `e.symm i`. Apply R8 first, or both in one `simp only`.
- A failing `rw` or `simp only` on these goals may add "Note: The target expression is not type-correct
  under the `instances` transparency level … function expected (A * B) …". The note is harmless here: it
  appears because a `Matrix` entry is a function application. The real error is the first line
  ("did not find an occurrence", "made no progress"); do not chase unfolding.
- All values are in `ℤ`, so reordering the K loop into tiles cannot change the result. The topic's float
  trap shows why the same theorem fails for floating-point sums.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a definition, also under `∑` | `simp only [d]` | R1 |
| entry of a product → sum | `rw [Matrix.mul_apply]` | R2 |
| expand products inside a sum | `simp only [Matrix.mul_apply]` | R3 |
| sum over `κ` → sum over `ι` through `e : ι ≃ κ` | `rw [← Equiv.sum_comp e]` | R4 |
| flat index `Fin (g * B)` ↔ pair (block, offset) | `finProdFinEquiv`, value `b + B * a` | R5, W1 |
| sum over pairs → double sum, first component outside | `rw [Fintype.sum_prod_type]` | R6 |
| entries of `Matrix.of`, also under `∑` | `simp only [Matrix.of_apply]` | R7 |
| `(p.1, p.2)` → `p` | `rw [Prod.mk.eta]` | R8 |
| `e (e.symm x)` → `x` | `rw [Equiv.apply_symm_apply]` | R9 |
| tiled sum = flat sum | `rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]` | W2, W3 |
| matrix equation → entry (i, j) | `ext i j` | TACTIC_STATES |
| see the state | infoview | |
