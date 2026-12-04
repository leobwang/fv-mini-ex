# M325 · Megatron MLP: column-then-row split needs one all-reduce, and the other split is wrong: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), `push Not` (E041) and `by_contra` (E065). E170: an
all-reduce is the sum over nodes. E172: the shards `colShard`/`rowShard` over the pair index
`Fin k × Fin m`, and its proof of the row split `X * B = ∑ s, colShard X s * rowShard B s` (R1–R5
repeat its entries). **New here:** an activation applied entry by entry, `Matrix.map`; applying a
hypothesis about every matrix to matrices you choose; reading one entry of a matrix equation
(`congrFun`); `simp … at h`; a counterexample by contradiction.

The MLP block of a transformer is `Z = σ(X·A)·B`. The input `X` is b × d: b rows (batch × tokens),
d features each. The first linear layer `A` is d × k·m (k·m hidden units), the activation `σ`
(ReLU, GeLU) acts on every entry, and the second linear layer `B` is k·m × e (e output features).
Megatron-LM runs it on k GPUs (ranks). It splits `A` by columns and `B` by rows, along the hidden
dimension both times. Then rank `s` computes its hidden units `σ(X · colShard A s)` with no
communication, multiplies by its rows `rowShard B s`, and **one** all-reduce sums the k partial outputs.
Part 1 proves that this is exact for every `σ`. Parts 2 and 3 split the first layer the other way,
along its contraction dimension d (`X` by columns, `A` by rows). Then each rank holds only a partial
sum of every pre-activation, and σ is applied to the parts. Part 2 proves that this is right for all
inputs only when σ is additive (`σ (x + y) = σ x + σ y`), and Part 3 that relu is not, so the split
is wrong. (Reducing the partial sums before σ would be right, by E172's row split, at the cost of a
second all-reduce per block; the exercise does not state that.)

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `simp only` or `simp … at`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the proof
state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `G : Prop` is a whole goal the entry leaves alone.
- Placeholders are written as Lean binders. `{α : Type}` is any type. `[Mul α] [AddCommMonoid α]` asks
  that `α` have a `*` and a commutative `+` with `0`; `ℤ`, `ℚ`, `ℝ` and `ℂ` qualify. `[Fintype ι]` asks
  that `ι` be finite, as `Fin k` is, so that `∑ s : ι` makes sense.
- The guide's `strideShard A t` (rank `t` keeps the columns `(0, t), (1, t), …`, every k-th column)
  plays the role of the shards: it is a reindexing too, but not the exercise's. The guide's
  `clip x = min x 1` plays the role of relu.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `M.map σ` | the matrix with entries `σ (M i j)`: the activation applied to every entry |
| `(X * A).map σ` | the full activation `σ(X·A)`, b × (k·m), before any split |
| `(X * colShard A s).map σ` | what rank `s` computes in the first layer: its m hidden units |
| `σ (∑ j, X i j * A j (x, x_1))` | hidden unit `(x, x_1)` of row `i`: σ of its pre-activation |
| `colShard X s * rowShard A s` | in Parts 2–3, rank `s`'s partial pre-activation (a part of `X * A`) |
| `∑ s, M s` | the sum of the ranks' matrices, which the all-reduce computes |
| `relu x` | `max x 0`: `x` if `x ≥ 0`, else `0` |
| `of fun p x => e` | `Matrix.of`: the matrix whose entry at row `p`, column `x` is `e` |
| `p.1`, `p.2` | the two components of a pair index `p = (s, j)` |
| `¬∃ X A, a ≠ b` | there are no `X`, `A` with `a ≠ b` |
| `x`, `x_1`, `j_1`, … | names Lean picks for bound variables; the name does not matter |

---

## Part 1 · `megatron_mlp`

Statement: `(X * A).map σ * B = ∑ s, (X * colShard A s).map σ * rowShard B s` for every `σ : ℝ → ℝ`.
This is E172's row split for the matrix `(X * A).map σ`, and E172's proof works. σ does not get in
the way: it acts entry by entry and a column shard only picks entries, so rank `s`'s activation is
column shard `s` of the full activation by definition (R6). After R4 you see it: both sides apply σ to
the same pre-activation.

**R1 · `rw [Matrix.mul_apply]`** changes the **goal**: an entry of a product becomes a sum over the inner
index, here a pair. The lemma is `Matrix.mul_apply : (M * N) i k = ∑ j, M i j * N j k`. Placeholders:
`{α : Type} [Mul α] [AddCommMonoid α] {m k l n : ℕ} (M : Matrix (Fin m) (Fin k × Fin l) α)
(N : Matrix (Fin k × Fin l) (Fin n) α) (i : Fin m) (c : Fin n)`.

| Before | After |
|---|---|
| `⊢ P ((M * N) i c)` | `⊢ P (∑ j, M i j * N j c)` |

**R2 · `rw [Matrix.sum_apply]`** changes the **goal**: an entry of a sum of matrices becomes the sum of
the entries, `(∑ c ∈ s, g c) i j = ∑ c ∈ s, g c i j`. Placeholders: `{α : Type} [AddCommMonoid α]
{m n r : ℕ} (g : Fin r → Matrix (Fin m) (Fin n) α) (i : Fin m) (j : Fin n)`.

| Before | After |
|---|---|
| `⊢ P ((∑ c, g c) i j)` | `⊢ P (∑ c, g c i j)` |

**R3 · `rw [Fintype.sum_prod_type]`** changes the **goal**: a sum over pairs becomes a double sum,
`∑ x, f x = ∑ x, ∑ y, f (x, y)`. Placeholders: `{β : Type} [AddCommMonoid β] {k l : ℕ}
(f : Fin k × Fin l → β)`.

| Before | After |
|---|---|
| `⊢ P (∑ p, f p)` | `⊢ P (∑ x, ∑ y, f (x, y))` |

**R4 · `simp only [Matrix.mul_apply, Matrix.map_apply]`** changes the **goal**: **under a binder**
(`rw` cannot reach there), product entries become sums and entries of `M.map f` become `f` of the
entry. `Matrix.map_apply : M.map f i j = f (M i j)`. Placeholders: `{r m l n : ℕ} (f : ℝ → ℝ)
(M : Fin r → Matrix (Fin m) (Fin l) ℝ) (N : Fin r → Matrix (Fin l) (Fin n) ℝ) (i : Fin m) (c : Fin n)`.

| Before | After |
|---|---|
| `⊢ P (∑ s, (M s * N s).map f i c)` | `⊢ P (∑ x, f (∑ j, M x i j * N x j c))` |

**R5 · `simp only [D, Matrix.of_apply]`** changes the **goal**: entries of a defined reindexing `D`, even
under binders, become the entries they point to. In the exercise `D` is both `colShard` and
`rowShard`: list both. Once the two sides agree, it closes the goal. Placeholders:
`{d m k : ℕ} (A : Matrix (Fin d) (Fin m × Fin k) ℝ) (i : Fin d) (q : Fin m)`, with the guide's
`strideShard`.

| Before | After |
|---|---|
| `⊢ P (∑ t, strideShard A t i q)` | `⊢ P (∑ x, A i (q, x))` |

**R6 · `rfl`** **closes** an equation whose two sides unfold to the same term. Applying `f` to every
entry and then picking columns, or picking and then applying `f`, gives the same entries by
definition. In the exercise `rfl` closes the goal after R3 or after R4 (what is left is unfolding),
but not the theorem itself: a sum over pairs and a double sum are equal by a lemma (R3).

```lean-goal
⊢ (strideShard A t).map f = strideShard (A.map f) t
```

**W1 · an entry of a strided shard's activation** (guide W1). R4 under `∑ t`, then R5 reads the shard;
both sides then agree, so R5 closes the goal:

```lean-goal
⊢ ∑ t, (X * strideShard A t).map f i q = ∑ t, f (∑ p, X i p * A p (q, t))
⊢ ∑ x, f (∑ j, X i j * strideShard A x j q) = ∑ t, f (∑ p, X i p * A p (q, t))
```

---

## Part 2 · `row_split_forces_additive`

Statement: if `(X * A).map σ = ∑ s, (colShard X s * rowShard A s).map σ` for all
`X : Matrix (Fin 1) (Fin 2 × Fin 1) ℝ` and `A : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ`, then
`σ (x + y) = σ x + σ y` for all `x y : ℝ`. The contraction dimension is split over k = 2 ranks of
m = 1 index each, and `X * A` is 1 × 1: one pre-activation. Rank `s` holds the part
`colShard X s * rowShard A s` and applies σ to it. Choose `X` all ones and `A` with `x` on rank 0 and
`y` on rank 1: the pre-activation is `x + y`, the parts are `x` and `y`, and entry (0, 0) of the
hypothesis is the additivity you want.

**R7 · `have hM := h (Matrix.of fun p _ => e)`** changes the **context**: a hypothesis
`h : ∀ M, P M` is a function, and applying it to a matrix gives `P` of that matrix. A theorem applies
the same way: `have h := thm a b c` (Part 3). `!![…]` builds matrices indexed by `Fin r` and `Fin c`
only, so with a pair index you write the entries as a function of the index, using `p.1` and `p.2`.
Placeholders: `(P : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ → Prop) (h : ∀ M, P M)`.

| Before | After |
|---|---|
| `⊢ G` | `hM : P (of fun p x => if p.2 = 1 then 3 else 0) ⊢ G` |

**R8 · `have hij := congrFun (congrFun h i) j`** changes the **context**: from an equation of matrices it
gets the equation of entry `(i, j)`. A matrix is a function of the row whose values are functions of
the column. `congrFun : f = g → ∀ a, f a = g a`, so `congrFun h i : M i = N i`, and once more for `j`.
Placeholders: `{m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n)`.

| Before | After |
|---|---|
| `h : M = N ⊢ G` | `hij : M i j = N i j ⊢ G` |

**R9 · `simp [l₁, …] at h`** changes the **context**: it simplifies the hypothesis `h` instead of the
goal, with the same lemmas and definitions `simp` would use (it applies `Matrix.map_apply` by itself).
When `h` becomes `False`, the goal is closed. Placeholders: `(x : ℝ)`.

| Before | After |
|---|---|
| `h : x + 0 = 3 ⊢ G` | `h : x = 3 ⊢ G` |
| `h : 2 = 2 + 1 ⊢ False` | no goals |

**R10 · `Fin.sum_univ_two`** changes the **goal**: a sum over `Fin 2` becomes two terms. In the exercise
it expands the sum over the two ranks. Placeholders: `{β : Type} [AddCommMonoid β] (f : Fin 2 → β)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1)` |

**W2 · a function that commutes with every sum of two 1 × 1 matrices is additive** (guide W2). Apply
the hypothesis to the matrices `[x]` and `[y]` (R7), take entry (0, 0) (R8), and `simp at` it (R9):

```lean-goal
⊢ f (x + y) = f x + f y
```

| Before R7 | After R7, R8, then `simp at h00` |
|---|---|
| `h : ∀ (M N : Matrix (Fin 1) (Fin 1) ℝ), (M + N).map f = M.map f + N.map f ⊢ f (x + y) = f x + f y` | `h00 : f (x + y) = f x + f y ⊢ f (x + y) = f x + f y` |

---

## Part 3 · `row_split_first_layer_wrong`

Statement: there are `X` and `A` (the shapes of Part 2) with
`(X * A).map relu ≠ ∑ s, (colShard X s * rowShard A s).map relu`. relu is additive on numbers of the
same sign: `relu (a + b) = relu a + relu b` when `a, b ≥ 0` or `a, b ≤ 0`. On numbers of opposite
signs it is not, so by Part 2 the split cannot be right for every `X` and `A`.

**R11 · `by_contra hne`** changes the **goal and the context**: the goal `Q` becomes `False`, and the
context gains `hne : ¬Q`. Placeholders: `(Q : Prop)`.

| Before | After |
|---|---|
| `⊢ Q` | `hne : ¬Q ⊢ False` |

**R12 · `push Not at hne`** changes the **context**: it moves `¬` inward, so `¬∃ a b, F a b ≠ G a b`
becomes `∀ a b, F a b = G a b`. Placeholders: `{α β γ : Type} (F G : α → β → γ)`.

| Before | After |
|---|---|
| `hne : ¬∃ a b, F a b ≠ G a b ⊢ False` | `hne : ∀ (a : α) (b : β), F a b = G a b ⊢ False` |

**R13 · `norm_num [d] at h`** changes the **context**: it unfolds the definition `d`, evaluates `min`
and `max` on numerals and does the arithmetic. When `h` becomes `False`, the goal is closed.
`norm_num` does not unfold your own definitions unless you list them, so in the exercise write
`norm_num [relu] at h`. Placeholders: the guide's `clip x = min x 1`.

| Before | After |
|---|---|
| `h : clip (1 + 1) = clip 1 + clip 1 ⊢ False` | no goals |

**W3 · `|·|` does not commute with sums** (guide W3): R11, R12, then W2 applied to `abs`, `hne`, `1`
and `-1` (R7), then `norm_num at h` (R13):

```lean-goal
⊢ ∃ M N, (M + N).map abs ≠ M.map abs + N.map abs
```

| After R11, R12 | After W2 at `1`, `-1` |
|---|---|
| `hne : ∀ (M N : Matrix (Fin 1) (Fin 1) ℝ), (M + N).map abs = M.map abs + N.map abs ⊢ False` | `h : \|1 + -1\| = \|1\| + \|(-1)\| ⊢ False` |

---

## Traps

- The hole is the `sorry` after `-- END SPEC`, and `:=` is already written. Without `by`, Lean reads
  the proof as a term: `ext i j` fails with "Unknown identifier `i`", `intro x y` with "Unknown
  identifier `intro`".
- `rfl` on `megatron_mlp` itself fails: "The left-hand side … is not definitionally equal to the
  right-hand side". A sum over pairs and a double sum are equal by a lemma (R3), not by unfolding.
  After R1–R3, `rfl` does close it.
- `simp`, `grind` and `exact?` do not prove `megatron_mlp`. One
  `simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, colShard, rowShard]` after
  `ext i j` does: a correct proof too, but it hides where the all-reduce comes from.
- `h !![1, 1]` does not typecheck: "has type `Matrix (Fin 1) (Fin 2) ?m` but is expected to have type
  `Matrix (Fin 1) (Fin 2 × Fin 1) ℝ`". Use `Matrix.of fun _ _ => …` (R7).
- `simp … at` the matrix equation itself, without R8, stops at matrices:
  `hxy : … = ((of fun i j => 1) * of fun i j => x).map σ + ((of fun i j => 1) * of fun i j => y).map σ`.
  Take an entry first.
- Without `Fintype.sum_prod_type` and `Fin.sum_univ_two`, the entry stops at
  `h00 : σ (∑ x_1, if x_1.1 = 0 then x else y) = σ x + σ y`.
- Numbers of the same sign prove nothing in Part 3: with `1` and `1`, `norm_num [relu] at h` turns
  `h` into `True`, and `False` stays open.
- Without `relu` in the list, `norm_num at h` leaves `h : relu 0 = relu 1 + relu (-1)`.
- `push_neg` still works but is deprecated: write `push Not`.
- The topic's convention: a shard is a reindexing over `Fin k × Fin m`, never `Matrix.submatrix` with
  index arithmetic.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| row split, entry by entry | `ext i j; rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]` | R1, R2, R3 |
| products and activations under `∑` | `simp only [Matrix.mul_apply, Matrix.map_apply]` | R4 |
| shard entries | `simp only [colShard, rowShard, Matrix.of_apply]` | R5 |
| sides equal by unfolding | `rfl` | R6 |
| use `h : ∀ X A, …` at chosen matrices | `have hM := h (Matrix.of fun _ _ => 1) (Matrix.of fun p _ => …)` | R7 |
| entry (i, j) of `h : M = N` | `have hij := congrFun (congrFun h i) j` | R8 |
| simplify a hypothesis | `simp [lemmas] at h` | R9 |
| sum over 2 ranks | `Fin.sum_univ_two` | R10 |
| prove `∃ …, a ≠ b` from a theorem | `by_contra hne`, `push Not at hne` | R11, R12 |
| evaluate `relu` on numerals in `h` | `norm_num [relu] at h` | R13 |
| see the state | infoview | |
