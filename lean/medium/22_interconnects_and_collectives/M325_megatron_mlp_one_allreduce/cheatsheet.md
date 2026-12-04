# M325 · Megatron MLP: one all-reduce suffices for the column-then-row split; a row-split first layer must reduce before σ: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E170: an all-reduce is the sum over nodes. E172: the
shards `colShard`/`rowShard` over the pair index `Fin k × Fin m`, and its proof of the row split
`X * B = ∑ s, colShard X s * rowShard B s` (R5–R9 repeat its entries). **New here:** an activation
applied entry by entry, `Matrix.map`. Also `generalize`, a counterexample to an equation of matrices
(`∃ … , … ≠ …`), `congrFun`, `simp … at h`, and `simp` on `max`.

The MLP block of a transformer is `Z = σ(X·A)·B`: a first linear layer `A` (d → k·m hidden units), an
activation `σ` such as ReLU or GeLU applied to every entry, and a second linear layer `B` (k·m → e).
Megatron-LM runs it on k GPUs (ranks). It splits `A` by columns and `B` by rows, along the hidden
dimension both times. Then rank `s` computes its hidden units `σ(X · colShard A s)` with no
communication, multiplies by its rows `rowShard B s`, and **one** all-reduce sums the k partial outputs.
Part 1 proves that this is exact for every `σ`: one all-reduce suffices. Part 2 shows what goes wrong
when the first layer is split the other way, along its contraction dimension d (`X` by columns, `A`
by rows). Then each rank holds only a partial sum of every pre-activation, and relu applied to the
parts can give the wrong result. The partial sums must be reduced before `σ`, so this split needs an
all-reduce there as well: two per block instead of one.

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
  plays the role of the shards: it is a reindexing too, but not the exercise's.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `M.map σ` | the matrix with entries `σ (M i j)`: the activation applied to every entry |
| `(X * A).map σ` | the full activation `σ(X·A)`, b × (k·m), before any split |
| `(X * colShard A s).map σ` | what rank `s` computes in the first layer: its m hidden units |
| `colShard Y x * rowShard B x` | rank `x`'s partial output in the second layer, a full b × e matrix |
| `∑ s, M s` | the sum of the ranks' matrices, which the all-reduce computes |
| `relu x` | `max x 0`: `x` if `x ≥ 0`, else `0` |
| `of fun p x => e` | `Matrix.of`: the matrix whose entry at row `p`, column `x` is `e` |
| `p.1`, `p.2` | the two components of a pair index `p = (s, j)` |
| `a ≠ b` | `a = b → False` |
| `x`, `x_1`, `j_1`, … | names Lean picks for bound variables; the name does not matter |

---

## Part 1 · `megatron_mlp`

Statement: `(X * A).map σ * B = ∑ s, (X * colShard A s).map σ * rowShard B s` for every `σ : ℝ → ℝ`.
Rank `s`'s activation is column shard `s` of the full activation (R1, R2). Rewrite with that under the
`∑` (R3) and give the activation a name (R4). What is left is E172's row split, and the sum (the one
all-reduce) computes it.

**R1 · `rfl`** **closes** an equation whose two sides unfold to the same term. `M.map f` applies `f` to
every entry, and a shard picks entries. Applying `f` and then picking columns, or picking and then
applying `f`, gives the same entries by definition. With the product in front, as in the exercise,
the same holds: column `(s, j)` of `X * A` is by definition the product of `X` with column `(s, j)`
of `A`.

```lean-goal
⊢ (strideShard A t).map f = strideShard (A.map f) t
```

**R2 · `have h : ∀ t, L t = R t := fun t => rfl`** changes the **context**: it adds an equation for every
`t`. `fun t => rfl` proves the `∀`: given `t`, `rfl` (R1) proves that instance. Placeholders:
`{d m k : ℕ} (f : ℝ → ℝ) (A : Matrix (Fin d) (Fin m × Fin k) ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ∀ (t : Fin k), (strideShard A t).map f = strideShard (A.map f) t ⊢ G` |

**R3 · `simp only [hFG]`** with `hFG : ∀ s, F s = G s` changes the **goal**: every `F s` inside `∑ s, …`
becomes `G s`. `rw [hFG]` cannot do this, because `s` is bound by the sum. Placeholders:
`{ι α : Type} [Fintype ι] [AddCommMonoid α] (F G : ι → α)`.

| Before | After |
|---|---|
| `⊢ P (∑ s, F s)` | `⊢ P (∑ x, G x)` |

**R4 · `generalize e = Y`** changes the **goal and the context**: every copy of the term `e` becomes a
new variable `Y`, about which nothing is known. The goal must then hold for every `Y`. Use it to see
that a goal is an identity you already know, applied to `e`. Placeholders:
`{m n : ℕ} (f : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)`.

| Before | After |
|---|---|
| `⊢ P (A.map f)` | `Y : Matrix (Fin m) (Fin n) ℝ ⊢ P Y` |

After R2, R3 and R4 the exercise's goal is `Y * B = ∑ x, colShard Y x * rowShard B x`. That is E172's
row split for `Y`. R5–R9 are its steps, after `ext i j` (TACTIC_STATES, "Extensionality").

**R5 · `rw [Matrix.mul_apply]`** changes the **goal**: an entry of a product becomes a sum over the inner
index, here a pair. The lemma is `Matrix.mul_apply : (M * N) i k = ∑ j, M i j * N j k`. Placeholders:
`{α : Type} [Mul α] [AddCommMonoid α] {m k l n : ℕ} (M : Matrix (Fin m) (Fin k × Fin l) α)
(N : Matrix (Fin k × Fin l) (Fin n) α) (i : Fin m) (c : Fin n)`.

| Before | After |
|---|---|
| `⊢ P ((M * N) i c)` | `⊢ P (∑ j, M i j * N j c)` |

**R6 · `rw [Matrix.sum_apply]`** changes the **goal**: an entry of a sum of matrices becomes the sum of
the entries, `(∑ c ∈ s, g c) i j = ∑ c ∈ s, g c i j`. Placeholders: `{α : Type} [AddCommMonoid α]
{m n r : ℕ} (g : Fin r → Matrix (Fin m) (Fin n) α) (i : Fin m) (j : Fin n)`.

| Before | After |
|---|---|
| `⊢ P ((∑ c, g c) i j)` | `⊢ P (∑ c, g c i j)` |

**R7 · `rw [Fintype.sum_prod_type]`** changes the **goal**: a sum over pairs becomes a double sum,
`∑ x, f x = ∑ x, ∑ y, f (x, y)`. Placeholders: `{β : Type} [AddCommMonoid β] {k l : ℕ}
(f : Fin k × Fin l → β)`.

| Before | After |
|---|---|
| `⊢ P (∑ p, f p)` | `⊢ P (∑ x, ∑ y, f (x, y))` |

**R8 · `simp only [Matrix.mul_apply]`** changes the **goal**: product entries **under a binder** become
sums (`rw` cannot reach them). Placeholders: `{α : Type} [Mul α] [AddCommMonoid α] {r m l n : ℕ}
(M : Fin r → Matrix (Fin m) (Fin l) α) (N : Fin r → Matrix (Fin l) (Fin n) α) (i : Fin m) (c : Fin n)`.

| Before | After |
|---|---|
| `⊢ P (∑ s, (M s * N s) i c)` | `⊢ P (∑ x, ∑ j, M x i j * N x j c)` |

**R9 · `simp only [D, Matrix.of_apply]`** changes the **goal**: entries of a defined reindexing `D`, even
under binders, become the entries they point to. In the exercise `D` is both `colShard` and
`rowShard`: list both. Once the two sides agree, it closes the goal. Placeholders:
`{d m k : ℕ} (A : Matrix (Fin d) (Fin m × Fin k) ℝ) (i : Fin d) (q : Fin m)`, with the guide's
`strideShard`.

| Before | After |
|---|---|
| `⊢ P (∑ t, strideShard A t i q)` | `⊢ P (∑ x, A i (q, x))` |

**W1 · an activation commutes with a strided shard** (guide W1). R2 states it for every `t`, and R3
rewrites under `∑ t`. Both sides are then equal, so `simp only` closes the goal:

```lean-goal
⊢ ∑ t, (X * strideShard A t).map f * C t = ∑ t, strideShard ((X * A).map f) t * C t
```

---

## Part 2 · `row_split_first_layer_wrong`

Statement: there are `X : Matrix (Fin 1) (Fin 2 × Fin 1) ℝ` and `A : Matrix (Fin 2 × Fin 1) (Fin 1) ℝ`
with `(X * A).map relu ≠ ∑ s, (colShard X s * rowShard A s).map relu`. Now the first layer's
contraction dimension is split over k = 2 ranks of m = 1 index each. Rank `s` holds a partial
pre-activation `colShard X s * rowShard A s`, relu is applied to it, and the results are summed. By
E172 the partial products sum to `X * A`, but relu is applied too early. relu is additive on numbers
of the same sign: `relu (a + b) = relu a + relu b` when `a, b ≥ 0` or `a, b ≤ 0`. So the witnesses
must give the two ranks parts of opposite signs.

**R10 · `refine ⟨Matrix.of fun p _ => e, ?_⟩`** changes the **goal**: it supplies the witness of an `∃`
(TACTIC_STATES, `refine ⟨x, ?_⟩`). Give two witnesses with `⟨X, A, ?_⟩`. `!![…]` builds matrices
indexed by `Fin r` and `Fin c` only, so with a pair index you write the entries as a function of the
index, using `p.1` and `p.2`. Placeholders: `(P : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ ∃ M, P M` | `⊢ P (of fun p x => if p.2 = 1 then 3 else 0)` |

**R11 · `intro h`** on `a ≠ b` changes the **goal and the context**: `a ≠ b` means `a = b → False`, so the
equation becomes a hypothesis and the goal becomes `False`. Placeholders: `{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `⊢ a ≠ b` | `h : a = b ⊢ False` |

**R12 · `have hij := congrFun (congrFun h i) j`** changes the **context**: from an equation of matrices it
gets the equation of entry `(i, j)`. A matrix is a function of the row whose values are functions of
the column. `congrFun : f = g → ∀ a, f a = g a`, so `congrFun h i : M i = N i`, and once more for `j`.
Placeholders: `{m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n)`.

| Before | After |
|---|---|
| `h : M = N ⊢ G` | `hij : M i j = N i j ⊢ G` |

**R13 · `simp [l₁, …] at h`** changes the **context**: it simplifies the hypothesis `h` instead of the
goal, with the same lemmas and definitions `simp` would use. When `h` becomes `False`, the goal is
closed. Placeholders: `(x : ℝ)`.

| Before | After |
|---|---|
| `h : x + 0 = 3 ⊢ G` | `h : x = 3 ⊢ G` |
| `h : 2 = 2 + 1 ⊢ False` | no goals |

**R14 · `Fin.sum_univ_two`** changes the **goal**: a sum over `Fin 2` becomes two terms. In the exercise
it expands the sum over the two ranks. Placeholders: `{β : Type} [AddCommMonoid β] (f : Fin 2 → β)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1)` |

**R15 · `Matrix.map_apply`** changes the **goal**: an entry of `M.map f` becomes `f` of the entry. `simp`
applies it by itself. Placeholders: `{m n : ℕ} (f : ℝ → ℝ) (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
(j : Fin n)`.

| Before | After |
|---|---|
| `⊢ P (M.map f i j)` | `⊢ P (f (M i j))` |

**R16 · `simp` on `max`** changes the **goal**: on numerals it evaluates `max a 0`, so `max 2 0` becomes
`2` and `max (-2) 0` becomes `0`. `simp` does not unfold your own definitions unless you list them,
so write `simp [relu]`. Placeholders: `(P : ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (max 2 0 + max (-2) 0)` | `⊢ P 2` |

**W2 · `|·|` is not additive on matrices** (guide W2). Take the 1 × 1 matrices `M = [1]` and `N = [-1]`:
`|1 + (-1)| = 0`, but `|1| + |-1| = 2`. Give the witnesses (R10) and turn `≠` into `False` (R11):

```lean-goal
⊢ ∃ M N, (M + N).map abs ≠ M.map abs + N.map abs
⊢ ((of fun x x_1 => 1) + of fun x x_1 => -1).map abs ≠ (of fun x x_1 => 1).map abs + (of fun x x_1 => -1).map abs
```

Then take entry (0, 0) (R12) and `simp at` it (R13). R12 adds the entry equation
`h00 : ((of fun x x_1 => 1) + of fun x x_1 => -1).map abs 0 0 = ((of fun x x_1 => 1).map abs + (of fun x x_1 => -1).map abs) 0 0`
(the infoview prints it over three lines), and `simp at h00` evaluates both sides. `simp` stops at a
numeral equation, and `norm_num at h00` turns it into `False`. The table spans both steps:

| Before R12 | After R12, then `simp at h00` |
|---|---|
| `h : ((of fun x x_1 => 1) + of fun x x_1 => -1).map abs = (of fun x x_1 => 1).map abs + (of fun x x_1 => -1).map abs ⊢ False` | `h00 : 0 = 1 + 1 ⊢ False` |

---

## Traps

- The hole is the `sorry` after `-- END SPEC`, and `:=` is already written. Without `by`, Lean reads
  the proof as a term: Part 1 fails with "Unknown identifier `simp`", Part 2 with "Unknown identifier
  `refine`".
- `rw [h]` with `h : ∀ s, (X * colShard A s).map σ = colShard ((X * A).map σ) s` fails with "Did not
  find an occurrence of the pattern": the occurrences sit under `∑ s`. Use `simp only [h]` (R3).
- `rfl` closes R1's per-rank fact but not the theorem: "The left-hand side is not definitionally equal
  to the right-hand side". A sum over pairs and a double sum are equal by a lemma (R7), not by
  unfolding.
- `simp`, `grind` and `exact?` do not prove `megatron_mlp`. After `ext i j`,
  `simp [colShard, rowShard, Matrix.mul_apply]` stops at
  `∑ x, σ (∑ j, X i j * A j x) * B x j = (∑ x, (X * of fun i j => A i (x, j)).map σ * of fun i j => B (x, i) j) i j`.
  With `Matrix.sum_apply` and `Fintype.sum_prod_type` added, that one `simp` call closes it. That is a
  correct proof too, but it hides where the all-reduce comes from.
- `!![1, 1]` is not an `X`: "has type `Matrix (Fin 1) (Fin 2) ?m` but is expected to have type
  `Matrix (Fin 1) (Fin 2 × Fin 1) ℝ`". Use `Matrix.of fun _ _ => …` (R10).
- `simp … at h` on the matrix equation itself, without R12, stops at matrices:
  `h : … = ((of fun i j => 1) * of fun i j => 1).map relu + ((of fun i j => 1) * of fun i j => -1).map relu`.
  Take an entry first.
- Witnesses whose parts have the same sign prove nothing. With every entry `1`, the first `simp … at h00`
  leaves `h00 : relu 2 = 2 * relu 1`, the second (`simp [relu] at h00`) turns it into `h00 : True`,
  and the goal `False` stays open.
- Without `Fintype.sum_prod_type` and `Fin.sum_univ_two`, the entry stops at
  `relu (∑ x, if x.1 = 0 then 1 else -1) = relu 1 + relu (-1)`. Without `relu` in the second `simp`,
  `simp at h00` on `h00 : relu 0 = relu 1 + relu (-1)` fails with "`simp` made no progress".
- The topic's convention: a shard is a reindexing over `Fin k × Fin m`, never `Matrix.submatrix` with
  index arithmetic.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| per-rank fact that holds by unfolding | `have h : ∀ s, L s = R s := fun s => rfl` | R1, R2 |
| rewrite under `∑ s` with a `∀ s` equation | `simp only [h]` | R3 |
| see a goal as a known identity | `generalize e = Y` | R4 |
| row split, entry by entry | `ext i j; rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]` | R5, R6, R7 |
| products, then shard entries, under `∑` | `simp only [Matrix.mul_apply]`, `simp only [colShard, rowShard, Matrix.of_apply]` | R8, R9 |
| a matrix with a pair index | `Matrix.of fun p _ => if p.1 = 0 then … else …` | R10 |
| prove `a ≠ b` | `intro h`, then derive `False` | R11 |
| entry (i, j) of `h : M = N` | `have hij := congrFun (congrFun h i) j` | R12 |
| simplify a hypothesis | `simp [lemmas] at h` | R13 |
| sum over 2 ranks | `Fin.sum_univ_two` | R14 |
| entry of `M.map f` | `Matrix.map_apply` (`simp` uses it) | R15 |
| evaluate `relu` on numerals | `simp [relu]` | R16 |
| numeral equation in a hypothesis | `norm_num at h` | W2 |
| see the state | infoview | |
