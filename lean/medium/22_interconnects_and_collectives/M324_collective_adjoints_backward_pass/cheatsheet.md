# M324 · Backward pass of collectives: reduce-scatter is the adjoint of all-gather: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `def`, `rw`, `simp`. The (node, chunk) layout and the
three collectives of the topic warm-up E170, whose definitions this problem reuses unchanged.
**New here:** rearranging finite sums by hand (`Finset.sum_mul`, `Finset.mul_sum`, `Finset.sum_comm`),
rewriting one side of an equation with `conv_rhs`, the dot product `⬝ᵥ`, and adjoints of collectives:

A map `F` sends states to states (or vectors to vectors), and a pairing `⟨a, b⟩` multiplies two
objects entry by entry and adds the products up (`inner2` on states, `∑ i, a i * b i` on one value per
node, `⬝ᵥ` on vectors). A map `G` is the **adjoint** of `F` when `⟨G g, s⟩ = ⟨g, F s⟩` for every `g`
and `s`. In backpropagation, if the forward pass computes `F s` and `g` is the gradient of the loss with
respect to `F s`, then the gradient with respect to `s` is `G g`. So the adjoint of a collective is the
collective that its backward pass runs:

- ZeRO/FSDP all-gather the parameter shards in the forward pass. Part 1 shows that the adjoint of
  all-gather is reduce-scatter, so the backward pass reduce-scatters the gradients.
- All-reduce is its own adjoint (Part 2). It is also all-gather after reduce-scatter (E170), and the
  adjoint of a composition is the composition of the adjoints in reverse order, which gives the same.
- Megatron-LM's operator `f` copies the input to every tensor-parallel rank (a broadcast). Part 3 shows
  that the adjoint of a broadcast is a reduce: it sums the ranks' vectors into one vector. In Megatron
  the input of `f` is already held by every rank, so every rank needs that sum, and the backward of `f`
  is an all-reduce (a reduce whose result every rank keeps).

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{ι κ : Type} [Fintype ι] [Fintype κ]` are two index types
  with finitely many elements, such as `Fin n` and `Fin m`, so `∑ i, …` over all of them makes sense. A
  bracket such as `[AddCommMonoid β]` is a requirement on `β` (a *type class*): `β` has a `0` and a
  commutative, associative `+`; `ℝ` qualifies.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `x : Fin n → Fin n → ℝ` | a state: `x i c` is chunk `c` as node `i` holds it (E170) |
| `y : Fin n → ℝ` | one value per node, as after a reduce-scatter |
| `inner2 x z` | `∑ i, ∑ c, x i c * z i c`: the pairing of two states |
| `∑ x_1, ∑ x_2, …` | the same sums after `simp`: it renames bound variables to `x`, `x_1`, `x_2`, `y`. The names do not matter |
| `∑ i, (∑ j, x j i) * y i` | the product sits outside the inner sum; R2 moves it in |
| `v ⬝ᵥ u` | `dotProduct v u = ∑ i, v i * u i` (R7) |
| `bcast v i` | node `i`'s copy of `v` after a broadcast, a vector `Fin m → ℝ` |
| `reduceSum w c` | entry `c` of the nodes' vectors summed, `∑ j, w j c` |

---

## Part 1 · `reduceScatter_adjoint`

Statement: `∑ i, reduceScatter x i * y i = inner2 x (allGather y)`. Unfolded, the left side is
$\sum_i \big(\sum_j x_{ji}\big)\, y_i$ and the right side is $\sum_i \sum_c x_{ic}\, y_c$. Both are the
sum of $x_{jc}\, y_c$ over all pairs (node $j$, chunk $c$), added up in a different order.

**R1 · `simp only [D]`** changes the **goal**: a defined name is replaced by its body wherever it
has all its arguments, also under `∑`. Placeholders: `(y : Fin 3 → ℝ)`, with the guide's
`double y i = 2 * y i` and `total f = ∑ i, f i`. `rw [D]` only unfolds `D` with all its arguments
outside any binder. Under `∑ i, …` the argument is the bound `i`, so `rw [reduceScatter]` fails
there (Traps). `simp` may rename the bound variables.

Where the name lacks arguments, `simp only` does not unfold it either: in `total (double y)` the
`i` of `double y i` is missing, and `simp only [double]` alone fails with "`simp` made no progress".
List the name around it in the same call: `simp only [total, double]` unfolds `total`, which gives
`double y i` its argument, and then unfolds `double` (second row). The exercise has the same shape:
`inner2 x (allGather y)`, `inner2 (allReduce x) z`, `bcast v i ⬝ᵥ w i` and `v ⬝ᵥ reduceSum w`.

| Before | After |
|---|---|
| `⊢ P (∑ i, double y i)` | `⊢ P (∑ x, 2 * y x)` |
| `⊢ P (total (double y))` | `⊢ P (∑ x, 2 * y x)` |

The first row is `simp only [double]`, the second `simp only [total, double]`.

**R2 · `Finset.sum_mul`** changes the **goal**: `(∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a`, a factor moves
into a sum. Here `∑ i ∈ s` sums over a finite set `s`; `∑ i` is the case where `s` is the whole type.
Placeholders: `{ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) (g : κ → ℝ)`. In the example the
factor `g k` depends on the outer bound variable `k`, so only `simp only [Finset.sum_mul]` reaches it;
`rw` finds no occurrence.

| Before | After `simp only [Finset.sum_mul]` |
|---|---|
| `⊢ P (∑ k, (∑ i, f i k) * g k)` | `⊢ P (∑ x, ∑ i, f i x * g x)` |

**R3 · `Finset.mul_sum`** changes the **goal**: `a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i`, the same with the
factor on the left. Placeholders as in R2.

| Before | After `simp only [Finset.mul_sum]` |
|---|---|
| `⊢ P (∑ k, g k * ∑ i, f i k)` | `⊢ P (∑ x, ∑ i, g x * f i x)` |

**R4 · `rw [Finset.sum_comm]`** changes the **goal**. The lemma is
`∑ x ∈ s, ∑ y ∈ t, f x y = ∑ y ∈ t, ∑ x ∈ s, f x y`: two sums over independent indices can be swapped.
`rw` swaps the **first** double sum it finds, reading the goal from the left, so in `L = R` it swaps
the outer sums of `L` when `L` is a double sum. If both sides then agree up to the names of bound
variables, `rw` closes the goal by itself (the second example). Placeholders:
`{ι κ β : Type} [Fintype ι] [Fintype κ] [AddCommMonoid β] (f : ι → κ → β)`.

| Before | After `rw [Finset.sum_comm]` |
|---|---|
| `⊢ P (∑ i, ∑ k, f i k)` | `⊢ P (∑ y, ∑ x, f x y)` |
| `⊢ ∑ i, ∑ k, f i k = ∑ k, ∑ i, f i k` | no goal |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: a node-local pair needs no swap.** `nodeTotal x i = ∑ c, x i c` sums a node's own chunks, and
`fill y i c = y i` writes a node's value into all its chunks. They are adjoint without any data moving
between nodes. R1 gives

```lean-goal
⊢ ∑ x_1, (∑ c, x x_1 c) * y x_1 = ∑ x_1, ∑ x_2, x x_1 x_2 * y x_1
```

and R2 then makes both sides the same double sum, which closes the goal. In the exercise the
reduction runs over the *node* index while the pairing runs over the chunk, so the sums come out in
the wrong order and R4 is needed.

**W2: the transpose is the adjoint**, `∑ i, y i * ∑ j, A i j * u j = ∑ j, (∑ i, y i * A i j) * u j`.
`simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]` moves every factor inside (R3, R2) and brackets
every product the same way:

```lean-goal
⊢ ∑ x, ∑ i, y x * (A x i * u i) = ∑ x, ∑ x_1, y x_1 * (A x_1 x * u x)
```

Then `rw [Finset.sum_comm]` (R4) swaps the left side and closes the goal. Reduce-scatter is the
transpose of all-gather in exactly this sense.

---

## Part 2 · `allReduce_selfAdjoint`

Statement: `inner2 (allReduce x) z = inner2 x (allReduce z)`. Both sides equal
$\sum_c \big(\sum_j x_{jc}\big)\big(\sum_i z_{ic}\big)$: per chunk, the total of `x` times the total of
`z`. To see that, both sides must first become sums over the chunk `c`, and the chunk is the inner sum
on both sides. R4 swaps the left side. A second `rw [Finset.sum_comm]` would find the left side again
and swap it back, so the right side needs R5.

**R5 · `conv_rhs => rw [h]`** changes the **goal**: `conv_rhs` focuses on the right side of the
equation, and the `rw` inside it rewrites there only. Placeholders:
`{ι κ β : Type} [Fintype ι] [Fintype κ] [AddCommMonoid β] (f g : ι → κ → β)`. `conv_lhs` is the same
for the left side.

| Before | After `conv_rhs => rw [Finset.sum_comm]` |
|---|---|
| `⊢ ∑ i, ∑ k, f i k = ∑ i, ∑ k, g i k` | `⊢ ∑ i, ∑ k, f i k = ∑ y, ∑ x, g x y` |

**R6 · `simp only [← Finset.mul_sum, ← Finset.sum_mul]`** changes the **goal**: R3 and R2 right to left.
A factor that does not depend on the summation index moves out of the sum. `simp` rewrites only where
that is so: a factor that does depend on the index stays inside. Placeholders:
`{ι κ : Type} [Fintype ι] [Fintype κ] (a : κ → ℝ) (f : ι → κ → ℝ)`; `a k` is constant for the inner sum
over `i`.

| Before | After |
|---|---|
| `⊢ P (∑ k, ∑ i, a k * f i k)` | `⊢ P (∑ x, a x * ∑ i, f i x)` |
| `⊢ P (∑ k, ∑ i, f i k * a k)` | `⊢ P (∑ x, (∑ i, f i x) * a x)` |

The first row is `simp only [← Finset.mul_sum]`, the second `simp only [← Finset.sum_mul]`. In the
exercise pass both: each side needs a different one.

**W3: swap, then factor.** `∑ i, ∑ j, a i * b j = ∑ j, (∑ i, a i) * b j` sums a table of products
column by column. `rw [Finset.sum_comm]` (R4) makes the column `j` the outer sum:

```lean-goal
⊢ ∑ y, ∑ x, a x * b y = ∑ j, (∑ i, a i) * b j
```

and `simp only [← Finset.sum_mul]` (R6) pulls `b y` out of the inner sum, which closes the goal.

---

## Part 3 · `bcast_adjoint_reduceSum`

Statement: `∑ i, bcast v i ⬝ᵥ w i = v ⬝ᵥ reduceSum w`, for `v : Fin m → ℝ` and one vector `w i` per
node. The left side pairs the broadcast copies with the nodes' vectors, the right side pairs `v` with
their sum. Unfolded, the steps mirror Part 1, with the factor `v _` on the left of the product.

**R7 · `simp only [dotProduct]`** changes the **goal**: `v ⬝ᵥ u` becomes `∑ i, v i * u i`.
Placeholders: `{ι : Type} [Fintype ι] (v u : ι → ℝ)`. Pass it in the same `simp only` list as the
other names to unfold (R1).

| Before | After `simp only [dotProduct]` |
|---|---|
| `⊢ P (v ⬝ᵥ u)` | `⊢ P (∑ i, v i * u i)` |

After R7 and R1, R3 moves `v _` into the sum on the right, and R4 on the left closes the goal.

---

## Traps

- Each `sorry` is the whole proof term, after `:=`. Replace it with `by` and indented tactics. Without
  `by`, Lean reads the tactic as a term: `simp only [inner2, allReduce]` gives "Unknown identifier
  `simp`", and `rw [inner2]` gives "Unknown identifier `rw`".
- `rw [reduceScatter]` on `∑ i, reduceScatter x i * y i` fails with "Failed to rewrite using equation
  theorems for `reduceScatter`": the argument `i` is bound by the `∑`. Use `simp only [reduceScatter]`
  (R1). The same holds for lemmas: `rw [Finset.sum_mul]` on `∑ i, (∑ j, x j i) * y i` gives "Did not
  find an occurrence of the pattern". Use `simp only [Finset.sum_mul]` (R2).
- `simp only [allGather]` alone on `… = inner2 x (allGather y)` fails with "`simp` made no
  progress", and so do `simp only [allReduce]`, `simp only [bcast]` and `simp only [bcast,
  reduceSum]` on their theorems: those names appear without all their arguments until `inner2` or
  `⬝ᵥ` is unfolded. Put every name in one `simp only [inner2, …]` or `simp only [dotProduct, …]` (R1).
- Do not give `Finset.sum_comm` to `simp` or `simp_all`: it swaps back and forth. `simp [inner2,
  reduceScatter, allGather, Finset.sum_mul, Finset.sum_comm]` warns "Possibly looping simp theorem" and
  fails with "maximum recursion depth has been reached". Place each swap with `rw` (R4) or `conv_rhs`
  (R5).
- Two `rw [Finset.sum_comm]` in a row swap the same (left) double sum twice and give the goal back
  as it was. For the right side use `conv_rhs => rw [Finset.sum_comm]` (R5).
- R6 needs a factor that is constant for the sum it leaves. If `simp only [← Finset.mul_sum]` makes no
  progress, the sums are in the wrong order: swap first (R4, R5).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold names under `∑` (all in one list) | `simp only [inner2, allReduce, …]` | R1 |
| `(∑ i, f i) * a → ∑ i, f i * a` | `simp only [Finset.sum_mul]` | R2 |
| `a * ∑ i, f i → ∑ i, a * f i` | `simp only [Finset.mul_sum]` | R3 |
| swap the two sums of the left side | `rw [Finset.sum_comm]` | R4 |
| swap the two sums of the right side | `conv_rhs => rw [Finset.sum_comm]` | R5 |
| pull a constant factor out of a sum | `simp only [← Finset.mul_sum, ← Finset.sum_mul]` | R6 |
| `v ⬝ᵥ u → ∑ i, v i * u i` | `simp only [dotProduct]` | R7 |
| bracket products the same way | `mul_assoc` in the `simp only` list | W2 |
| see the state | infoview | |
