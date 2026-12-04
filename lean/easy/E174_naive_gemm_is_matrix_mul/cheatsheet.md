# E174 · The naive GEMM kernel is matrix multiplication: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `rw` and the `∑` notation. **New here:** Mathlib's
`Matrix` type with arbitrary sizes, `Matrix.of`, the matrix product `*` and its entry lemma
`Matrix.mul_apply`, and the way every kernel of this topic is modelled: a function for **one thread**
(`kernel A B row col`, the value thread (row, col) computes) and a **launch** (`naive A B`, the matrix
whose entry (row, col) that thread stores). `A * B` is the reference every GEMM problem of the topic
compares against.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. `[Mul α] [AddCommMonoid α]` asks
  that `α` have a `*` and a commutative `+` with `0`; `ℤ`, `ℚ`, `ℝ` and `ℂ` qualify.
- The guide's kernels (`dbl`, `sqThread`, `addThread`/`addK`) play the role of `kernel`/`naive`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Matrix (Fin m) (Fin k) ℤ` | m × k integer matrices: a function from a row index `Fin m = {0, …, m-1}` and a column index `Fin k` to `ℤ` |
| `A i p` | the entry in row `i`, column `p` (CUDA's `A[i * K + p]` in row-major storage) |
| `of fun row col => e` | `Matrix.of`: the matrix whose entry (row, col) is `e` |
| `M * N` | Mathlib's matrix product; `M : Matrix (Fin m) (Fin l) α`, `N : Matrix (Fin l) (Fin n) α` |
| `(M * N) i k` | entry (i, k) of the product |
| `∑ p, f p` | the sum of `f p` over every `p : Fin k`, i.e. p = 0, …, k - 1 (the K loop) |
| `kernel A B i j` | the value thread (i, j) computes |
| `i : Fin m`, `j : Fin n` | the row and column indices `ext i j` introduced |

---

## Part 1 · `naive_eq_mul`

Statement: `naive A B = A * B` for all sizes m, n, k. Both sides are m × n matrices. The proof compares
one entry (i, j): on the left it is what thread (i, j) computed, on the right it is the product's entry.
Both turn into the same sum `∑ p, A i p * B p j`.

**R1 · `ext i j`** changes the **goal and the context**. It uses `Matrix.ext`: two matrices are equal when
every entry is. Placeholders: `{α : Type} {m n : ℕ} (M N : Matrix (Fin m) (Fin n) α)`.

| Before | After |
|---|---|
| `⊢ M = N` | `i : Fin m, j : Fin n ⊢ M i j = N i j` |

**R2 · `rw [D]`** changes the **goal**: a defined name, applied to all its arguments, is replaced by its
body. It works on the launch `naive A B` (a matrix) and on the thread `kernel A B i j` (a number) alike.
Placeholders: `{m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n)`, with the guide's
`dbl A = Matrix.of fun i j => 2 * A i j` and `sqThread A i j = A i j * A i j`.

| Before | After |
|---|---|
| `⊢ P (dbl A)` | `⊢ P (of fun i j => 2 * A i j)` |
| `⊢ P (sqThread A i j)` | `⊢ P (A i j * A i j)` |

**R3 · `rw [Matrix.of_apply]`** changes the **goal**. The lemma is `Matrix.of_apply : of f i j = f i j`.
When `f` is a `fun`, the rewrite also substitutes `i` and `j` into it. Placeholders:
`{α : Type} {m n : ℕ} (g : Fin n → Fin m → α) (i : Fin m) (j : Fin n)`.

| Before | After |
|---|---|
| `⊢ P (of (fun r c => g c r) i j)` | `⊢ P (g j i)` |

**R4 · `rw [Matrix.mul_apply]`** changes the **goal**: an entry of a product becomes a sum over the inner
index, $(MN)_{ik} = \sum_j M_{ij} N_{jk}$. The lemma is `Matrix.mul_apply : (M * N) i k = ∑ j, M i j * N j k`.
Placeholders: `{α : Type} [Mul α] [AddCommMonoid α] {m l n : ℕ} (M : Matrix (Fin m) (Fin l) α)
(N : Matrix (Fin l) (Fin n) α) (i : Fin m) (k : Fin n)`. If both sides of the goal are then the same,
`rw` closes it by itself (it tries `rfl`); the name of the bound index (`j`, `p`, `x`) does not matter.

| Before | After |
|---|---|
| `⊢ P ((M * N) i k)` | `⊢ P (∑ j, M i j * N j k)` |

**W1 · the elementwise-add kernel computes `A + B`** (guide W1). It has the same two levels: a thread
`addThread A B i j = A i j + B i j` and a launch `addK A B = of fun i j => addThread A B i j`. The steps are
R1, R2, R3, R2, then `rw [Matrix.add_apply]` (`(A + B) i j = A i j + B i j`), which closes the goal:

```lean-goal
⊢ addK A B = A + B
⊢ addK A B i j = (A + B) i j
⊢ of (fun i j => addThread A B i j) i j = (A + B) i j
⊢ addThread A B i j = (A + B) i j
⊢ A i j + B i j = (A + B) i j
```

**W2 · a product with inner dimension 2** (guide W2): R4, then `rw [Fin.sum_univ_two]`
(`∑ j : Fin 2, f j = f 0 + f 1`) closes it.

| Before | After `rw [Matrix.mul_apply]` |
|---|---|
| `⊢ (M * N) i k = M i 0 * N 0 k + M i 1 * N 1 k` | `⊢ ∑ j, M i j * N j k = M i 0 * N 0 k + M i 1 * N 1 k` |

**Why `rfl` also proves the exercise.** Mathlib defines entry (i, k) of `M * N` as the dot product of row
`i` of `M` and column `k` of `N`, and the dot product as `∑ j, M i j * N j k`. Unfolding `naive`, `kernel`
and the product therefore gives the same term on both sides, which `rfl` checks. The `rw` chain does the
same unfolding one visible step at a time, and it is the chain that survives when a kernel reorganises
the sum (tiles, split-K) and the two sides stop being equal by unfolding alone.

---

## Traps

- On the whole equation `naive A B = A * B`, `simp` makes no progress, `simp [naive, kernel]` only
  unfolds the left side and stops at a matrix equation, and `grind [naive, kernel]` fails. Go to entries
  with `ext i j` first.
- After `ext i j`, `simp [naive, kernel]` stops at `∑ p, A i p * B p j = (A * B) i j`: `simp` does not
  expand a product's entry on its own. Name the lemma: `simp [naive, kernel, Matrix.mul_apply]` works.
- `rw [kernel]` before `rw [Matrix.of_apply]` fails: `kernel A B i j` appears only after the entry of
  `of (fun row col => …)` has been read.
- `rw [Matrix.mul_apply]` needs an entry `(M * N) i k`. On the matrix equation itself it fails: use R1 first.
- The sum is over `ℤ`, so the order in which the K loop adds its terms cannot change the result. This is
  the reason the topic never uses floats in equality theorems (one later trap problem shows a reordered
  float sum that differs).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| matrix equation → entry (i, j) | `ext i j` | R1 |
| unfold a launch or a thread | `rw [naive]`, `rw [kernel]` | R2 |
| entry of `Matrix.of f` | `rw [Matrix.of_apply]` | R3 |
| entry of a product → sum | `rw [Matrix.mul_apply]` | R4 |
| entry of a sum of matrices | `rw [Matrix.add_apply]` | W1 |
| sum over `Fin 2` → two terms | `rw [Fin.sum_univ_two]` | W2 |
| several rewrites in one step | `rw [l₁, l₂, l₃]` | TACTIC_STATES |
| see the state | infoview | |
