# E152 · A bias-free ReLU layer is positively homogeneous: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033); E074 showed `*ᵥ` on literal matrices. **New here:** the
conventions of the ML topic (topic 17): real vectors are functions `Fin n → ℝ`, weight matrices are
`Matrix (Fin m) (Fin n) ℝ` applied with `*ᵥ`, and `relu t = max t 0` applied coordinatewise. Also new:
scalars `•` on vectors and how to evaluate one coordinate of a scaled vector, and the rewrite
`mul_max_of_nonneg`. The interval-bound, attention and MLP problems of topic 17 reuse all of these.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{ι : Type}` is any type. Every entry here works over `ℝ`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin n → ℝ` | a real vector of length `n`: coordinate `x i` for each index `i : Fin n = {0, …, n - 1}` |
| `Matrix (Fin m) (Fin n) ℝ` | an `m × n` real matrix; `W i j` is the entry in row `i`, column `j` |
| `W *ᵥ x` | the matrix-vector product: `(W *ᵥ x) i = ∑ j, W i j * x j`. Needs `open Matrix` |
| `c • x` | the vector `x` with every coordinate multiplied by the real `c`: `(c • x) i = c • x i` |
| `c • t` with `t : ℝ` | the same as `c * t` (R5) |
| `W *ᵥ c • x` | `W *ᵥ (c • x)`: `*ᵥ` and `•` both group to the right, so Lean drops the brackets |
| `c • W *ᵥ x` | `c • (W *ᵥ x)`, for the same reason |
| `fun i => e` | the vector whose coordinate `i` is `e`; `(fun i => e) i` computes to `e` |
| `max a b` | the larger of `a` and `b` |
| `relu t` | `max t 0`: `t` if `t ≥ 0`, else `0` |
| `reluLayer W x` | the vector `fun i => relu ((W *ᵥ x) i)`: multiply by `W`, then ReLU each coordinate |

---

## Part 1 · `reluLayer_smul`

Statement: for `0 ≤ c`, `reluLayer W (c • x) = c • reluLayer W x`. Scaling the input of a bias-free ReLU
layer by a nonnegative number scales its output by the same number. The matrix part is linear, and ReLU
commutes with nonnegative scaling: `max (c * t) 0 = c * max t 0`. Neither half survives a bias
(`relu (c * t + b) ≠ c * relu (t + b)` in general) or a negative `c`.

### Vectors: one coordinate at a time

**R1 · `funext i`** changes the **goal and the context**. Two functions are equal when they agree at every
argument; a vector `Fin m → ℝ` is a function, so this compares coordinate `i`. Placeholders:
`{m : ℕ} (f g : Fin m → ℝ)`.

| Before | After |
|---|---|
| `⊢ f = g` | `i : Fin m ⊢ f i = g i` |

**R2 · `unfold D₁ D₂`** changes the **goal**: every occurrence of each named definition is replaced by its
body. A body `fun i => …` that is applied to a coordinate is computed at once; where the name is not applied
(as in `c • doubleAll x`), the `fun` stays. Placeholders: `{n : ℕ} (x : Fin n → ℝ) (i : Fin n) (c : ℝ)`,
with the guide's `double t = 2 * t` and `doubleAll x = fun i => double (x i)`.

| Before | After `unfold doubleAll double` |
|---|---|
| `⊢ P (doubleAll x i) (c • doubleAll x)` | `⊢ P (2 * x i) (c • fun i => 2 * x i)` |

### Scalars and matrix-vector products

**R3 · `rw [Matrix.mulVec_smul]`** changes the **goal**. The lemma is `M *ᵥ (b • v) = b • (M *ᵥ v)`: a scalar
inside a matrix-vector product moves out. Placeholders:
`{m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (b : ℝ) (v : Fin n → ℝ)`, `P : (Fin m → ℝ) → Prop`. Lean prints the
two sides without brackets (Reading the goals).

| Before | After |
|---|---|
| `⊢ P (M *ᵥ b • v)` | `⊢ P (b • M *ᵥ v)` |

**R4 · `rw [Pi.smul_apply]`** changes the **goal**. The lemma is `(a • f) i = a • f i`: coordinate `i` of a
scaled vector is the scaled coordinate. If `f` is a `fun`, the result is computed too:
`(c • fun i => e) i` becomes `c • e` (W1). Each `rw` fixes `f` at its first match, so two different scaled
vectors need two `rw [Pi.smul_apply]`. Placeholders: `{ι : Type} (a : ℝ) (f : ι → ℝ) (i : ι)`.

| Before | After |
|---|---|
| `⊢ P ((a • f) i)` | `⊢ P (a • f i)` |

**R5 · `rw [smul_eq_mul]`** changes the **goal**. The lemma is `a • b = a * b` when `a` and `b` are numbers of
the same type. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a • b)` | `⊢ P (a * b)` |

**W1: R1, R2, R4, R5 on the doubling layer** (`doubleAll (c • x) = c • doubleAll x`). After R1 and R2 both
sides hold a scaled vector at coordinate `i`; two `rw [Pi.smul_apply]` and two `rw [smul_eq_mul]` leave an
equation of real numbers, which `ring` closes:

```lean-goal
⊢ doubleAll (c • x) i = (c • doubleAll x) i
⊢ 2 * (c • x) i = (c • fun i => 2 * x i) i
⊢ 2 * (c * x i) = c * (2 * x i)
```

**W2: R3, R4, R5 on one coordinate of `M *ᵥ (c • v)`.** The last `rw` makes both sides identical and closes
the goal:

```lean-goal
⊢ (M *ᵥ c • v) i = c * (M *ᵥ v) i
⊢ (c • M *ᵥ v) i = c * (M *ᵥ v) i
⊢ c • (M *ᵥ v) i = c * (M *ᵥ v) i
```

### `max` and zero

**R6 · `rw [mul_max_of_nonneg _ _ ha]`** changes the **goal**. The lemma is
`mul_max_of_nonneg b c : 0 ≤ a → a * max b c = max (a * b) (a * c)`: a nonnegative factor moves inside a
`max`. Its explicit arguments are `b`, `c` and the proof of `0 ≤ a`, so pass the proof as the third: `_ _ ha`.
Placeholders: `(a b c : ℝ) (ha : 0 ≤ a)`.

| Before | After |
|---|---|
| `ha : 0 ≤ a ⊢ P (a * max b c)` | `⊢ P (max (a * b) (a * c))` |

**R7 · `rw [mul_zero]`** changes the **goal**. The lemma is `a * 0 = 0`. After rewriting, `rw` tries `rfl`, so
when both sides become identical the goal is closed. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a * 0)` | `⊢ P 0` |

**W3: R6 on `c * max t 1 = max (c * t) c`**, then `rw [mul_one]` (`a * 1 = a`, the same shape as R7) closes it:

```lean-goal
⊢ max (c * t) (c * 1) = max (c * t) c
```

---

## Traps

- **`simp [reluLayer]` makes no progress on the vector equation.** The body of `reluLayer` is `fun i => …`,
  and `simp` unfolds it only when it is applied to a coordinate. Use R1 first, or `unfold` (R2), which works
  either way.
- **`rw [mul_max_of_nonneg]` without `hc`** still rewrites, but adds a second goal `0 ≤ c` (`case ha`)
  to prove afterwards. Write `rw [mul_max_of_nonneg _ _ hc]`.
- **R6 rewrites the right side.** The left side is already `max (c * t) 0`; the right side `c * max t 0`
  becomes `max (c * t) (c * 0)`, and R7 finishes.
- **`hc` is needed.** With `c = -1` and a coordinate `t = 1`, the left side has `relu (-1) = 0` and the right side
  `-1 * relu 1 = -1`.
- **Without `open Matrix`, `*ᵥ` does not parse** ("elaboration function for `Mathlib.Tactic.subscriptTerm` has
  not been implemented"). The long form `W.mulVec x` always works.
- `simp`, `simp_all`, `aesop`, `grind` and `exact?` do not close the theorem, before or after R1: they do not
  move `c` into the `max` by themselves. Give `simp` the lemmas, or use the `rw` chain.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| vector equation → one coordinate | `funext i` | R1 |
| open the definitions | `unfold reluLayer relu` | R2 |
| `M *ᵥ (b • v)` → `b • (M *ᵥ v)` | `rw [Matrix.mulVec_smul]` | R3 |
| `(a • f) i` → `a • f i` | `rw [Pi.smul_apply]` (once per scaled vector) | R4 |
| `a • b` → `a * b` on numbers | `rw [smul_eq_mul]` | R5 |
| `a * max b c` → `max (a * b) (a * c)` for `0 ≤ a` | `rw [mul_max_of_nonneg _ _ ha]` | R6 |
| `a * 0` → `0` | `rw [mul_zero]` | R7 |
| a ring identity of real numbers | `ring` | W1 |
| see the state | infoview | |
