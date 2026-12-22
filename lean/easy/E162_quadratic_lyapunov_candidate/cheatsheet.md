# E162 · A quadratic Lyapunov candidate: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's matrices and vectors over `ℝ`, and
the quadratic form `x ⬝ᵥ (P *ᵥ x)`, which is how this topic writes $x^\top P x$.

## How to read an entry

Each entry is one tactic or one lemma used with `simp`. It says what changes (here always the **goal**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `C` is "the rest of your goal" (`C : α → Prop`). The step changes only the part inside `C (…)`, wherever it
  sits in a larger goal. (Other cheatsheets call it `P`; here `P` is the exercise's matrix.)
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[AddCommMonoid α]`
  is a requirement on `α` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin 2 → ℝ` | a vector with two real entries, `x 0` and `x 1`: the state of the plant |
| `Matrix (Fin 2) (Fin 2) ℝ` | 2×2 matrices with real entries, rows and columns counted from 0 |
| `!![a, b; c, d]` | the matrix with rows `a b` and `c d` |
| `M *ᵥ v` | `Matrix.mulVec M v`, matrix times column vector. Typed `*\_v`; needs `open Matrix` |
| `v ⬝ᵥ w` | `dotProduct v w`, the sum of `v i * w i`. Lean prints `x ⬝ᵥ (P *ᵥ x)` as `x ⬝ᵥ P *ᵥ x` |
| `fun j => M i j` | row `i` of `M`, as a vector |
| `∑ x_1, x x_1 * …` | a sum over an index that Lean named `x_1`; `x x_1` is entry `x_1` of the vector `x` |
| `vecHead x`, `vecHead (vecTail x)` | `x 0` and `x 1` in disguise (W2) |

---

## Part 1 · `V_eq`

Statement: for every state `x`, `V x = 2 * x 0 ^ 2 + 2 * x 0 * x 1 + 3 * x 1 ^ 2`. The diagonal of `P` gives
the squares, and the two off-diagonal `1`s add up to the cross term `2 * x 0 * x 1`. Route: names and notation
→ sums (R1–R3) → explicit terms (R4, R5) → algebra (R6).

### From names and notation to a sum

**R1 · `simp only [f]`** changes the **goal**: it replaces a defined function, applied to its argument, by its
body. A defined constant such as a named matrix unfolds the same way. Placeholders: `f` defined by
`def f (x : Fin 2 → ℝ) : ℝ := x ⬝ᵥ x`, and `(x : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ C (f x)` | `⊢ C (x ⬝ᵥ x)` |

**R2 · `simp only [dotProduct]`** changes the **goal**: it unfolds the definition, $v \cdot w = \sum_i v_i w_i$.
Placeholders: `{α : Type} [Mul α] [AddCommMonoid α]` (α has `*` and a commutative `+` with `0`; `ℝ`
qualifies), `(v w : Fin 2 → α)`.

| Before | After |
|---|---|
| `⊢ C (v ⬝ᵥ w)` | `⊢ C (∑ i, v i * w i)` |

**R3 · `simp only [Matrix.mulVec]`** changes the **goal**: entry `i` of `M *ᵥ v` is the dot product of row `i`
of `M` with `v`. It needs an index: it does nothing to a bare `M *ᵥ v`, so R2 has to come first. Placeholders:
`{α : Type} [NonUnitalNonAssocSemiring α]` (α has `+` and `*` with `0`, `*` distributing over `+`; `ℝ`
qualifies), `(M : Matrix (Fin 2) (Fin 2) α) (v : Fin 2 → α) (i : Fin 2)`.

| Before | After |
|---|---|
| `⊢ C ((M *ᵥ v) i)` | `⊢ C ((fun j => M i j) ⬝ᵥ v)` |

**R4 · `simp only [Fin.sum_univ_two]`** changes the **goal**. The lemma is `∑ i, g i = g 0 + g 1`: a sum over
`Fin 2` written out as two terms. Placeholders: `{β : Type} [AddCommMonoid β] (g : Fin 2 → β)`.

| Before | After |
|---|---|
| `⊢ C (∑ i, g i)` | `⊢ C (g 0 + g 1)` |

### Evaluating

**R5 · entry of a literal, by `simp`** changes the **goal**. `simp` uses `Matrix.of_apply` and
`Matrix.cons_val_…` for this without being told. Placeholders: `{α : Type} (a b c d : α)`.

| Before | After |
|---|---|
| `⊢ C (!![a, b; c, d] 1 0)` | `⊢ C c` |

**R6 · `ring`** **closes** an equation between polynomials that holds by multiplying out and collecting terms.
It treats anything else, such as `x 0`, as an unknown, and it does not unfold your definitions.
Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ a * (a + b) + b * (a + b) = (a + b) ^ 2` | no goals |

### Worked combinations (W1–W2, on a matrix that is not the exercise's)

**W1: a quadratic form, one step at a time.** `K = !![0, 1; -1, 0]`, and the claim is `x ⬝ᵥ (K *ᵥ x) = 0`.
Steps: R2, R3, R2 again for the inner product, R4, then `simp [K]` (R1, R5), and `ring` (R6) closes the last
line:

```lean-goal
⊢ x ⬝ᵥ K *ᵥ x = 0
⊢ ∑ i, x i * (K *ᵥ x) i = 0
⊢ ∑ x_1, x x_1 * (fun j => K x_1 j) ⬝ᵥ x = 0
⊢ ∑ x_1, x x_1 * ∑ x_2, K x_1 x_2 * x x_2 = 0
⊢ x 0 * (K 0 0 * x 0 + K 0 1 * x 1) + x 1 * (K 1 0 * x 0 + K 1 1 * x 1) = 0
⊢ x 0 * x 1 + -(x 1 * x 0) = 0
```

One call, `simp [K, dotProduct, Matrix.mulVec, Fin.sum_univ_two]`, goes from the first line to the last.
`K` is antisymmetric and its form vanishes: only the symmetric part of a matrix counts in `x ⬝ᵥ (M *ᵥ x)`.
That is why a Lyapunov matrix is taken symmetric.

**W2: `simp` without `dotProduct`.** `simp [K]` alone takes another route and stops at

```lean-goal
⊢ vecHead x * vecHead (vecTail x) + -(vecHead (vecTail x) * vecHead x) = 0
```

`simp [vecHead, vecTail]` turns this back into `x 0` and `x 1`.

---

## Traps

- `ring` alone fails: `V x` is an unknown to it until you unfold `V` (R1).
- Leaving `dotProduct` out of the `simp` list gives `vecHead` and `vecTail` instead of `x 0` and `x 1`, and
  `ring` cannot match them with the right-hand side (W2).
- `simp only [Matrix.mulVec]` on `x ⬝ᵥ (M *ᵥ x)` fails with "`simp` made no progress": there is no index yet.
  Use R2 first, or give `simp` all the names at once.
- `*ᵥ` and `⬝ᵥ` are not `*`. `M * x` does not type-check for a vector `x`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a named function or matrix | `simp only [f]` | R1 |
| `v ⬝ᵥ w` → sum | `simp only [dotProduct]` | R2 |
| entry of `M *ᵥ v` → row times vector | `simp only [Matrix.mulVec]` | R3 |
| sum over `Fin 2` → two terms | `simp only [Fin.sum_univ_two]` | R4 |
| entry of `!![a, b; c, d]` | `simp` | R5 |
| all of the above for `x ⬝ᵥ (K *ᵥ x)` | `simp [K, dotProduct, Matrix.mulVec, Fin.sum_univ_two]` | R1–R5, W1 |
| polynomial identity | `ring` | R6 |
| `vecHead`, `vecTail` in the goal | `simp [vecHead, vecTail]` | W2 |
