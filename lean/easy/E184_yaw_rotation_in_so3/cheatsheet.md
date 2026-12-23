# E184 · A yaw rotation lies in SO(3): cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's real 3×3 matrices, the rotation
group SO(3) as `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, and determinants.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[AddCommMonoid α]`
  is a requirement on `α` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Matrix (Fin 3) (Fin 3) ℝ` | 3×3 matrices with real entries. Rows and columns are indexed by `Fin 3 = {0, 1, 2}` (x, y, z) |
| `!![a, b; c, d]` | the matrix with rows `a b` and `c d`; a 3×3 literal has three rows of three |
| `M i j` | the entry in row `i`, column `j`, counted from 0 |
| `Mᵀ` | the transpose: `Mᵀ i j = M j i`. Typed `\^T`; needs `open Matrix` |
| `1` between matrices | the identity matrix |
| `M.det` | the determinant of `M`, a real number |
| `orthogonalGroup (Fin 3) ℝ` | O(3), the matrices with `Aᵀ * A = 1`: rotations and mirror images |
| `specialOrthogonalGroup (Fin 3) ℝ` | SO(3), the matrices of O(3) with `A.det = 1`: rotations only |
| `(fun i => i) ⟨0, ⋯⟩` | the index `0`, printed this way after `fin_cases` |
| `case refine_1.«0».«1»` | the goal for entry (0, 1) of the first `refine` goal |

---

## Part 1 · `Rz_mem_SO3`

Statement: for every angle `θ`, `Rz θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ`. Route: membership → two
equations (R1, R2). The matrix equation is checked entry by entry (R3–R10); the determinant is expanded (R11).
Both end in $\cos^2\theta + \sin^2\theta = 1$ (R12).

### Membership → equations

**R1 · `rw [Matrix.mem_specialOrthogonalGroup_iff]`** changes the **goal**: membership in SO(3) becomes a
conjunction. Split it with `refine ⟨?_, ?_⟩`. Placeholders: `(A : Matrix (Fin 3) (Fin 3) ℝ)`.

| Before | After |
|---|---|
| `⊢ A ∈ specialOrthogonalGroup (Fin 3) ℝ` | `⊢ A ∈ orthogonalGroup (Fin 3) ℝ ∧ A.det = 1` |

**R2 · `rw [Matrix.mem_orthogonalGroup_iff']`** changes the **goal**: membership in O(3) becomes an equation.
The version without the prime gives `A * Aᵀ = 1`, which works equally well for square matrices.
Placeholders: `(A : Matrix (Fin 3) (Fin 3) ℝ)`.

| Before | After |
|---|---|
| `⊢ A ∈ orthogonalGroup (Fin 3) ℝ` | `⊢ Aᵀ * A = 1` |

### Matrix equation → entries

**R3 · `ext i j`** changes the **goal and the context**. It uses `Matrix.ext`, which says two matrices are
equal when every entry is. Placeholders: `{α : Type} (M N : Matrix (Fin 3) (Fin 3) α)`.

| Before | After |
|---|---|
| `⊢ M = N` | `i j : Fin 3 ⊢ M i j = N i j` |

**R4 · `fin_cases i`** changes the **goal list and the context**. `i` leaves the context, and there is one goal
for each value `0, 1, 2`. Placeholders: `(P : Fin 3 → Prop)`. Use `fin_cases i <;> fin_cases j` to get all nine
entries.

| Before | After |
|---|---|
| `i : Fin 3 ⊢ P i` | `⊢ P ((fun i => i) ⟨0, ⋯⟩)`, `⊢ P ((fun i => i) ⟨1, ⋯⟩)`, `⊢ P ((fun i => i) ⟨2, ⋯⟩)` |

### Evaluating an entry

One `simp` does R5–R10. Name your definition, R6 and R7 in its list:
`simp [D, Matrix.mul_apply, Fin.sum_univ_three]`. It applies R8, R9 and R10 without being told.

**R5 · `simp only [D]`** changes the **goal**: it replaces a defined name, applied to its argument, by its body.
Placeholders: `D` defined by `def D (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![a, 0, 0; 0, 1, 0; 0, 0, 1]`, and
`(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (D a)` | `⊢ P !![a, 0, 0; 0, 1, 0; 0, 0, 1]` |

**R6 · `Matrix.mul_apply`** changes the **goal**: an entry of a product becomes a sum over the middle index,
$(MN)_{ik} = \sum_j M_{ij} N_{jk}$. Placeholders: `{α : Type} [Mul α] [AddCommMonoid α]` (α has `*` and a
commutative `+` with `0`, as `ℝ` does), `(M N : Matrix (Fin 3) (Fin 3) α) (i k : Fin 3)`.

| Before | After |
|---|---|
| `⊢ P ((M * N) i k)` | `⊢ P (∑ j, M i j * N j k)` |

**R7 · `Fin.sum_univ_three`** changes the **goal**: a sum over `Fin 3` becomes three terms. Placeholders:
`{β : Type} [AddCommMonoid β] (f : Fin 3 → β)` (`ℝ` qualifies as β).

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1 + f 2)` |

**R8 · `Matrix.transpose_apply`** changes the **goal**: an entry of `Mᵀ` becomes the entry of `M` with row and
column swapped. Placeholders: `{α : Type} (M : Matrix (Fin 3) (Fin 3) α) (i j : Fin 3)`.

| Before | After |
|---|---|
| `⊢ P (Mᵀ i j)` | `⊢ P (M j i)` |

**R9 · entry of a literal, by `simp`** changes the **goal**. `simp` uses `Matrix.of_apply` and
`Matrix.cons_val_…` for this. Placeholders: `{α : Type} (a b c d e f g h' k : α)`.

| Before | After |
|---|---|
| `⊢ P (!![a, b, c; d, e, f; g, h', k] 1 2)` | `⊢ P f` |

**R10 · `Matrix.one_apply_eq`, `Matrix.one_apply_ne`** change the **goal**: entries of the identity matrix `1`
become `1` on the diagonal and `0` elsewhere. `simp` applies both. Placeholders:
`(1 : Matrix (Fin 3) (Fin 3) ℝ)`.

| Before | After |
|---|---|
| `⊢ P (1 2 2) ∧ P (1 0 2)` | `⊢ P 1 ∧ P 0` |

### Determinant and trigonometry

**R11 · `Matrix.det_fin_three`** changes the **goal**: a 3×3 determinant becomes six signed products of
entries. Placeholders: `(A : Matrix (Fin 3) (Fin 3) ℝ)`. For a concrete matrix, `simp [D, Matrix.det_fin_three]`
expands it and evaluates the entries (R5, R9) in one call. Before and after `rw [Matrix.det_fin_three]`:

```lean-goal
⊢ P A.det
⊢ P (A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0)
```

**R12 · `linarith [Real.sin_sq_add_cos_sq x]`** **closes** a goal that follows from the listed fact by linear
arithmetic. The lemma is `Real.sin x ^ 2 + Real.cos x ^ 2 = 1`. `linarith` multiplies out both sides first, so
it matches `s * s` with `s ^ 2` and `s * c` with `c * s`. Placeholders: `(x : ℝ)`.

| Before | After |
|---|---|
| `⊢ 1 - Real.sin x * Real.sin x = Real.cos x * Real.cos x` | no goals |

### Worked combinations (W1–W2, on matrices that are not the exercise's)

**W1: one entry of `Aᵀ * A`, one step at a time.** `A = !![1, 2, 0; 0, 1, 0; 0, 0, 1]`. Steps: R6, R7, R8, then
`simp [A]` (R5, R9) closes the last line:

```lean-goal
⊢ (Aᵀ * A) 0 1 = 2
⊢ ∑ j, Aᵀ 0 j * A j 1 = 2
⊢ Aᵀ 0 0 * A 0 1 + Aᵀ 0 1 * A 1 1 + Aᵀ 0 2 * A 2 1 = 2
⊢ A 0 0 * A 0 1 + A 1 0 * A 1 1 + A 2 0 * A 2 1 = 2
```

**W2: orthogonal is not enough.** `F = !![1, 0, 0; 0, 1, 0; 0, 0, -1]` is the mirror that flips z. It satisfies
`Fᵀ * F = 1` (R2–R10; `simp` closes all nine entries), but `F.det = -1` (R11). So `F` is in O(3) and not in
SO(3).

---

## Traps

- Membership in SO(3) is a conjunction. `rw [Matrix.mem_orthogonalGroup_iff']` straight on it fails with "Did
  not find an occurrence of the pattern"; use R1 first.
- `refine ⟨?_, ?_⟩` without R1 is accepted, but the first goal then reads `Rz θ ∈ ↑(unitaryGroup (Fin 3) ℝ)`,
  and R2 does not find its pattern there.
- `Matrix.specialOrthogonalGroup` is a *submonoid* of the matrices (a subset closed under `*` that contains
  `1`), not a type of matrices: you prove `A ∈ …`. An element of SO(3) as an object of its own is a pair of a
  matrix and this membership proof.
- `simp [D]` without `Matrix.mul_apply` stops at an unevaluated product of matrix literals. Without
  `Matrix.det_fin_three` it stops at `!![…].det`.
- After `simp`, neither `ring` nor `simp [Real.sin_sq_add_cos_sq θ]` finishes. `ring` does not know the
  trigonometric fact, and `simp` does not see `s * s` as `s ^ 2`. `linarith` with the fact does both (R12).
- `t1 ; t2` runs `t2` on the first goal only. After `fin_cases`, use `<;>` or `all_goals`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| SO(3) membership → O(3) and `det = 1` | `rw [Matrix.mem_specialOrthogonalGroup_iff]` | R1 |
| split `A ∧ B` | `refine ⟨?_, ?_⟩` | TACTIC_STATES |
| O(3) membership → `Aᵀ * A = 1` | `rw [Matrix.mem_orthogonalGroup_iff']` | R2 |
| matrix equation → 9 entries | `ext i j; fin_cases i <;> fin_cases j` | R3, R4 |
| evaluate entries of a product | `simp [D, Matrix.mul_apply, Fin.sum_univ_three]` | R5–R10 |
| evaluate a 3×3 determinant | `simp [D, Matrix.det_fin_three]` | R5, R9, R11 |
| finish with `sin² + cos² = 1` | `linarith [Real.sin_sq_add_cos_sq x]` | R12 |
| the same on every goal left | `all_goals linarith [Real.sin_sq_add_cos_sq x]` | R12 |
