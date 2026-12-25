# M371 · Unit quaternions: rotation matrix, composition, kernel {1, -1}: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's quaternions `ℍ[ℝ]` and their four
coordinates, `normSq`, how to prove that a matrix is in SO(3), and `nlinarith`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders.
- With `open Matrix Quaternion` (the exercise has it) you can drop the prefixes: `normSq_def'` is
  `Quaternion.normSq_def'`, `one_apply_eq` is `Matrix.one_apply_eq`.

## Reading the goals

| You see | It means |
|---|---|
| `ℍ[ℝ]`, or just `ℍ` | the quaternions with real coordinates |
| `q.re`, `q.imI`, `q.imJ`, `q.imK` | the coordinates `a`, `b`, `c`, `d` of `q = a + b·i + c·j + d·k` |
| `normSq q` | `a² + b² + c² + d²`, a real number (the squared length of `q`) |
| `QuaternionAlgebra.re 1` | the `re` coordinate of the quaternion `1`, which is the number 1 |
| `QuaternionAlgebra.imI 1`, also `imJ`, `imK` | the imaginary coordinates of the quaternion `1`, all 0 |
| `(-1).re`; `(-1).imI`, `(-1).imJ`, `(-1).imK` | the coordinates of the quaternion `-1`: -1, then 0, 0, 0 |
| `!![a, b; c, d]` | the matrix with rows `a b` and `c d` |
| `M i j` | the entry in row `i`, column `j`, counted from 0 |
| `Mᵀ`, `M.det` | the transpose and the determinant |
| `r • M` | the number `r` times every entry of `M` |
| `orthogonalGroup (Fin 3) ℝ` | O(3): the real 3×3 matrices `M` with `Mᵀ * M = 1` |
| `specialOrthogonalGroup (Fin 3) ℝ` | SO(3): the matrices in O(3) with `M.det = 1` (rotations) |
| `(fun i => i) ⟨0, ⋯⟩` | the index `0`, printed this way after `fin_cases` |
| `case «0».«1»` | the goal for entry (0, 1) |

---

## Part 1 · `qmat_mem_SO3`

Statement: if `normSq q = 1`, then `qmat q` is in SO(3). `ring` cannot use `normSq q = 1`, so first prove what
holds for every `q`: the product `(qmat q)ᵀ * qmat q` is `normSq q ^ 2 • 1`, and the determinant is
`normSq q ^ 3`. Then the hypothesis is one `rw`.

### Facts and coordinates

**R1 · `have h : T := proof`** changes the **context**: it adds `h`. The goal stays the same. Placeholders:
`(T G : Prop)`. If you write it as `have h : T := by …`, indent the proof lines further than `have`.

| Before | After |
|---|---|
| `⊢ G` | `h : T ⊢ G` |

**R2 · `rw [normSq_def']`** changes the **goal**: `normSq x` becomes the sum of the four squared coordinates.
Write `rw [normSq_def'] at h` to change a hypothesis `h` instead. Placeholders: `(x : ℍ[ℝ])`.

| Before | After |
|---|---|
| `⊢ P (normSq x)` | `⊢ P (x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2)` |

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

Give `simp` the names it does not know: your definition (R5), R7 and R8. It applies R6 and R9 by itself, and it
reads the entries of a literal `!![…]`. So the call is `simp [D, Matrix.mul_apply, Fin.sum_univ_three]`.

**R5 · `simp only [D]`** changes the **goal**: it replaces a defined name by its body. `simp [D]` does the same
and then simplifies. Placeholders: `def D (x : ℝ) := !![x, 2, 3; 4, x, 6; 7, 8, x]`.

| Before | After |
|---|---|
| `⊢ P (D x)` | `⊢ P !![x, 2, 3; 4, x, 6; 7, 8, x]` |

**R6 · `Matrix.transpose_apply`** changes the **goal**: entry `(i, j)` of `Mᵀ` is entry `(j, i)` of `M`.
Placeholders for R6–R9: `(M N : Matrix (Fin 3) (Fin 3) ℝ) (i j k : Fin 3) (f : Fin 3 → ℝ) (r : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (Mᵀ i j)` | `⊢ P (M j i)` |

**R7 · `Matrix.mul_apply`** changes the **goal**: an entry of a product becomes a sum over the middle index.

| Before | After |
|---|---|
| `⊢ P ((M * N) i k)` | `⊢ P (∑ j, M i j * N j k)` |

**R8 · `Fin.sum_univ_three`** changes the **goal**: a sum over `Fin 3` becomes three terms.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1 + f 2)` |

**R9 · `Matrix.smul_apply`, then `smul_eq_mul`** changes the **goal**: the entry of a scaled matrix becomes a
product of numbers.

| Before | After `rw [Matrix.smul_apply]` | After `rw [smul_eq_mul]` |
|---|---|---|
| `⊢ P ((r • M) i j)` | `⊢ P (r • M i j)` | `⊢ P (r * M i j)` |

**R10 · `ring`** **closes** an equation that holds in every commutative ring, whatever the unknowns are. It
does not use hypotheses, so it cannot prove an equation that needs `normSq q = 1`. Placeholders: `(x y : ℝ)`,
with the goal

```lean-goal
⊢ (x + y) * (x - y) + y * y = x ^ 2
```

**R11 · `Matrix.det_fin_three`** changes the **goal**: a 3×3 determinant becomes six products of entries.
Use it inside `simp [D, Matrix.det_fin_three]`, so the entries are evaluated too. Placeholders:
`(M : Matrix (Fin 3) (Fin 3) ℝ)`.

| Before | After |
|---|---|
| `⊢ P M.det` | `⊢ P (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0)` |

### Membership in SO(3)

**R12 · `rw [mem_specialOrthogonalGroup_iff]`** changes the **goal**: membership in SO(3) becomes membership in
O(3) and `det = 1`. Placeholders for R12, R13: `(M : Matrix (Fin 3) (Fin 3) ℝ) (Q : Prop)`.

| Before | After |
|---|---|
| `⊢ M ∈ specialOrthogonalGroup (Fin 3) ℝ` | `⊢ M ∈ orthogonalGroup (Fin 3) ℝ ∧ M.det = 1` |

**R13 · `rw [mem_orthogonalGroup_iff']`** changes the **goal**: membership in O(3) becomes an equation.

| Before | After |
|---|---|
| `⊢ M ∈ orthogonalGroup (Fin 3) ℝ ∧ Q` | `⊢ Mᵀ * M = 1 ∧ Q` |

**R14 · `rw [one_pow]`** changes the **goal**: a power of 1 is 1. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (1 ^ n)` | `⊢ P 1` |

**R15 · `rw [one_smul]`** changes the **goal**: scaling by the number 1 does nothing. Placeholders:
`(M : Matrix (Fin 3) (Fin 3) ℝ)`.

| Before | After |
|---|---|
| `⊢ P (1 • M)` | `⊢ P M` |

**W1: the identity.** `N a b = !![a, -b; b, a]` rotates and scales the plane. `(N a b)ᵀ * N a b` is
`(a ^ 2 + b ^ 2) • 1` for any `a` and `b`. After R3 and R4, `simp [N, Matrix.mul_apply, Fin.sum_univ_two]` leaves
one identity per entry, and `ring` closes all four:

```lean-goal
⊢ a * a + b * b = a ^ 2 + b ^ 2
⊢ -(a * b) + b * a = 0
⊢ -(b * a) + a * b = 0
⊢ b * b + a * a = a ^ 2 + b ^ 2
```

**W2: the hypothesis.** With that identity as `h` and `hab : a ^ 2 + b ^ 2 = 1`, membership in the 2×2
orthogonal matrices is R13, `rw [h]`, `rw [hab]`, R15:

```lean-goal
⊢ (N a b)ᵀ * N a b = 1
⊢ (a ^ 2 + b ^ 2) • 1 = 1
⊢ 1 • 1 = 1
```

---

## Part 2 · `qmat_mul`

Statement: `qmat (p * q) = qmat p * qmat q`. Multiplying quaternions composes the rotations. It holds for all
quaternions, so there is no hypothesis to use: go to entries (R3, R4), evaluate (R5, R7, R8), finish with R10.
One entry is new, and `simp` applies it by itself.

**R16 · `rw [re_mul]`** changes the **goal**: the `re` coordinate of a product in terms of the coordinates of
the factors. `imI_mul`, `imJ_mul` and `imK_mul` do the other three. Placeholders: `(x y : ℍ[ℝ])`.

| Before | After |
|---|---|
| `⊢ P (x * y).re` | `⊢ P (x.re * y.re - x.imI * y.imI - x.imJ * y.imJ - x.imK * y.imK)` |

---

## Part 3 · `qmat_double_cover`

Statement: `qmat (-q) = qmat q`, and if `normSq q = 1` and `qmat q = 1`, then `q = 1` or `q = -1`. The first
half is R5 and R17. For the second half, turn the matrix equation back into equations between numbers
(R1, R2, R18, R19), then solve them. (`normSq q = 1` already follows from `qmat q = 1`, through the determinant.
It is a hypothesis because it shortens the proof.)

**R17 · `rw [imI_neg, imJ_neg]`, then `rw [neg_mul_neg]`** changes the **goal**: a coordinate of `-x` is minus
the coordinate of `x`, and two minus signs cancel. `re_neg` and `imK_neg` do the other two coordinates; for
squares the lemma is `neg_sq`. `simp` applies all of them by itself. Placeholders: `(x : ℍ[ℝ])`.

| Before | After `rw [imI_neg, imJ_neg]` | After `rw [neg_mul_neg]` |
|---|---|---|
| `⊢ P ((-x).imI * (-x).imJ)` | `⊢ P (-x.imI * -x.imJ)` | `⊢ P (x.imI * x.imJ)` |

### From a matrix equation back to numbers

**R18 · `rw [one_apply_eq]`** changes the **goal**: a diagonal entry of the identity matrix is `1`.
Placeholders: `(i : Fin 3)`.

| Before | After |
|---|---|
| `⊢ P (1 i i)` | `⊢ P 1` |

**R19 · `simp [D] at h`** changes the **context**: an entry of a named matrix in `h` becomes its formula.
Several hypotheses are allowed: `simp [D] at h0 h1`. Placeholders: `D` from R5, `(x : ℝ) (G : Prop)`.

| Before | After |
|---|---|
| `h : D x 1 1 = 5 ⊢ G` | `h : x = 5 ⊢ G` |

**W3: one entry of a matrix equation.** With `h : N a b = 1`, the fact `N a b 0 0 = 1` is `rw [h]`, then R18:

```lean-goal
⊢ N a b 0 0 = 1
⊢ 1 0 0 = 1
```

Then `simp [N] at h0` turns `h0 : N a b 0 0 = 1` into `h0 : a = 1`.

### Solving the equations

**R20 · `nlinarith`** **closes** goals about products and squares. It is `linarith` (R21) after multiplying
pairs of hypotheses. Here it proves `y = 0` because the difference of the two hypotheses is
`2 * (y ^ 2 + z ^ 2) = 0`, and a sum of squares is 0 only if each square is. Placeholders: `(x y z : ℝ)`,
`(h1 : x ^ 2 + y ^ 2 + z ^ 2 = 1) (h2 : x ^ 2 - y ^ 2 - z ^ 2 = 1)`, with the goal

```lean-goal
⊢ y = 0
```

**R21 · `linarith`** **closes** a goal that follows from the hypotheses by adding multiples of them. It
evaluates `0 ^ 2` and treats `x ^ 2` as one unknown. Placeholders: `(x : ℝ) (h : x ^ 2 + 0 ^ 2 = 4)`, with the
goal

```lean-goal
⊢ x ^ 2 = 4
```

**R22 · `rw [sq_eq_one_iff] at h`** changes the **context**: a square equal to 1 leaves two values.
Placeholders: `(x : ℝ) (G : Prop)`.

| Before | After |
|---|---|
| `h : x ^ 2 = 1 ⊢ G` | `h : x = 1 ∨ x = -1 ⊢ G` |

**R23 · `rcases h with h | h`** changes the **goal list and the context**: one goal per side of the `∨`.
Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ B ⊢ G` | `h : A ⊢ G`, `h : B ⊢ G` |

**R24 · `ext`** on quaternions changes the **goal list**. It uses `Quaternion.ext`: two quaternions are equal
when their four coordinates are. Follow it with `<;> simp [facts]`, where `facts` are the values of the
coordinates. `simp` knows the coordinates of `1` and `-1` ("Reading the goals" shows how they print). Placeholders: `(x y : ℍ[ℝ])`.

| Before | After |
|---|---|
| `⊢ x = y` | `⊢ x.re = y.re`, `⊢ x.imI = y.imI`, `⊢ x.imJ = y.imJ`, `⊢ x.imK = y.imK` |

**W4: solving for the angle.** `S a b` is the plane rotation by twice the angle of `(a, b)`. From
`hab : a ^ 2 + b ^ 2 = 1` and `h0 : S a b 0 0 = 1`: R19 gives `h0 : a ^ 2 - b ^ 2 = 1`, R20 gives `hb : b = 0`,
`rw [hb] at hab` gives `hab : a ^ 2 + 0 ^ 2 = 1`, then R21 and R22 give `ha : a = 1 ∨ a = -1`.

**W5: after `ext`.** With `ha : x.re = 0`, `hb : x.imI = 0`, `hc : x.imJ = 0` and `hd : x.imK = 0`,
`ext <;> simp [ha, hb, hc, hd]` proves

```lean-goal
⊢ x = 0
```

---

## Traps

- **The product rule and SO(3) are different kinds of goal.** `ring` closes the nine goals of `qmat_mul`, but not
  `(qmat q).det = 1`: that needs `normSq q = 1`, which `ring` never looks at. `nlinarith` fails on it too. Prove
  the identity for every `q` first, then `rw` the hypothesis.
- **Unfold `normSq` before `ring`.** `ring` treats `normSq q` as an unknown, so it stops at
  `… = normSq q ^ 3`. Start the proofs of `h` and `hdet` with `rw [normSq_def']`.
- **Do not unfold `normSq` in the main goal.** `rw [hq]` looks for the text `normSq q`. After
  `rw [normSq_def']` the goal has only coordinates left, and `rw [hq]` reports `Did not find an occurrence of the
  pattern`.
- `qmat qᵀ` means `qmat (qᵀ)`, the transpose of a quaternion, which is an error. Write `(qmat q)ᵀ`.
- `simp [qmat]` without `Matrix.mul_apply` stops at a goal with `of`, `vecCons` and a whole matrix inside. Undo
  it and pass R7 and R8 as well.
- The lemma is `re_mul`, not `mul_re`: `Quaternion.mul_re` does not exist. The coordinate comes first in the
  name (`re_mul`, `imI_neg`, `re_one`).
- `nlinarith` does not look inside a matrix equation or inside `normSq`. Give it numbers: `hq` after R2, and `h0`,
  `h1` after R19. `linarith` fails on `q.imI = 0`, because that step needs a square.
- `nlinarith` does not prove an `∨`. For `q.re = 1 ∨ q.re = -1` use R22.
- `mem_orthogonalGroup_iff` (no prime) gives `M * Mᵀ = 1`. Your fact `h` is about `Mᵀ * M`: use the primed one
  (R13).
- Splitting `qmat q ∈ specialOrthogonalGroup …` with `refine ⟨?_, ?_⟩` before R12 gives goals about
  `unitaryGroup` and `MonoidHom.mker`, which R13 does not match. Rewrite first, then split.
- Replace `sorry` with `by …` on its own line; leave the `-- END SPEC` line alone. A `by` typed at the end of that
  line is part of the comment.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add a fact | `have h : T := by …` | R1 |
| `normSq` → coordinates | `rw [normSq_def']` (or `… at h`) | R2 |
| matrix equation → 9 entries | `ext i j; fin_cases i <;> fin_cases j` | R3, R4 |
| evaluate entries of products | `simp [D, Matrix.mul_apply, Fin.sum_univ_three]` | R5–R9, R16 |
| polynomial identity | `ring` | R10 |
| 3×3 determinant | `simp [D, Matrix.det_fin_three]` | R11 |
| `M ∈ SO(3)` → `Mᵀ * M = 1 ∧ M.det = 1` | `rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']` | R12, R13 |
| `1 ^ n → 1` / `1 • M → M` | `rw [one_pow]` / `rw [one_smul]` | R14, R15 |
| signs of `-x` | `simp [D]` | R17 |
| diagonal entry of `1` | `rw [one_apply_eq]` | R18 |
| evaluate an entry in `h` | `simp [D] at h` | R19 |
| `y = 0` from sums of squares | `nlinarith` | R20 |
| linear consequence of hypotheses | `linarith` | R21 |
| `x ^ 2 = 1` → two values | `rw [sq_eq_one_iff] at h` | R22 |
| two cases from `∨` | `rcases h with h \| h` | R23 |
| quaternion equation → 4 coordinates | `ext <;> simp [facts]` | R24 |
| see the state | infoview | |
