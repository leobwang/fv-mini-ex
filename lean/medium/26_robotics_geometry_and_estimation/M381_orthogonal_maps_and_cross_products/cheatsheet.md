# M381 · Orthogonal maps scale cross products by their determinant: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's cross product `⨯₃`, the groups O(3)
and SO(3) as sets of matrices, the adjugate of a matrix, and determinants.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. When a step changes a hypothesis instead, the goal is just called `G`.
- Unless an entry says otherwise, the placeholders are `(L M N : Matrix (Fin 3) (Fin 3) ℝ)`,
  `(v w : Fin 3 → ℝ)`, `(c d : ℝ)`.
- With `open Matrix` (the exercise has it) you can drop the prefix: `det_mul` is `Matrix.det_mul`. Keep it for
  `Matrix.mul_one`, `Matrix.one_mul`, `Matrix.mul_assoc` and `Matrix.smul_mul`, whose short names also mean
  something else.

## Reading the goals

| You see | It means |
|---|---|
| `Fin 3 → ℝ` | a vector in 3-D: a function giving its three coordinates |
| `![x, y, z]` | the vector with coordinates `x`, `y`, `z`, counted from 0 |
| `(crossProduct v) w` | the cross product `v ⨯₃ w`. You type `v ⨯₃ w` (copy `⨯₃` from the statement); the infoview prints this |
| `M *ᵥ v` | matrix `M` times column vector `v` |
| `v ⬝ᵥ w` | the dot product, a real number |
| `c • v`, `c • M` | the scalar `c` times every entry |
| `c • M *ᵥ v` | `c • (M *ᵥ v)`: `*ᵥ` binds tighter than `•` |
| `Mᵀ`, `M.det` | the transpose and the determinant |
| `M.adjugate` | the adjugate: the matrix of signed 2×2 minors, transposed. It satisfies `M.adjugate * M = M.det • 1` |
| `M ∈ orthogonalGroup (Fin 3) ℝ` | `M` is in O(3): `M * Mᵀ = 1` |
| `M ∈ specialOrthogonalGroup (Fin 3) ℝ` | `M` is in SO(3), a rotation: in O(3) and `M.det = 1` |
| `diagonal d` | the matrix with `d 0, d 1, d 2` on the diagonal and `0` elsewhere |
| `(fun i => i) ⟨0, ⋯⟩` | the index `0`, printed this way after `fin_cases` |

---

## Part 1 · `orthogonal_mulVec_cross`

Statement: `R *ᵥ (a ⨯₃ b) = R.det • ((R *ᵥ a) ⨯₃ (R *ᵥ b))` for `R` in O(3). Work from the right side. For any
matrix, the cross product of the images is the transposed adjugate applied to `a ⨯₃ b` (R1–R7). For an
orthogonal matrix, the adjugate is `R.det • Rᵀ` (R8–R13) and `R.det * R.det = 1` (R14–R17). The rest is moving
scalars (R18–R22).

### Adding facts and splitting into coordinates

**R1 · `have h : T := proof`** changes the **context**: it adds `h`. The goal stays the same. Placeholders:
`(T G : Prop)`. If you write it as `have h : T := by …`, indent the proof lines further than `have`.

| Before | After |
|---|---|
| `⊢ G` | `h : T ⊢ G` |

**R2 · `ext i`** changes the **goal and the context**: two vectors are equal when every coordinate is. For
matrices, name two indices: `ext i j`.

| Before | After |
|---|---|
| `⊢ v = w` | `i : Fin 3 ⊢ v i = w i` |
| `⊢ M = N` | `i j : Fin 3 ⊢ M i j = N i j` |

**R3 · `fin_cases i`** changes the **goal list and the context**. `i` leaves the context, and there is one goal
for each value `0, 1, 2`. Placeholders: `(P : Fin 3 → Prop)`.

| Before | After |
|---|---|
| `i : Fin 3 ⊢ P i` | `⊢ P ((fun i => i) ⟨0, ⋯⟩)`, `⊢ P ((fun i => i) ⟨1, ⋯⟩)`, `⊢ P ((fun i => i) ⟨2, ⋯⟩)` |

### Writing out both sides

In the exercise, give all the names of R4–R6 to one `simp [...]`.

**R4 · `rw [cross_apply]`** changes the **goal**: a cross product becomes its three coordinates.

| Before | After |
|---|---|
| `⊢ P ((crossProduct v) w)` | `⊢ P ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]` |

**R5 · `adjugate_fin_three`** changes the **goal**: the adjugate of a 3×3 matrix becomes a matrix literal of
2×2 minors. `of_apply` and `cons_val` then read off an entry; plain `simp` applies those two by itself.

| Before | After `simp only [adjugate_fin_three, of_apply, cons_val]` |
|---|---|
| `⊢ P (M.adjugate 0 0)` | `⊢ P (M 1 1 * M 2 2 - M 1 2 * M 2 1)` |

**R6 · `mulVec`, `dotProduct`, `Fin.sum_univ_three`** change the **goal**: a coordinate of `M *ᵥ v` becomes a
sum of three products. Placeholders: also `(i : Fin 3)`.

| Before | After `simp only [mulVec]` | After `simp only [dotProduct]` | After `simp only [Fin.sum_univ_three]` |
|---|---|---|---|
| `⊢ P ((M *ᵥ v) i)` | `⊢ P ((fun j => M i j) ⬝ᵥ v)` | `⊢ P (∑ x, M i x * v x)` | `⊢ P (M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2)` |

**R7 · `ring`** **closes** an equation that holds in every commutative ring. It treats entries such as `R 0 1`
as unknowns and does not use hypotheses. So it proves the identity that holds for *every* matrix, and fails on
one that needs `R * Rᵀ = 1`.

**W1: a vector equation by coordinates.** For `v ⨯₃ (w + c • v) = v ⨯₃ w`, apply R2, R3, `simp [cross_apply]`.
This leaves three goals, each closed by R7. The first:

```lean-goal
⊢ v 1 * (w 2 + c * v 2) - v 2 * (w 1 + c * v 1) = v 1 * w 2 - v 2 * w 1
```

### Orthogonality, and the adjugate

**R8 · `rw [mem_orthogonalGroup_iff]`** turns membership in O(3) into an equation. With `at h` it changes the
**context**; without, the **goal**.

| Before | After |
|---|---|
| `h : M ∈ orthogonalGroup (Fin 3) ℝ ⊢ G` | `h : M * Mᵀ = 1 ⊢ G` |
| `⊢ M ∈ orthogonalGroup (Fin 3) ℝ` | `⊢ M * Mᵀ = 1` |

**R9 · `rw [← Matrix.mul_one M]`** changes the **goal**. The lemma is `M * 1 = M`, and right to left it puts a
`1` next to `M`. A fact `h : … = 1` can then replace that `1` with `rw [← h]`. Always name `M`.

| Before | After |
|---|---|
| `⊢ P M` | `⊢ P (M * 1)` |

**R10 · `rw [← Matrix.mul_assoc]`** changes the **goal**: it regroups a product to the left. `L * M * N` means
`(L * M) * N`.

| Before | After |
|---|---|
| `⊢ P (L * (M * N))` | `⊢ P (L * M * N)` |

**R11 · `rw [adjugate_mul]`** changes the **goal**: the adjugate times the matrix is the determinant times the
identity matrix.

| Before | After |
|---|---|
| `⊢ P (M.adjugate * M)` | `⊢ P (M.det • 1)` |

**R12 · `rw [Matrix.smul_mul]`** changes the **goal**: a scalar moves out of the left factor.

| Before | After |
|---|---|
| `⊢ P (c • M * N)` | `⊢ P (c • (M * N))` |

**R13 · `rw [Matrix.one_mul]`** changes the **goal**: the identity matrix disappears.

| Before | After |
|---|---|
| `⊢ P (1 * M)` | `⊢ P M` |

**W2: the same idea from the other side.** `N` and `K` are 2×2 with `h : K * N = 1`. The `1` goes on the left,
and `mul_adjugate` (`N * N.adjugate = N.det • 1`) replaces R11. The steps are `← Matrix.one_mul N.adjugate`,
`← h`, `Matrix.mul_assoc`, `mul_adjugate`, `Matrix.mul_smul`, and `Matrix.mul_one` closes the goal:

```lean-goal
⊢ N.adjugate = N.det • K
⊢ 1 * N.adjugate = N.det • K
⊢ K * N * N.adjugate = N.det • K
⊢ K * (N * N.adjugate) = N.det • K
⊢ K * N.det • 1 = N.det • K
⊢ N.det • (K * 1) = N.det • K
```

### Determinants

**R14 · `have h' := congrArg f h`** changes the **context**: it applies `f` to both sides of an equation.
Placeholders: `{α β : Type} (f : α → β) (a b : α)`. In the exercise `f` is `det`.

| Before | After |
|---|---|
| `h : a = b ⊢ G` | `h : a = b, h' : f a = f b ⊢ G` |

**R15 · `rw [det_mul]`** changes the **goal** (or a hypothesis, with `at h`): the determinant of a product is
the product of the determinants.

| Before | After |
|---|---|
| `⊢ P (M * N).det` | `⊢ P (M.det * N.det)` |

**R16 · `rw [det_transpose]`** changes the **goal**: a transpose does not change the determinant.

| Before | After |
|---|---|
| `⊢ P Mᵀ.det` | `⊢ P M.det` |

**R17 · `rw [det_one]`** changes the **goal**: the identity matrix has determinant `1`.

| Before | After |
|---|---|
| `⊢ P (det 1)` | `⊢ P 1` |

**W3: from a matrix equation to an equation of determinants.** `N` and `K` are 2×2 with `h : N * K = 1`. After
R14, R15 and R17, `h'` is the goal:

| After R14 | After `rw [det_mul] at h'` | After `rw [det_one] at h'` |
|---|---|---|
| `h' : (N * K).det = det 1 ⊢ N.det * K.det = 1` | `h' : N.det * K.det = det 1 ⊢ N.det * K.det = 1` | `h' : N.det * K.det = 1 ⊢ N.det * K.det = 1` |

### Transposes and scalars

**R18 · `rw [transpose_smul]`** changes the **goal**: a scalar moves out of a transpose.

| Before | After |
|---|---|
| `⊢ P (c • M)ᵀ` | `⊢ P (c • Mᵀ)` |

**R19 · `rw [transpose_transpose]`** changes the **goal**: two transposes cancel.

| Before | After |
|---|---|
| `⊢ P Mᵀᵀ` | `⊢ P M` |

**R20 · `rw [smul_mulVec]`** changes the **goal**: a scalar moves out of a matrix-vector product.

| Before | After |
|---|---|
| `⊢ P ((c • M) *ᵥ v)` | `⊢ P (c • M *ᵥ v)` |

**R21 · `rw [smul_smul]`** changes the **goal**: two scalars become one product.

| Before | After |
|---|---|
| `⊢ P (c • d • v)` | `⊢ P ((c * d) • v)` |

**R22 · `rw [one_smul]`** changes the **goal**: the scalar `1` disappears.

| Before | After |
|---|---|
| `⊢ P (1 • v)` | `⊢ P v` |

---

## Part 2 · `rotation_mulVec_cross`

Statement: `R *ᵥ (a ⨯₃ b) = (R *ᵥ a) ⨯₃ (R *ᵥ b)` for `R` in SO(3). This is Part 1 with `R.det = 1`. It also uses
R22.

**R23 · `rw [mem_specialOrthogonalGroup_iff] at h`** changes the **context**: membership in SO(3) becomes
membership in O(3) and `det = 1`. `h.1` and `h.2` are the two halves.

| Before | After |
|---|---|
| `h : M ∈ specialOrthogonalGroup (Fin 3) ℝ ⊢ G` | `h : M ∈ orthogonalGroup (Fin 3) ℝ ∧ M.det = 1 ⊢ G` |

**R24 · `rw [thm x hx.1]`** changes the **goal**: it rewrites with a theorem you proved earlier. The theorem
has a hypothesis, so give it the object and a proof of the hypothesis. Placeholders: `{α : Type} (f g : α → ℝ)
(A B : α → Prop) (thm : ∀ x, A x → f x = g x) (x : α) (hx : A x ∧ B x)`.

| Before | After |
|---|---|
| `⊢ P (f x)` | `⊢ P (g x)` |

---

## Part 3 · `mirror_mem_orthogonalGroup`

Statement: the mirror `D = diag(1, 1, -1)` is in O(3). It needs no new entry: R8 gives the equation
`D * Dᵀ = 1`, `rw [D]` replaces the name by its body, and R2 and R3 split the equation into nine entries. `simp`
knows how to transpose and multiply diagonal matrices, so it closes each entry.

**W4: a matrix equation, entry by entry.** `F` is a 2×2 mirror, `def F := diagonal ![-1, 1]`. Mirroring twice
changes nothing: `F * F = 1`. Apply `rw [F]`, then `ext i j`; `fin_cases i <;> fin_cases j <;> simp` closes all
four entries. The goal at the start, after `rw [F]`, and after `ext i j`:

```lean-goal
⊢ F * F = 1
⊢ diagonal ![-1, 1] * diagonal ![-1, 1] = 1
⊢ (diagonal ![-1, 1] * diagonal ![-1, 1]) i j = 1 i j
```

---

## Part 4 · `mirror_mulVec_cross_ne`

Statement: `D *ᵥ (e₀ ⨯₃ e₁) ≠ (D *ᵥ e₀) ⨯₃ (D *ᵥ e₁)` for the unit vectors `e₀ = ![1, 0, 0]` and
`e₁ = ![0, 1, 0]`. The mirror fixes `e₀` and `e₁` but flips `e₀ ⨯₃ e₁ = e₂`. A vector that behaves like this
under mirrors is called a *pseudovector*; angular velocity and torque are examples. `u ≠ v` means
`u = v → False`, so start with `intro h`. It also uses R4.

**R25 · `have h' := congrFun h i`** changes the **context**: from equal vectors it takes the equation at one
coordinate. Placeholders: also `(i : Fin 3)`.

| Before | After |
|---|---|
| `h : v = w ⊢ G` | `h : v = w, h' : v i = w i ⊢ G` |

**R26 · `simp [names] at h`** changes the **context**: it unfolds the names in `h` and computes. For a diagonal
matrix, give it `mulVec_diagonal`: coordinate `i` of `diagonal d *ᵥ v` is `d i * v i`. The lemma matches only a
literal `diagonal …`. If your matrix has a name, put the name in the list too (`F` in W5). The table shows the
lemma alone. Placeholders: `(d : Fin 3 → ℝ) (i : Fin 3)`.

| Before | After `simp only [mulVec_diagonal] at h` |
|---|---|
| `h : (diagonal d *ᵥ v) i = 5 ⊢ G` | `h : d i * v i = 5 ⊢ G` |

**R27 · `norm_num at h`** **closes** the goal when `h` is a false equation between numbers. It works for any
goal `G`, because a false hypothesis proves everything.

**W5: two vectors that differ in one coordinate.** `F` is the mirror of W4. Apply `intro h`, R25 at
coordinate `0`, then R26 with `F` in the list. R27 closes the goal:

| After `intro h` | After `have h0 := congrFun h 0` | After `simp [F, mulVec_diagonal] at h0` |
|---|---|---|
| `h : F *ᵥ ![1, 0] = ![1, 0] ⊢ False` | `h0 : (F *ᵥ ![1, 0]) 0 = ![1, 0] 0 ⊢ False` | `h0 : -1 = 1 ⊢ False` |

---

## Traps

- Replace `sorry` with `by …` on its own line; leave the `-- END SPEC` line alone. A `by` typed on the marker
  line becomes part of the comment, and the checker reports a misleading `nested BEGIN SPEC`, or
  `BEGIN SPEC without END SPEC` for the last theorem in the file.
- `⨯₃` binds tighter than `*ᵥ`, so `R *ᵥ a ⨯₃ b` means `R *ᵥ (a ⨯₃ b)`. When you state a fact, write the
  parentheses in `(R *ᵥ a) ⨯₃ (R *ᵥ b)`. The character is `⨯`, not the product sign `×`.
- `rw [← hR]` replaces every `1` of the right type in the goal, so first make the `1` you want (R9), and only
  one. Without R9 there is no `1` and the step fails.
- `rw [← Matrix.mul_one]` without the matrix is an error (`The pattern to be substituted is a metavariable`):
  Lean cannot tell which matrix gets the `1`. Name it: `← Matrix.mul_one R.adjugate`.
- `mem_orthogonalGroup_iff'` (with the prime) gives `Rᵀ * R = 1`. The adjugate step here needs `R * Rᵀ = 1`: use the
  unprimed one (R8).
- In the mirror proof, coordinates `0` and `1` of the two sides agree. Only the flipped coordinate gives a
  contradiction.
- `simp [cross_apply, mulVec_diagonal] at h` without `D` leaves products such as `(D *ᵥ ![0, 0, 1]) 2`
  unevaluated, because `D` is a name and not a literal `diagonal …`. Put `D` in the list (R26).
- At the flipped coordinate, `norm_num [names] at h` in one step stops at entries such as `![1, 1, -1] 2`: use
  `simp` first (R26), then `norm_num` (R27).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add a fact | `have h : T := by …` | R1 |
| vector equation → 3 coordinates | `ext i; fin_cases i` | R2, R3 |
| matrix equation → 9 entries | `ext i j; fin_cases i <;> fin_cases j` | R2, R3 |
| write out `⨯₃`, adjugate, `*ᵥ` | `simp [cross_apply, adjugate_fin_three, mulVec, dotProduct, Fin.sum_univ_three]` | R4–R6 |
| polynomial identity | `ring` | R7 |
| O(3) membership ↔ `M * Mᵀ = 1` | `rw [mem_orthogonalGroup_iff]` (`at h`) | R8 |
| insert `h : … = 1` after `M` | `rw [← Matrix.mul_one M, ← h]` | R9 |
| regroup a product to the left | `rw [← Matrix.mul_assoc]` | R10 |
| `M.adjugate * M → M.det • 1` | `rw [adjugate_mul]` | R11 |
| scalar out of a product, drop `1` | `rw [Matrix.smul_mul, Matrix.one_mul]` | R12, R13 |
| take `det` of both sides | `have h' := congrArg det h` | R14 |
| simplify a determinant | `rw [det_mul, det_transpose, det_one] at h'` | R15–R17 |
| `(c • M)ᵀ → c • Mᵀ` / `Mᵀᵀ → M` | `rw [transpose_smul]` / `rw [transpose_transpose]` | R18, R19 |
| collect scalars in front of a vector | `rw [smul_mulVec, smul_smul]` | R20, R21 |
| `1 • v → v` | `rw [one_smul]` | R22 |
| rotation → O(3) and `det = 1` | `rw [mem_specialOrthogonalGroup_iff] at h` | R23 |
| use a theorem with a hypothesis | `rw [thm x hx.1]` | R24 |
| matrix equation with a named diagonal matrix | `rw [name]; ext i j; fin_cases i <;> fin_cases j <;> simp` | W4 |
| equal vectors → equal coordinate | `have h' := congrFun h i` | R25 |
| evaluate a fact about numbers | `simp [names, mulVec_diagonal] at h'` | R26 |
| close with a false numeric fact | `norm_num at h'` | R27 |
| see the state | infoview | |
