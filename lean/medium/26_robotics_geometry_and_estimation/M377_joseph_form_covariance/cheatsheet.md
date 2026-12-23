# M377 · Joseph-form covariance: always PSD, and the short form at the optimal gain: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's positive semidefinite and positive
definite matrices, the matrix inverse, and algebra with matrices of different sizes, where `A * B ≠ B * A`.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `C` is "the rest of your goal" (`C : … → Prop`). The step changes only the part inside `C (…)`, wherever it
  sits in a larger goal. The exercise uses the letter `P` for a covariance.
- `D (…)` is the same for a hypothesis: the step changes only the part inside `D (…)`.
- `G` is a whole goal that the step leaves alone (`G : Prop`).
- Placeholder sizes `p q r s : ℕ` are arbitrary. `A : p×q` below is short for `A : Matrix (Fin p) (Fin q) ℝ`.
- With `open Matrix` (the exercise has it) you can drop the prefix of `Matrix.nonsing_inv_mul`,
  `Matrix.transpose_mul` and so on. Keep it for `Matrix.mul_assoc`, `Matrix.mul_add`, `Matrix.mul_one` and
  the other names that also exist for numbers (see Traps).

## Reading the goals

| You see | It means |
|---|---|
| `Matrix (Fin m) (Fin n) ℝ` | a real matrix with `m` rows and `n` columns |
| `Mᵀ` | the transpose |
| `Mᴴ` | the conjugate transpose. Over `ℝ` it equals `Mᵀ`, but it is different text (R2) |
| `M⁻¹` | the matrix inverse. It is a real inverse only if `M.det` is invertible |
| `1` | the identity matrix, when it stands next to matrices |
| `M.PosSemidef` | `M` is symmetric and `xᵀ M x ≥ 0` for every vector `x`: a valid covariance |
| `M.PosDef` | `M` is symmetric and `xᵀ M x > 0` for every `x ≠ 0` |
| `IsUnit M` | `M` is invertible |
| `IsUnit M.det` | the number `det M` is invertible, that is, not zero |
| `A * B * D` | `(A * B) * D`: products group to the left |

---

## Part 1 · `joseph_posSemidef`

Statement: if `P` and `R` are PSD, then `joseph P H R K` is PSD for every gain `K`. The Joseph form is a sum of
two terms of the shape $B M B^\top$, and that shape keeps PSD: $x^\top B M B^\top x = y^\top M y$ with
$y = B^\top x$.

**R1 · `have h := hM.mul_mul_conjTranspose_same B`** changes the **context**: it adds `h`. The lemma
(`Matrix.PosSemidef.mul_mul_conjTranspose_same`) says `M.PosSemidef → (B * M * Bᴴ).PosSemidef`, for a `B` of
any fitting shape. Placeholders: `M : q×q`, `B : p×q`, `hM : M.PosSemidef`.

| Before | After |
|---|---|
| `⊢ G` | `h : (B * M * Bᴴ).PosSemidef ⊢ G` |

**R2 · `rw [conjTranspose_eq_transpose_of_trivial] at h`** changes the **context**: `ᴴ` becomes `ᵀ` in `h`. The
lemma holds where conjugation does nothing, as in `ℝ`. Write `at h1 h2` to change two facts. Placeholders:
`B : p×q`.

| Before | After |
|---|---|
| `h : D Bᴴ ⊢ G` | `h : D Bᵀ ⊢ G` |

**R3 · `rw [twice]`** changes the **goal**: it replaces a defined name by its body. Use `rw [twice] at h` for a
hypothesis. Placeholders: `twice` is defined by `twice M = M + M`, `M : p×p`.

| Before | After |
|---|---|
| `⊢ C (twice M)` | `⊢ C (M + M)` |

**R4 · `apply PosSemidef.add`** changes the **goal list**: a sum is PSD when both summands are. With both facts
at hand, `exact hM.add hN` closes the goal in one step. Placeholders: `M N : p×p`.

| Before | After |
|---|---|
| `⊢ (M + N).PosSemidef` | `⊢ M.PosSemidef`, `⊢ N.PosSemidef` |

---

## Part 2 · `S_posDef`

Statement: if `P` is PSD and `R` is positive definite, then `S P H R = H * P * Hᵀ + R` is positive definite. The
first summand is only PSD (`P` may be singular, and `H` may lose directions), but PSD + positive definite is
positive definite. So a state that is known exactly in some direction is allowed, as long as the sensor noise is not
zero in any direction. Uses R1–R3 as well.

**R5 · `apply PosDef.posSemidef_add`** changes the **goal list**: a sum is positive definite when the **first**
summand is PSD and the **second** is positive definite. With both facts at hand,
`exact PosDef.posSemidef_add hM hN` closes the goal. For the other order, positive definite + PSD, the lemma is
`PosDef.add_posSemidef`. Placeholders: `M N : p×p`.

| Before | After |
|---|---|
| `⊢ (M + N).PosDef` | `⊢ M.PosSemidef`, `⊢ N.PosDef` |

### Worked combination

**W1.** `M + B * N * Bᵀ` is PSD: R1 and R2 on `N`, then `exact hM.add h`.

| After R1 | After R2 |
|---|---|
| `h : (B * N * Bᴴ).PosSemidef ⊢ (M + B * N * Bᵀ).PosSemidef` | `h : (B * N * Bᵀ).PosSemidef ⊢ (M + B * N * Bᵀ).PosSemidef` |

---

## Part 3 · `joseph_gainK`

Statement: at the Kalman gain, `joseph P H R (gainK P H R) = (1 - gainK P H R * H) * P`. Write $K$ for the gain.
Because $K S = P H^\top$, the noise term is $K R = P H^\top - K H P H^\top$, and then every extra term of the
Joseph form cancels.

### Inverting `S`

**R6 · `have h := hM.isUnit`** changes the **context**: it adds `h`. A positive definite matrix is invertible
(`Matrix.PosDef.isUnit`). Placeholders: `M : p×p`, `hM : M.PosDef`.

| Before | After |
|---|---|
| `⊢ G` | `h : IsUnit M ⊢ G` |

**R7 · `rw [isUnit_iff_isUnit_det] at h`** changes the **context**: "the matrix is invertible" becomes "its
determinant is invertible", which is the form R9 asks for. Placeholders: `M : p×p`.

| Before | After |
|---|---|
| `h : IsUnit M ⊢ G` | `h : IsUnit M.det ⊢ G` |

**R8 · `rw [Matrix.mul_assoc]`** changes the **goal**: the first product `(A * B) * D` it finds is grouped to
the right. Placeholders: `A : p×q`, `B : q×r`, `D : r×s`.

| Before | After |
|---|---|
| `⊢ C (A * B * D)` | `⊢ C (A * (B * D))` |

**R9 · `rw [nonsing_inv_mul _ hM]`** changes the **goal**: `M⁻¹ * M` becomes `1`. The two must stand next to
each other, inside one pair of parentheses. Placeholders: `M : p×p`, `hM : IsUnit M.det`.

| Before | After |
|---|---|
| `⊢ C (M⁻¹ * M)` | `⊢ C 1` |

**R10 · `rw [Matrix.mul_one]`** changes the **goal**: the identity on the right disappears. Placeholders:
`A : p×q`.

| Before | After |
|---|---|
| `⊢ C (A * 1)` | `⊢ C A` |

**W2.** For `M` positive definite, `M⁻¹ * M * A = A`: R6 and R7 give `hu : IsUnit M.det`, then R9 and R18.

```lean-goal
⊢ M⁻¹ * M * A = A
⊢ 1 * A = A
```

### Solving for one product

**R11 · `rw [Matrix.mul_add] at h`** changes the **context**: a sum on the right is multiplied out in `h`.
Placeholders: `A : p×q`, `M N : q×r`.

| Before | After |
|---|---|
| `h : D (A * (M + N)) ⊢ G` | `h : D (A * M + A * N) ⊢ G` |

**R12 · `rw [add_sub_cancel_left]`** changes the **goal**. The lemma is `a + b - a = b`. Placeholders:
`{A : Type} [AddCommGroup A] (a b : A)` (`A` has a commutative `+` and a `-`; matrices qualify).

| Before | After |
|---|---|
| `⊢ C (a + b - a)` | `⊢ C b` |

**W3.** From `h : A * (M + N) = B`, get `A * N = B - A * M`. First R11 at `h`, then `rw [← h]` puts the left side
of `h` in place of `B`, then R12. The last goal is `A * N = A * N`, which `rw` closes by itself.

| After R11 | After `rw [← h]` |
|---|---|
| `h : A * M + A * N = B ⊢ A * N = B - A * M` | `⊢ A * N = A * M + A * N - A * M` |

### Transposes

**R13 · `rw [transpose_sub]`** changes the **goal**: `ᵀ` moves into a difference. Placeholders: `A B : p×q`.

| Before | After |
|---|---|
| `⊢ C (A - B)ᵀ` | `⊢ C (Aᵀ - Bᵀ)` |

**R14 · `rw [transpose_one]`** changes the **goal**: the identity is its own transpose.

| Before | After |
|---|---|
| `⊢ C 1ᵀ` | `⊢ C 1` |

**R15 · `rw [transpose_mul]`** changes the **goal**: `ᵀ` moves into a product and **reverses the order**.
Placeholders: `A : p×q`, `B : q×r`.

| Before | After |
|---|---|
| `⊢ C (A * B)ᵀ` | `⊢ C (Bᵀ * Aᵀ)` |

### Multiplying out

**R16 · `rw [Matrix.mul_sub]`** changes the **goal**: a difference on the right is multiplied out. Placeholders:
`A : p×q`, `M N : q×r`.

| Before | After |
|---|---|
| `⊢ C (A * (M - N))` | `⊢ C (A * M - A * N)` |

**R17 · `rw [Matrix.sub_mul]`** changes the **goal**: a difference on the left is multiplied out. Placeholders:
`M N : p×q`, `A : q×r`.

| Before | After |
|---|---|
| `⊢ C ((M - N) * A)` | `⊢ C (M * A - N * A)` |

**R18 · `rw [Matrix.one_mul]`** changes the **goal**: the identity on the left disappears. Placeholders:
`A : p×q`.

| Before | After |
|---|---|
| `⊢ C (1 * A)` | `⊢ C A` |

**R19 · `abel`** **closes** an equation that holds by reordering and cancelling `+` and `-` alone, such as
`a - b - (c - b) = a - c`. Every product counts as an unknown, so `A * B * D` and `A * (B * D)` are two
different unknowns: group all products the same way first (R8). Placeholders:
`{A : Type} [AddCommGroup A] (a b c : A)`.

**W4: multiply out, then cancel.** `rw` changes one place at a time. `simp only [Matrix.mul_sub, Matrix.sub_mul,
Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]` applies R16, R17, R10, R18 and R8 everywhere, until none
applies. The goal before R13, after R13 and R14, and after that `simp only`; `abel` closes the last one:

```lean-goal
⊢ (1 - A) * B * (1 - A)ᵀ + A * B = B - B * Aᵀ + A * B * Aᵀ
⊢ (1 - A) * B * (1 - Aᵀ) + A * B = B - B * Aᵀ + A * B * Aᵀ
⊢ B - A * B - (B * Aᵀ - A * (B * Aᵀ)) + A * B = B - B * Aᵀ + A * (B * Aᵀ)
```

---

## Traps

- Replace `sorry` with `by …` on its own line; leave the `-- END SPEC` line alone. A `by` typed on the marker
  line becomes part of the comment.
- Matrices of different sizes have no common "number" type, so the lemmas for numbers do not apply to their
  products: `rw [mul_assoc]`, `rw [mul_sub]` and `rw [mul_one]` fail there with `Did not find an occurrence of
  the pattern`. They do work on products of square matrices of one size, so in Part 3 they rewrite some places
  and miss others. Always write `Matrix.mul_assoc`, `Matrix.mul_sub`, `Matrix.mul_one`. Addition is different:
  both summands have one size, so the general `add_sub_cancel_left` works.
- The order of the summands picks the lemma: `PosDef.posSemidef_add` is for PSD + positive definite,
  `PosDef.add_posSemidef` for positive definite + PSD. In `S` the positive definite `R` is on the right, so
  `exact hR.add_posSemidef h1` is a type mismatch: it proves `(R + H * P * Hᵀ).PosDef`.
- `rw` compares text, and `Kᴴ` is not `Kᵀ`. `exact` also unfolds definitions, so in Parts 1 and 2 the last `exact`
  works even if you skip R2 or R3. Do those steps anyway, to see in the infoview that the shapes agree.
- `rw [nonsing_inv_mul _ hS]` looks for `(S P H R)⁻¹ * S P H R`, one factor directly times the other. It fails if
  you skip R8 (the goal is then `(P * Hᵀ * (S P H R)⁻¹) * S P H R`), and if you unfold `S` in the goal
  before it. Prove `hK` with `S` folded, then unfold `S` in `hK`.
- `nonsing_inv_mul` wants `IsUnit M.det`, not `IsUnit M` (R7).
- `rw [transpose_mul]` finds nothing in `(1 - K * H)ᵀ`: under `ᵀ` there is a difference, so R13 comes first.
- `ring` needs a commutative `*` and makes no progress here. `noncomm_ring` in place of the `simp only` stops
  with products grouped in two different ways. `abel` fails for the same reason if `Matrix.mul_assoc` is missing
  from the `simp only`.
- The short form is safe only at the Kalman gain. With 1×1 matrices `P = H = R = 1` and the wrong gain `K = 2`
  it gives `(1 - 2) * 1 = -1`, a negative variance; the Joseph form gives `1 + 4 = 5`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `B M Bᴴ` is PSD | `have h := hM.mul_mul_conjTranspose_same B` | R1 |
| `ᴴ → ᵀ` over ℝ | `rw [conjTranspose_eq_transpose_of_trivial] at h` | R2 |
| unfold a definition | `rw [name]` / `rw [name] at h` | R3 |
| PSD + PSD | `exact hM.add hN` | R4 |
| PSD + positive definite | `exact PosDef.posSemidef_add hM hN` | R5 |
| positive definite → `IsUnit M.det` | `have h := hM.isUnit`, then `rw [isUnit_iff_isUnit_det] at h` | R6, R7 |
| group a product to the right | `rw [Matrix.mul_assoc]` | R8 |
| `M⁻¹ * M → 1` | `rw [nonsing_inv_mul _ hM]` | R9 |
| drop an identity matrix | `rw [Matrix.mul_one]` / `rw [Matrix.one_mul]` | R10, R18 |
| `A * M + A * N = B → A * N = B - A * M` | `rw [← h, add_sub_cancel_left]` | R12 |
| `ᵀ` of a difference, of `1`, of a product | `rw [transpose_sub, transpose_one, transpose_mul]` | R13–R15 |
| multiply everything out | `simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]` | R8, R10, R16–R18 |
| multiply out a sum in `h` | `rw [Matrix.mul_add] at h` | R11 |
| cancel and reorder `+`, `-` | `abel` | R19 |
| see the state | infoview | |
