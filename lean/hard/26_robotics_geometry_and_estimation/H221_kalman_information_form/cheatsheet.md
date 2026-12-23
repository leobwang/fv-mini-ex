# H221 · The information form of the Kalman update equals the covariance form: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). A good warm-up, not required, is
[M377](../../../medium/26_robotics_geometry_and_estimation/M377_joseph_form_covariance/problem.lean) (Joseph-form
covariance). It has the same `S` and `gainK`; its `S_posDef` is the core of milestone 1, and the fact
`gainK P H R * S P H R = P * Hᵀ` from its last proof returns in `gainK_eq`. **New here** (part of it also in M377):
Mathlib's positive definite matrices, the matrix inverse and how to prove that a matrix is an inverse, and
algebra with matrices of different sizes, where `A * B ≠ B * A`.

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
  `Matrix.inv_eq_right_inv` and so on. Keep it for `Matrix.mul_assoc`, `Matrix.mul_sub`, `Matrix.mul_one` and
  the other names that also exist for numbers (see Traps).

## Reading the goals

| You see | It means |
|---|---|
| `Matrix (Fin m) (Fin n) ℝ` | a real matrix with `m` rows and `n` columns |
| `Mᵀ` | the transpose |
| `Mᴴ` | the conjugate transpose. Over `ℝ` it equals `Mᵀ`, but it is different text for `rw` (R3) |
| `Hᵀᴴ` | first `ᵀ`, then `ᴴ`. Over `ℝ` this is `H` again (R3, R28) |
| `M⁻¹` | the matrix inverse. It is a real inverse only if `M.det` is invertible; otherwise Lean sets it to `0` |
| `1`, `0` | the identity matrix and the zero matrix, when they stand next to matrices |
| `M.PosDef` | `M` is symmetric and `xᵀ M x > 0` for every `x ≠ 0` |
| `M.PosSemidef` | `M` is symmetric and `xᵀ M x ≥ 0` for every vector `x` (PSD) |
| `IsUnit M` | `M` is invertible |
| `IsUnit M.det` | the number `det M` is invertible, that is, not zero |
| `A * B * E` | `(A * B) * E`: products group to the left |
| `P⁻¹ + Hᵀ * R⁻¹ * H` | the information matrix after the reading |

One number instead of matrices, `P = H = R = 1`: the covariance form has `S = 2`, gain `1/2` and new covariance
`(1 - 1/2) * 1 = 1/2`. The information form has `1 + 1 = 2`, and its inverse is `1/2` as well.

---

## Part 1 · `isUnit_det_S` (milestone 1)

Statement: for positive definite `P` and `R`, the determinant of `S P H R = H * P * Hᵀ + R` is invertible. The
first summand is only PSD (`H` may send directions to 0), but positive definite + PSD is positive definite, and
a positive definite matrix is invertible.

**R1 · `have h := hM.posSemidef`** changes the **context**: it adds `h`. Positive definite implies PSD.
Placeholders: `M : p×p`, `hM : M.PosDef`. It can be used inline: `hM.posSemidef.mul_mul_conjTranspose_same B`.

| Before | After |
|---|---|
| `⊢ G` | `h : M.PosSemidef ⊢ G` |

**R2 · `have h := hM.mul_mul_conjTranspose_same B`** changes the **context**: it adds `h`. The lemma
(`Matrix.PosSemidef.mul_mul_conjTranspose_same`) says `M.PosSemidef → (B * M * Bᴴ).PosSemidef`, for a `B` of
any fitting shape. Placeholders: `M : q×q`, `B : p×q`, `hM : M.PosSemidef`.

| Before | After |
|---|---|
| `⊢ G` | `h : (B * M * Bᴴ).PosSemidef ⊢ G` |

**R3 · `rw [conjTranspose_eq_transpose_of_trivial] at h`** changes the **context**: `ᴴ` becomes `ᵀ` in `h`. The
lemma holds where conjugation does nothing, as in `ℝ`. Here it is for reading only: `exact` unfolds `ᴴ` over `ℝ` and
accepts a fact with `ᴴ` where the goal has `ᵀ`. `rw` does not see through it. Placeholders: `B : p×q`.

| Before | After |
|---|---|
| `h : D Bᴴ ⊢ G` | `h : D Bᵀ ⊢ G` |

**R4 · `rw [twice]`** changes the **goal**: it replaces a defined name by its body. Use `rw [twice] at h` for a
hypothesis. Placeholders: `twice` is defined by `twice M = M + M`, `M : p×p`.

| Before | After |
|---|---|
| `⊢ C (twice M)` | `⊢ C (M + M)` |

**R5 · `rw [add_comm]`** changes the **goal**: the first sum it finds has its summands swapped. Placeholders:
`{A : Type} [AddCommMonoid A] (a b : A)` (`A` has a commutative `+` with `0`; matrices qualify).

| Before | After |
|---|---|
| `⊢ C (a + b)` | `⊢ C (b + a)` |

**R6 · `apply PosDef.add_posSemidef`** changes the **goal list**: the **first** summand must be positive definite,
the second PSD. With both facts at hand, `exact hM.add_posSemidef hN` closes the goal. Placeholders:
`M N : p×p`.

| Before | After |
|---|---|
| `⊢ (M + N).PosDef` | `⊢ M.PosDef`, `⊢ N.PosSemidef` |

**R7 · `have h := hM.isUnit`** changes the **context**: it adds `h`. A positive definite matrix is invertible
(`Matrix.PosDef.isUnit`). Placeholders: `M : p×p`, `hM : M.PosDef`.

| Before | After |
|---|---|
| `⊢ G` | `h : IsUnit M ⊢ G` |

**R8 · `rw [isUnit_iff_isUnit_det] at h`** changes the **context**: "the matrix is invertible" becomes "its
determinant is invertible", which is the form R10, R14 and R15 ask for. Placeholders: `M : p×p`.

| Before | After |
|---|---|
| `h : IsUnit M ⊢ G` | `h : IsUnit M.det ⊢ G` |

**W1.** `M` PSD on the left, `N` positive definite on the right: `M + N` has an invertible determinant. R6 gives
the sum in the other order, R5 swaps it, then R7 and R8.

| After R6 | After R5 | After R7 | After R8 |
|---|---|---|---|
| `h : (N + M).PosDef ⊢ IsUnit (M + N).det` | `h : (M + N).PosDef ⊢ IsUnit (M + N).det` | `hu : IsUnit (M + N) ⊢ IsUnit (M + N).det` | `hu : IsUnit (M + N).det ⊢ IsUnit (M + N).det` |

---

## Part 2 · `inv_mul_gainK` (milestone 2)

Statement: `P⁻¹ * gainK P H R = Hᵀ * (S P H R)⁻¹`. The gain starts with the factor `P`, and `P⁻¹` cancels it. Uses
R4, R7 and R8 as well.

**R9 · `rw [Matrix.mul_assoc]`** changes the **goal**: the first product `(A * B) * E` it finds is grouped to
the right, and every other copy of the same product with it. `simp only [Matrix.mul_assoc]` groups all products
to the right. Placeholders: `A : p×q`, `B : q×r`, `E : r×s`.

| Before | After |
|---|---|
| `⊢ C (A * B * E)` | `⊢ C (A * (B * E))` |

**R10 · `rw [nonsing_inv_mul_cancel_left _ _ hM]`** changes the **goal**: `M⁻¹` cancels the `M` at the start of
the product to its right. Placeholders: `M : p×p`, `A : p×q`, `hM : IsUnit M.det`.

| Before | After |
|---|---|
| `⊢ C (M⁻¹ * (M * A))` | `⊢ C A` |

---

## Part 3 · `bracket_eq_zero` (milestone 3)

Statement: `R⁻¹ - (S P H R)⁻¹ - R⁻¹ * (H * P * Hᵀ) * (S P H R)⁻¹ = 0`. By definition $H P H^\top = S - R$, so the
last term is $R^{-1}(S - R)S^{-1} = R^{-1} - S^{-1}$, which is what stands before it. Uses R4 and R7–R9 as well.

**R11 · `rw [add_sub_cancel_right]`** changes the **goal**. The lemma is `a + b - b = a`. Placeholders:
`{A : Type} [AddCommGroup A] (a b : A)` (`A` has a commutative `+` and a `-`; matrices qualify).

| Before | After |
|---|---|
| `⊢ C (a + b - b)` | `⊢ C a` |

**R12 · `rw [Matrix.mul_sub]`** changes the **goal**: a difference on the right is multiplied out. Placeholders:
`A : p×q`, `M N : q×r`.

| Before | After |
|---|---|
| `⊢ C (A * (M - N))` | `⊢ C (A * M - A * N)` |

**R13 · `rw [Matrix.sub_mul]`** changes the **goal**: a difference on the left is multiplied out. Placeholders:
`M N : p×q`, `A : q×r`.

| Before | After |
|---|---|
| `⊢ C ((M - N) * A)` | `⊢ C (M * A - N * A)` |

**R14 · `rw [nonsing_inv_mul _ hM]`** changes the **goal**: `M⁻¹ * M` becomes `1`. The two must stand next to
each other, inside one pair of parentheses. Placeholders: `M : p×p`, `hM : IsUnit M.det`.

| Before | After |
|---|---|
| `⊢ C (M⁻¹ * M)` | `⊢ C 1` |

**R15 · `rw [mul_nonsing_inv _ hM]`** changes the **goal**: the same for `M * M⁻¹`. In `A * M * M⁻¹` the two are not
next to each other, because this is `(A * M) * M⁻¹`; apply R9 first. Placeholders: as in R14.

| Before | After |
|---|---|
| `⊢ C (M * M⁻¹)` | `⊢ C 1` |

**R16 · `rw [Matrix.one_mul]`** changes the **goal**: the identity on the left disappears. Placeholders:
`A : p×q`.

| Before | After |
|---|---|
| `⊢ C (1 * A)` | `⊢ C A` |

**R17 · `rw [Matrix.mul_one]`** changes the **goal**: the identity on the right disappears. Placeholders:
`A : p×q`.

| Before | After |
|---|---|
| `⊢ C (A * 1)` | `⊢ C A` |

**R18 · `abel`** **closes** an equation that holds by reordering and cancelling `+` and `-` alone, such as
`a - b - (c - b) = a - c`. Every product counts as an unknown, so `A * B * E` and `A * (B * E)` are two
different unknowns: group all products the same way first (R9). Placeholders:
`{A : Type} [AddCommGroup A] (a b c : A)`.

**W3.** `M⁻¹ * (N - M) * K = M⁻¹ * N * K - K` for an invertible `M`: R12, R13, R14, and after R16 both sides are
the same text, so `rw` closes the goal.

```lean-goal
⊢ M⁻¹ * (N - M) * K = M⁻¹ * N * K - K
⊢ (M⁻¹ * N - M⁻¹ * M) * K = M⁻¹ * N * K - K
⊢ M⁻¹ * N * K - M⁻¹ * M * K = M⁻¹ * N * K - K
⊢ M⁻¹ * N * K - 1 * K = M⁻¹ * N * K - K
```

**A shorter route.** Mathlib has the cancellation of this part as one lemma, `Matrix.inv_sub_inv`: if `A` and `B` are
both invertible or both not, then `A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹`. With `hS : IsUnit (S P H R)`, start with
`rw [Matrix.inv_sub_inv (iff_of_true hR.isUnit hS)]`. The skeleton multiplies out by hand because the same steps
return in milestone 4 and in `gainK_eq`.

---

## Part 4 · `info_mul_postCov` (milestone 4)

Statement: `(P⁻¹ + Hᵀ * R⁻¹ * H) * postCov P H R = 1`. Write $K$ for the gain. Multiplying out
$(P^{-1} + H^\top R^{-1} H)(1 - K H)$ gives $P^{-1}$ and three terms of the shape $H^\top \cdots H$. Between them
stands the bracket of milestone 3, so they add up to 0. What is left is $P^{-1} P = 1$. Uses R4, R7–R9, R12–R14, R17
and R18 as well.

**R19 · `rw [Matrix.add_mul]`** changes the **goal**: a sum on the left is multiplied out. Placeholders:
`M N : p×q`, `A : q×r`.

| Before | After |
|---|---|
| `⊢ C ((M + N) * A)` | `⊢ C (M * A + N * A)` |

**R20 · `rw [← Matrix.mul_assoc A]`** changes the **goal**: a product `A * (B * E)` is grouped to the left. Naming
the first factor `A` fixes which product moves; `rw [← Matrix.mul_assoc]` takes the first one it finds.
Placeholders: `A : p×q`, `B : q×r`, `E : r×s`.

| Before | After |
|---|---|
| `⊢ C (A * (B * E))` | `⊢ C (A * B * E)` |

**R21 · `rw [Matrix.mul_zero]`** changes the **goal**: a product with the zero matrix is zero. Placeholders:
`A : p×q`; the `0` before is `q×r`, the `0` after is `p×r`.

| Before | After |
|---|---|
| `⊢ C (A * 0)` | `⊢ C 0` |

**R22 · `rw [Matrix.zero_mul]`** changes the **goal**: the same with the zero matrix on the left. Placeholders:
`A : q×r`.

| Before | After |
|---|---|
| `⊢ C (0 * A)` | `⊢ C 0` |

**R23 · `rw [add_zero]`** changes the **goal**: a summand `0` disappears. Placeholders:
`{A : Type} [AddCommGroup A] (a : A)`.

| Before | After |
|---|---|
| `⊢ C (a + 0)` | `⊢ C a` |

### Worked combinations

**W4: regroup so that a known product appears.** With `h : A * B = N`, `rw [h]` finds nothing in `A * (B * E)`.
R20 first:

```lean-goal
⊢ A * (B * E) = N * E
⊢ A * B * E = N * E
```

**W5: pull common factors out.** To prove such an equation, multiply out **both** sides instead.
`simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]` applies R12, R13 and R9 everywhere, until none
applies. The goal before and after it; `abel` closes the second one:

```lean-goal
⊢ E + A * M * B - (A * N * B + A * M * (N * B)) = E + A * (M - N - M * N) * B
⊢ E + A * (M * B) - (A * (N * B) + A * (M * (N * B))) = E + (A * (M * B) - A * (N * B) - A * (M * (N * B)))
```

---

## Part 5 · `info_inv_eq_postCov`

Statement: `(P⁻¹ + Hᵀ * R⁻¹ * H)⁻¹ = postCov P H R`: adding the information of the reading and inverting gives the
covariance form.

**R24 · `apply inv_eq_right_inv`** changes the **goal**: to show that `N` is the inverse of `M`, show that
`M * N = 1`. With `h : M * N = 1` at hand, `exact inv_eq_right_inv h` closes the goal. The lemma needs no
separate proof that `M` is invertible. Placeholders: `M N : p×p`.

| Before | After |
|---|---|
| `⊢ M⁻¹ = N` | `⊢ M * N = 1` |

**W6: the inverse of a product.** For invertible `M` and `N`, `(M * N)⁻¹ = N⁻¹ * M⁻¹`: R24, then R9 and R20 bring `N`
next to `N⁻¹`, then R15 and R16. A last R15 closes the goal.

```lean-goal
⊢ (M * N)⁻¹ = N⁻¹ * M⁻¹
⊢ M * N * (N⁻¹ * M⁻¹) = 1
⊢ M * (N * (N⁻¹ * M⁻¹)) = 1
⊢ M * (N * N⁻¹ * M⁻¹) = 1
⊢ M * (1 * M⁻¹) = 1
⊢ M * M⁻¹ = 1
```

---

## Part 6 · `gainK_eq`

Statement: `gainK P H R = postCov P H R * Hᵀ * R⁻¹`. A filter that keeps only the information matrix can still get
its gain. Because $K S = P H^\top$, we have $(1 - K H) P H^\top = K S - K H P H^\top = K R$, and $R^{-1}$ on the
right gives $K$. Uses R4, R7–R9 and R13–R17 as well.

**R25 · `rw [Matrix.mul_add] at h`** changes the **context**: a sum on the right is multiplied out in `h`.
Placeholders: `A : p×q`, `M N : q×r`.

| Before | After |
|---|---|
| `h : D (A * (M + N)) ⊢ G` | `h : D (A * M + A * N) ⊢ G` |

**R26 · `rw [add_sub_cancel_left]`** changes the **goal**. The lemma is `a + b - a = b`. The two `a` must be the same
text. Placeholders: `{A : Type} [AddCommGroup A] (a b : A)`.

| Before | After |
|---|---|
| `⊢ C (a + b - a)` | `⊢ C b` |

**W7.** From `h : A * (M + N) = B`, get `B - A * M = A * N`. First R25 at `h`, then `rw [← h]` puts the left side
of `h` in place of `B`, then R26. The last goal is `A * N = A * N`, which `rw` closes by itself.

| After R25 | After `rw [← h]` |
|---|---|
| `h : A * M + A * N = B ⊢ B - A * M = A * N` | `⊢ A * M + A * N - A * M = A * N` |

---

## Part 7 · `postCov_posDef`

Statement: `postCov P H R` is positive definite. This is hard to see from `(1 - K * H) * P`, but by the first theorem
it is the inverse of a sum of a positive definite and a PSD matrix. Uses R1–R3 and R6 as well.

**R27 · `have h := hM.inv`** changes the **context**: it adds `h`. The inverse of a positive definite matrix is
positive definite (`Matrix.PosDef.inv`). To close a goal `M⁻¹.PosDef`, write `exact hM.inv`. Placeholders:
`M : p×p`, `hM : M.PosDef`.

| Before | After |
|---|---|
| `⊢ G` | `h : M⁻¹.PosDef ⊢ G` |

**R28 · `rw [transpose_transpose] at h`** changes the **context**: two transposes cancel. Like R3, `exact`
does not need it. Placeholders: `B : p×q`.

| Before | After |
|---|---|
| `h : D Bᵀᵀ ⊢ G` | `h : D B ⊢ G` |

**W2: the transpose on the left.** R2 gives the shape `B * M * Bᴴ`. For `Aᵀ * M * A`, use it with `B` = `Aᵀ`, then
clean up the last factor with R3 and R28. The clean-up is optional before an `exact` (R3).

| After R2 | After R3 | After R28 |
|---|---|---|
| `h : (Aᵀ * M * Aᵀᴴ).PosSemidef ⊢ (Aᵀ * M * A).PosSemidef` | `h : (Aᵀ * M * Aᵀᵀ).PosSemidef ⊢ (Aᵀ * M * A).PosSemidef` | `h : (Aᵀ * M * A).PosSemidef ⊢ (Aᵀ * M * A).PosSemidef` |

---

## Traps

- Replace `sorry` with `by …` on its own line; leave the `-- END SPEC` line alone. A `by` typed on the marker
  line becomes part of the comment. The milestones already end in `:= by`: there, replace only `sorry`.
- Matrices of different sizes have no common "number" type, so the lemmas for numbers do not apply:
  `rw [mul_assoc]` and `rw [mul_sub]` fail on them with `Did not find an occurrence of the pattern`. Write
  `Matrix.mul_assoc`, `Matrix.mul_sub`. Addition is different: both summands have one size, so the general
  `add_comm` and `add_sub_cancel_left` work.
- `rw [mul_inv_cancel]` and `rw [mul_inv_cancel₀]` do not find `R * R⁻¹`: matrices are neither a group nor a field.
  Use R14 and R15. They want `IsUnit M.det`; with `hP.isUnit` you get `Application type mismatch` (R8).
- Keep `S` folded. After `rw [S]`, `(S P H R)⁻¹` is `(H * P * Hᵀ + R)⁻¹`, and `rw [nonsing_inv_mul _ hS]` with
  `hS : IsUnit (S P H R).det` no longer finds its pattern. In milestone 3 go the other way: write `H * P * Hᵀ` as
  `S P H R - R`.
- In milestone 4, `rw [gainK]` unfolds every copy. If you do it first, milestone 2 finds no
  `P⁻¹ * gainK P H R`. Use milestone 2 first, then unfold the copy that is left.
- `rw [mul_nonsing_inv _ hS]` finds nothing in `R⁻¹ * S P H R * (S P H R)⁻¹`, which is grouped
  `(R⁻¹ * S P H R) * (S P H R)⁻¹`. Apply R9 first.
- `ring` needs a commutative `*` and makes no progress here. `noncomm_ring` stops with products grouped in two
  different ways. `abel` alone fails for the same reason if `Matrix.mul_assoc` is missing from the `simp only`.
- Mathlib has `PosDef.add_posSemidef` but no `PosSemidef.add_posDef`. When the positive definite summand is on
  the right, swap first (R5).
- `R⁻¹` is an m×m matrix, and the goal has `Hᵀ` on its left. `mul_mul_conjTranspose_same H` is a type mismatch there:
  the `B` of R2 is the **left** factor, `Hᵀ` (W2).
- "Positive definite" is needed for `P`, not only PSD. With 1×1 matrices `P = 0`, `H = R = 1`, Lean's `P⁻¹` is `0`, so
  the left side of the first theorem is `(0 + 1)⁻¹ = 1`, while `postCov` is `0`. A state that is known exactly has
  no information matrix.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| positive definite → PSD | `hM.posSemidef` | R1 |
| `B M Bᴴ` is PSD | `have h := hM.mul_mul_conjTranspose_same B` | R2 |
| `ᴴ → ᵀ` over ℝ, `Bᵀᵀ → B` | `rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at h` | R3, R28 |
| unfold a definition | `rw [name]` / `rw [name] at h` | R4 |
| swap two summands | `rw [add_comm]` | R5 |
| positive definite + PSD | `exact hM.add_posSemidef hN` | R6 |
| positive definite → `IsUnit M.det` | `have h := hM.isUnit`, then `rw [isUnit_iff_isUnit_det] at h` | R7, R8 |
| inverse of positive definite | `hM.inv` | R27 |
| group a product to the right / left | `rw [Matrix.mul_assoc]` / `rw [← Matrix.mul_assoc A]` | R9, R20 |
| `M⁻¹ * M → 1` / `M * M⁻¹ → 1` | `rw [nonsing_inv_mul _ hM]` / `rw [mul_nonsing_inv _ hM]` | R14, R15 |
| `M⁻¹ * (M * A) → A` | `rw [nonsing_inv_mul_cancel_left _ _ hM]` | R10 |
| drop an identity matrix | `rw [Matrix.one_mul]` / `rw [Matrix.mul_one]` | R16, R17 |
| drop zeros | `rw [Matrix.mul_zero, Matrix.zero_mul, add_zero]` | R21–R23 |
| `a + b - b → a` / `a + b - a → b` | `rw [add_sub_cancel_right]` / `rw [add_sub_cancel_left]` | R11, R26 |
| multiply out one place | `rw [Matrix.mul_sub]`, `Matrix.sub_mul`, `Matrix.add_mul`, `Matrix.mul_add` | R12, R13, R19, R25 |
| multiply out everywhere | `simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]` | W5 |
| cancel and reorder `+`, `-` | `abel` | R18 |
| `M⁻¹ = N` | `apply inv_eq_right_inv`, then prove `M * N = 1` | R24 |
| see the state | infoview | |
