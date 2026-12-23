# M370 · SE(3) inverse, and rigid motions preserve geometry: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** rotations as elements of Mathlib's
`Matrix.specialOrthogonalGroup`, the cast from that group to matrices, and the lemmas that move a matrix
through `*ᵥ`, `ᵥ*` and `⬝ᵥ`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. A bracket such as `[Group G]` is a requirement on `G` (a *type
  class*). Each entry says which familiar types meet it.
- With `open Matrix` (the exercise has it) you can drop the prefix: `mulVec_add` is `Matrix.mulVec_add`.

## Reading the goals

| You see | It means |
|---|---|
| `Fin 3 → ℝ` | a point or vector in 3-D: a function giving its three coordinates |
| `specialOrthogonalGroup (Fin 3) ℝ` | SO(3): the real 3×3 matrices `M` with `Mᵀ * M = 1` and `M.det = 1` (rotations) |
| `A.R : ↥(specialOrthogonalGroup …)` | an element of SO(3): a matrix bundled with a proof that it is in SO(3) |
| `↑A.R` | the plain matrix inside `A.R` |
| `↑A.R⁻¹` | the matrix of the **group** inverse: first `A.R⁻¹` in SO(3), then the cast |
| `(↑A.R)⁻¹` | the **matrix** inverse of `↑A.R`. The exercise never uses it (see Traps) |
| `M *ᵥ v` | matrix `M` times column vector `v` |
| `v ᵥ* M` | row vector `v` times matrix `M` |
| `v ⬝ᵥ w` | the dot product, a real number |
| `M *ᵥ N *ᵥ v` | `M *ᵥ (N *ᵥ v)` |
| `N *ᵥ v ⬝ᵥ K *ᵥ w` | `(N *ᵥ v) ⬝ᵥ (K *ᵥ w)`: `*ᵥ` and `ᵥ*` bind tighter than `⬝ᵥ` |
| `Mᵀ`, `M.det` | the transpose and the determinant |

---

## Part 1 · `inv_act_act`

Statement: `A.inv.act (A.act x) = x`. Moving a point by `A` and then by `A.inv` brings it back. After
unfolding, everything rests on one matrix fact, `R⁻¹R = 1`.

### Adding facts and unfolding

**R1 · `have h : T := proof`** changes the **context**: it adds `h`. The goal stays the same. Placeholders:
`(T G : Prop)`. If you write it as `have h : T := by …`, indent the proof lines further than `have`.

| Before | After |
|---|---|
| `⊢ G` | `h : T ⊢ G` |

**R2 · `simp only [S.f, S.g]`** changes the **goal**: it replaces the named definitions by their bodies, and
reads off a field of an explicit structure value (the first field of `⟨p, q⟩` becomes `p`). Placeholders: a
structure `Line` with fields `a b : ℝ`, `l.eval x := l.a * x + l.b` and `l.swap := ⟨l.b, l.a⟩`.

| Before | After |
|---|---|
| `⊢ P (l.swap.eval x)` | `⊢ P (l.b * x + l.a)` |

### The group law seen through the cast

SO(3) is a `Submonoid` of the matrices (a subset closed under `*` that contains `1`), and its elements form a
group. The group lemmas speak about elements of SO(3); your goal speaks about their matrices.

**R3 · `rw [← Submonoid.coe_mul]`** changes the **goal**. The lemma is `↑(a * b) = ↑a * ↑b`, and right to left
it moves `*` inside the cast, so a group lemma can apply. Placeholders:
`{M : Type} [Monoid M] (S : Submonoid M) (a b : S)`. Here `M` has an associative `*` with a `1`; square
matrices qualify, with `S` the group SO(3).

| Before | After |
|---|---|
| `⊢ P (↑a * ↑b)` | `⊢ P ↑(a * b)` |

**R4 · `rw [inv_mul_cancel]`** changes the **goal**. The lemma is `a⁻¹ * a = 1`. Placeholders:
`{G : Type} [Group G] (a : G)`. SO(3) is a group; the type of all matrices is not.

| Before | After |
|---|---|
| `⊢ P (a⁻¹ * a)` | `⊢ P 1` |

**R6 · `rw [Submonoid.coe_one]`** changes the **goal**: the cast of the group's `1` is the `1` of `M` (the
identity matrix). When this is all that is left, `rfl` also closes the goal. Placeholders: as in R3.

| Before | After |
|---|---|
| `⊢ P ↑1` | `⊢ P 1` |

### Matrix times vector

**R7 · `rw [mulVec_add]`** changes the **goal**: a matrix distributes over a sum of vectors. Placeholders for
R7–R10: `(M N : Matrix (Fin 3) (Fin 3) ℝ) (v w : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (M *ᵥ (v + w))` | `⊢ P (M *ᵥ v + M *ᵥ w)` |

**R9 · `rw [mulVec_mulVec]`** changes the **goal**: two matrices applied one after the other become one
product matrix.

| Before | After |
|---|---|
| `⊢ P (M *ᵥ N *ᵥ v)` | `⊢ P ((M * N) *ᵥ v)` |

**R10 · `rw [one_mulVec]`** changes the **goal**: the identity matrix does nothing to a vector.

| Before | After |
|---|---|
| `⊢ P (1 *ᵥ v)` | `⊢ P v` |

### Cancelling a translation

**R11 · `rw [add_neg_cancel_right]`** changes the **goal**. The lemma is `a + b + -b = a`. Placeholders:
`{V : Type} [AddGroup V] (a b : V)`. Here `V` has `+`, `0` and `-`; the vectors `Fin 3 → ℝ` qualify.

| Before | After |
|---|---|
| `⊢ P (a + b + -b)` | `⊢ P a` |

**W1: the matrix fact for a cast inverse.** `U` is an element of `orthogonalGroup (Fin 2) ℝ`. Apply R3, R4, R6:

```lean-goal
⊢ ↑U⁻¹ * ↑U = 1
⊢ ↑(U⁻¹ * U) = 1
⊢ ↑1 = 1
```

**W2: using that fact on vectors.** With `h : ↑U⁻¹ * ↑U = 1`, apply R7, R9, `rw [h]`, R10:

```lean-goal
⊢ ↑U⁻¹ *ᵥ (↑U *ᵥ v + w) = v + ↑U⁻¹ *ᵥ w
⊢ ↑U⁻¹ *ᵥ ↑U *ᵥ v + ↑U⁻¹ *ᵥ w = v + ↑U⁻¹ *ᵥ w
⊢ (↑U⁻¹ * ↑U) *ᵥ v + ↑U⁻¹ *ᵥ w = v + ↑U⁻¹ *ᵥ w
⊢ 1 *ᵥ v + ↑U⁻¹ *ᵥ w = v + ↑U⁻¹ *ᵥ w
```

---

## Part 2 · `act_inv_act`

Statement: `A.act (A.inv.act y) = y`. This is the other order, so the matrix fact is `RR⁻¹ = 1`. It uses R1–R3,
R6, R7, R9 and R10 from Part 1, plus three new entries.

**R5 · `rw [mul_inv_cancel]`** changes the **goal**. The lemma is `a * a⁻¹ = 1`. Placeholders:
`{G : Type} [Group G] (a : G)`.

| Before | After |
|---|---|
| `⊢ P (a * a⁻¹)` | `⊢ P 1` |

**R8 · `rw [mulVec_neg]`** changes the **goal**: the minus sign moves out of the product. Placeholders:
`(M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (M *ᵥ -v)` | `⊢ P (-(M *ᵥ v))` |

**R12 · `rw [neg_add_cancel_right]`** changes the **goal**. The lemma is `a + -b + b = a`. Placeholders:
`{V : Type} [AddGroup V] (a b : V)`.

| Before | After |
|---|---|
| `⊢ P (a + -b + b)` | `⊢ P a` |

---

## Part 3 · `act_dotProduct_act`

Statement: `(A.act x - A.act o) ⬝ᵥ (A.act y - A.act o) = (x - o) ⬝ᵥ (y - o)`. With `x = y` this says that
squared lengths are preserved; with `x ≠ y` it adds angles. The translation cancels in each displacement, and
`RᵀR = 1` removes the rotation. It uses R1 and R2 again.

### Orthogonality out of the subtype

**R13 · `have hU := U.property`** changes the **context**: it adds the membership proof that an element of a
subtype carries. Placeholders: `{M : Type} [Monoid M] (S : Submonoid M) (U : S) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hU : ↑U ∈ S ⊢ G` |

**R14 · `rw [mem_specialOrthogonalGroup_iff] at h`** changes the **context**: membership in SO(3) becomes
membership in O(3), the orthogonal matrices, and `det = 1`. Placeholders:
`(M : Matrix (Fin 3) (Fin 3) ℝ) (G : Prop)`.

| Before | After |
|---|---|
| `h : M ∈ specialOrthogonalGroup (Fin 3) ℝ ⊢ G` | `h : M ∈ orthogonalGroup (Fin 3) ℝ ∧ M.det = 1 ⊢ G` |

**R15 · `rw [mem_orthogonalGroup_iff'] at h`** changes the **context**: membership in O(3) becomes an
equation. Take the half you need with `h.1`. Placeholders:
`(M : Matrix (Fin 3) (Fin 3) ℝ) (Q G : Prop)`.

| Before | After |
|---|---|
| `h : M ∈ orthogonalGroup (Fin 3) ℝ ∧ Q ⊢ G` | `h : Mᵀ * M = 1 ∧ Q ⊢ G` |

### Displacements

**R16 · `rw [add_sub_add_right_eq_sub]`** changes the **goal**. The lemma is `a + c - (b + c) = a - b`.
Placeholders: `{V : Type} [AddGroup V] (a b c : V)`; `Fin 3 → ℝ` qualifies.

| Before | After |
|---|---|
| `⊢ P (a + c - (b + c))` | `⊢ P (a - b)` |

**R17 · `rw [← mulVec_sub]`** changes the **goal**. The lemma is `M *ᵥ (v - w) = M *ᵥ v - M *ᵥ w`, and right to
left it factors the matrix out. Placeholders: `(M : Matrix (Fin 3) (Fin 3) ℝ) (v w : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (M *ᵥ v - M *ᵥ w)` | `⊢ P (M *ᵥ (v - w))` |

**R21 · `rw [hd]` with a `∀` fact** changes the **goal**. For `hd : ∀ x, f x = g x`, Lean picks `x` from the
first match and rewrites that instance only. Use `rw [hd, hd]` for two different instances. Placeholders:
`(f g : ℝ → ℝ) (a b : ℝ) (P : ℝ → ℝ → Prop)`.

| Before | After `rw [hd]` | After `rw [hd]` again |
|---|---|---|
| `⊢ P (f a) (f b)` | `⊢ P (g a) (f b)` | `⊢ P (g a) (g b)` |

### Dot products

**R18 · `rw [dotProduct_mulVec]`** changes the **goal**: the matrix on the right vector moves to the left
vector. Placeholders for R18–R20: `(M N : Matrix (Fin 3) (Fin 3) ℝ) (v w : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (v ⬝ᵥ M *ᵥ w)` | `⊢ P (v ᵥ* M ⬝ᵥ w)` |

**R19 · `rw [vecMul_mulVec]`** changes the **goal**: a matrix applied on the left of `v`, then one on the
right, become one product. The first is transposed.

| Before | After |
|---|---|
| `⊢ P ((M *ᵥ v) ᵥ* N)` | `⊢ P (v ᵥ* (Mᵀ * N))` |

**R20 · `rw [vecMul_one]`** changes the **goal**: the identity matrix does nothing to a row vector.

| Before | After |
|---|---|
| `⊢ P (v ᵥ* 1)` | `⊢ P v` |

**W3: two matrices meet inside a dot product.** `N` and `K` are 2×2 with `h : Nᵀ * K = 1`. Apply R18, R19,
`rw [h]`, then R20:

```lean-goal
⊢ N *ᵥ v ⬝ᵥ K *ᵥ w = v ⬝ᵥ w
⊢ (N *ᵥ v) ᵥ* K ⬝ᵥ w = v ⬝ᵥ w
⊢ v ᵥ* (Nᵀ * K) ⬝ᵥ w = v ⬝ᵥ w
⊢ v ᵥ* 1 ⬝ᵥ w = v ⬝ᵥ w
```

---

## Traps

- **Typing a cast.** `↑` is how the infoview prints a cast. When you state a fact, write the type instead:
  `(A.R : Matrix (Fin 3) (Fin 3) ℝ)` prints as `↑A.R`. The three matrix facts of this exercise are typed like
  this (the first two spell out the group inverse, see the next trap):

  ```lean
  -- ↑A.R⁻¹ * ↑A.R = 1
  ((A.R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
    * (A.R : Matrix (Fin 3) (Fin 3) ℝ) = 1
  -- ↑A.R * ↑A.R⁻¹ = 1
  (A.R : Matrix (Fin 3) (Fin 3) ℝ)
    * ((A.R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = 1
  -- (↑A.R)ᵀ * ↑A.R = 1
  (A.R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (A.R : Matrix (Fin 3) (Fin 3) ℝ) = 1
  ```

  Typed with bare arrows, `(↑A.R)ᵀ * ↑A.R = 1` is an error (`failed to synthesize instance … HMul`).
- **Two inverses, and three ways to type them.** Check what the infoview shows for your `h`:

  | You type | Infoview shows | What it is |
  |---|---|---|
  | `((A.R⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)` | `↑A.R⁻¹` | the matrix of the group inverse: **the one you need** |
  | `(A.R⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)` | `(↑A.R)⁻¹` | cast first, then the *matrix* inverse. R3 fails on it |
  | `↑A.R⁻¹ * ↑A.R = 1` | `A.R⁻¹ * A.R = 1` | no cast at all: an equation in the group SO(3) |

  Lean accepts the last one without an error, and R4 even proves it. But it says nothing about matrices, so
  the later `rw [h]` fails with `Did not find an occurrence of the pattern`. The same happens with
  `↑A.R * ↑A.R⁻¹ = 1`.
- There is no `Matrix.specialOrthogonalGroup.coe_inv`. Go through the group law instead (R3–R6).
- `rw [h]` with `h : ↑A.R⁻¹ * ↑A.R = 1` needs that product in the goal. In `↑A.R⁻¹ *ᵥ ↑A.R *ᵥ x` there is no
  matrix product yet: use R9 first.
- `rw [mulVec_mulVec]` fixes `M`, `N` and `v` at the first match. If the pattern also occurs on another vector,
  use it once more. The same holds for `one_mulVec`.
- `mem_orthogonalGroup_iff` (no prime) gives `M * Mᵀ = 1`. The dot product needs `Mᵀ * M = 1`: use the primed
  one (R15).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add a fact | `have h : T := by …` | R1 |
| state a fact about `↑A.R` | `(A.R : Matrix (Fin 3) (Fin 3) ℝ)` | Traps |
| unfold definitions | `simp only [SE3.act, SE3.inv]` | R2 |
| `↑a * ↑b → ↑(a * b)` | `rw [← Submonoid.coe_mul]` | R3 |
| `a⁻¹ * a → 1` / `a * a⁻¹ → 1` | `rw [inv_mul_cancel]` / `rw [mul_inv_cancel]` | R4, R5 |
| `↑1 → 1` | `rw [Submonoid.coe_one]` | R6 |
| `M` over `+` / past `-` | `rw [mulVec_add]` / `rw [mulVec_neg]` | R7, R8 |
| two matrices on a vector → one | `rw [mulVec_mulVec]` | R9 |
| drop the identity matrix | `rw [one_mulVec]` / `rw [vecMul_one]` | R10, R20 |
| `a + b + -b → a` / `a + -b + b → a` | `rw [add_neg_cancel_right]` / `rw [neg_add_cancel_right]` | R11, R12 |
| `Mᵀ * M = 1` for a rotation | `have hU := U.property`, then `rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff'] at hU` | R13–R15 |
| `a + c - (b + c) → a - b` | `rw [add_sub_add_right_eq_sub]` | R16 |
| factor `M` out of a difference | `rw [← mulVec_sub]` | R17 |
| use a `∀` fact at two places | `rw [hd, hd]` | R21 |
| matrix across a dot product | `rw [dotProduct_mulVec, vecMul_mulVec]` | R18, R19 |
| see the state | infoview | |
