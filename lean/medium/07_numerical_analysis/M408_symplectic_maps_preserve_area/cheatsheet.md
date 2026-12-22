# M408 · Symplectic maps preserve area: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** matrices acting on vectors (`*ᵥ`), the 2×2
determinant, linear maps (`→ₗ[ℝ]`), area as Lebesgue measure (`volume`), and its values in `ENNReal = [0, ∞]`.

The oscillator is `q' = p`, `p' = -ω²q`: `q` is the position, `p` the momentum, `ω` the angular frequency, `h`
the time step. A state is a vector `x` with `x 0 = q` and `x 1 = p`, so a set of states is a region of the plane.

| Method | One step `(q, p) ↦ (q₁, p₁)` | det |
|---|---|---|
| explicit Euler | `q₁ = q + h p`, `p₁ = p - h ω² q` | `1 + h²ω²` |
| symplectic Euler | `p₁ = p - h ω² q` first, then `q₁ = q + h p₁` | `1` |
| Störmer–Verlet | `p½ = p - (h/2) ω² q`, then `q₁ = q + h p½`, then `p₁ = p½ - (h/2) ω² q₁` | `1` |

In the plane, a linear map is *symplectic* exactly when its determinant is 1. It then keeps every area.
[M122](../M122_harmonic_oscillator_euler_vs_symplectic_euler/) looks at the energy of the first two methods;
this problem looks at the area.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`/`have`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin 2 → ℝ` | vectors with two real components, `x 0` and `x 1` |
| `![a, b]` | the vector with components `a` and `b` |
| `Matrix (Fin 2) (Fin 2) ℝ`, `!![a, b; c, d]` | real 2×2 matrices; the matrix with rows `a b` and `c d` |
| `M *ᵥ x` | matrix `M` times column vector `x` (`Matrix.mulVec`) |
| `v ⬝ᵥ w` | the dot product of two vectors |
| `M.det`, `LinearMap.det f` | the determinant of a matrix, and of a linear map |
| `(Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ` | the type of real-linear maps from the plane to itself |
| `toLin' M` | the linear map `x ↦ M *ᵥ x` |
| `⇑f` | the linear map `f` used as a plain function |
| `f '' S` | the image `{f x \| x ∈ S}` of the set `S` |
| `volume S` | the area of `S` (Lebesgue measure on `Fin 2 → ℝ`), a value in `ENNReal` |
| `ENNReal`, `⊤` | the numbers in `[0, ∞]`; `⊤` is `∞` |
| `ENNReal.ofReal r` | the real `r` as an `ENNReal` (negative `r` becomes `0`) |
| `(fun i => i) ⟨0, ⋯⟩` | the index `0`, printed this way after `fin_cases` |
| `vecHead x`, `vecHead (vecTail x)` | `simp`'s names for `x 0` and `x 1` (W1) |

---

## Part 1 · `steps_are_matrices`

Statement: each of the three step functions is `x ↦ M *ᵥ x` for its matrix `M`. These are three equations
between functions, so compare them at a state `x` and a component `i`.

**R1 · `ext x i`** changes the **goal and the context**: two functions are equal when they agree at every
argument, and two vectors are equal when every component is. Placeholders:
`(f g : (Fin 2 → ℝ) → Fin 2 → ℝ)`. Follow it with `fin_cases i` (TACTIC_STATES).

| Before | After |
|---|---|
| `⊢ f = g` | `x : Fin 2 → ℝ, i : Fin 2 ⊢ f x i = g x i` |

`simp` applies R2–R6 in one call when you pass it the names of the step, the matrix, and R4–R6.

**R2 · `simp only [d]`** changes the **goal**: it replaces a defined name by its body and inlines every `let`.
Placeholders: `d x` defined as `let s := x 0 + x 1; ![s, 2 * s]`.

| Before | After |
|---|---|
| `⊢ P (d x)` | `⊢ P ![x 0 + x 1, 2 * (x 0 + x 1)]` |

**R3 · component of a literal** changes the **goal**. `simp` uses the `Matrix.cons_val_…` lemmas for this.
Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (![a, b] 1)` | `⊢ P b` |

**R4 · `Matrix.mulVec`** changes the **goal**: component `i` of `M *ᵥ x` becomes row `i` of `M` dotted with `x`.
Placeholders: `(M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) (i : Fin 2)`.

| Before | After |
|---|---|
| `⊢ P ((M *ᵥ x) i)` | `⊢ P ((fun j => M i j) ⬝ᵥ x)` |

**R5 · `dotProduct`** changes the **goal**: a dot product becomes a sum. Placeholders: `(v w : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (v ⬝ᵥ w)` | `⊢ P (∑ i, v i * w i)` |

**R6 · `Fin.sum_univ_two`** changes the **goal**: a sum over `Fin 2` becomes two terms. Placeholders:
`(f : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1)` |

**W1: a map given by formulas is a matrix.** `mix a x` is `![s, a * s]` with `s = x 0 + a * x 1`, and
`mixMat a = !![1, a; a, a ^ 2]`. After `ext x i; fin_cases i`,
`simp [mix, mixMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]` closes component 0. In component 1 it leaves a
polynomial identity for `ring`:

```lean-goal
⊢ a * (x 0 + a * x 1) = a * x 0 + a ^ 2 * x 1
```

With only `simp [mix, mixMat]` the right side is stuck in `simp`'s own names, and `ring` fails:

```lean-goal
⊢ a * (x 0 + a * x 1) = a * vecHead x + a ^ 2 * vecHead (vecTail x)
```

Pass R4–R6 from the start, or unfold the names afterwards with `simp [vecHead, vecTail]`.

---

## Part 2 · `step_dets`

Statement: the determinants of the three matrices are `1 + h²ω²`, `1` and `1`.

**R7 · `rw [Matrix.det_fin_two_of]`** changes the **goal**. The lemma is
`!![a, b; c, d].det = a * d - b * c`. It needs the literal `!![…]` in the goal, so first replace the matrix name
with `rw [name]`. Placeholders: `(a b c d : ℝ)`.

| Before | After |
|---|---|
| `⊢ P !![a, b; c, d].det` | `⊢ P (a * d - b * c)` |

**W2: `rw [mixMat]`, R7, `ring`** on `(mixMat a).det = 0`:

```lean-goal
⊢ (mixMat a).det = 0
⊢ !![1, a; a, a ^ 2].det = 0
⊢ 1 * a ^ 2 - a * a = 0
```

---

## Part 3 · `area_image_mulVec`

Statement: for every matrix `M` and every set `S`, the image of `S` under `x ↦ M *ᵥ x` has area `|det M|` times
the area of `S`. Mathlib has this for linear maps, so translate the matrix into its linear map `toLin' M`.

**R8 · `rw [← LinearMap.det_toLin' M]`** changes the **goal**. The lemma is
`LinearMap.det (toLin' M) = M.det`; right to left it turns a matrix determinant into that of the linear map.
Placeholders: `(M : Matrix (Fin 2) (Fin 2) ℝ)`.

| Before | After |
|---|---|
| `⊢ P M.det` | `⊢ P (LinearMap.det (toLin' M))` |

**R9 · `Measure.addHaar_image_linearMap volume f S`** is the scaling theorem; `have hf := …` changes the
**context**. `S` need not be measurable and `f` need not be invertible. (*Haar measure* means
translation-invariant; `volume` is one.) Placeholders:
`(f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (S : Set (Fin 2 → ℝ))`.

| Before | After |
|---|---|
| `⊢ G` | `hf : volume (⇑f '' S) = ENNReal.ofReal \|LinearMap.det f\| * volume S ⊢ G` |

**R10 · `toLin' M` as a function is `fun x => M *ᵥ x`** by unfolding definitions. `change` shows it by restating
the **goal**. `exact` checks up to unfolding too, so you can hand it R9 with `f := toLin' M` directly; `rw` cannot,
because it compares text. Placeholders: `(M : Matrix (Fin 2) (Fin 2) ℝ)`.

| Before | After |
|---|---|
| `⊢ P fun x => M *ᵥ x` | `⊢ P ⇑(toLin' M)` |

**W3: `(q, p) ↦ (2q, 3p)` multiplies area by 6.** Use R9 as a rewrite, R8 left to right, then R7 and `norm_num`:

```lean-goal
⊢ volume (⇑(toLin' !![2, 0; 0, 3]) '' S) = ENNReal.ofReal 6 * volume S
⊢ ENNReal.ofReal |LinearMap.det (toLin' !![2, 0; 0, 3])| * volume S = ENNReal.ofReal 6 * volume S
⊢ ENNReal.ofReal |!![2, 0; 0, 3].det| * volume S = ENNReal.ofReal 6 * volume S
⊢ ENNReal.ofReal |2 * 3 - 0 * 0| * volume S = ENNReal.ofReal 6 * volume S
```

---

## Part 4 · `symplectic_steps_preserve_area`

Statement: symplectic Euler and Störmer–Verlet map every set `S` to a set of the same area. No new mathematics:
chain the three theorems above, then remove a factor 1.

**R11 · `rw [t.2.1]`** changes the **goal**: a conjunct of a proved statement can be used directly in `rw`.
For `t : A ∧ B ∧ C`, the parts are `t.1`, `t.2.1` and `t.2.2`. When `t` is a theorem with arguments, apply it
first: `(thm u v).2.1`. Placeholders: `(t : a = a' ∧ b = b' ∧ c = c')`.

| Before | After |
|---|---|
| `⊢ P b` | `⊢ P b'` |

**R12 · `rw [abs_one]`, `rw [ENNReal.ofReal_one]`, `rw [one_mul]`** change the **goal**: `|1| = 1`, then
`ENNReal.ofReal 1 = 1`, then `1 * a = a`. Placeholders: `(a : ENNReal)`.

| Before | After `abs_one` | After `ENNReal.ofReal_one` | After `one_mul` |
|---|---|---|---|
| `⊢ P (ENNReal.ofReal \|1\| * a)` | `⊢ P (ENNReal.ofReal 1 * a)` | `⊢ P (1 * a)` | `⊢ P a` |

---

## Part 5 · `euler_step_inflates_area`

Statement: for `ω ≠ 0`, `h ≠ 0` and a set `S` of nonzero, finite area, one explicit Euler step makes the area
strictly larger. The factor is `1 + h²ω² > 1`. Both conditions on `S` are needed: `c * 0 = 0` and `c * ∞ = ∞`.

**R13 · `positivity`** **closes** a goal `0 < e` or `0 ≤ e` by looking at how `e` is built. For an even power
`a ^ 2` it proves `0 < a ^ 2` when it finds `a ≠ 0` in the context. It cannot prove `0 < a - b`. Placeholders:
`(a b : ℝ)`.

| Before | After |
|---|---|
| `ha : a ≠ 0, hb : b ≠ 0 ⊢ 0 < a ^ 2 * b ^ 2` | no goals |

**R14 · `rw [abs_of_pos ha]`** changes the **goal**. The lemma is `0 < a → |a| = a`. Write
`abs_of_pos (by linarith)` to prove `0 < a` on the spot from facts in the context. Placeholders:
`(a : ℝ) (ha : 0 < a)`.

| Before | After |
|---|---|
| `⊢ P \|a\|` | `⊢ P a` |

**R15 · `rw [ENNReal.one_lt_ofReal]`** changes the **goal**: `1 < ENNReal.ofReal r` is the same as `1 < r`. The
result is an inequality in `ℝ`, where `linarith` works. `linarith` closes a linear inequality that follows from
the hypotheses; it treats a product such as `h ^ 2 * ω ^ 2` as one unknown. Placeholders:
`(r : ℝ) (hr : 0 < r)`.

| Before | After |
|---|---|
| `⊢ 1 < ENNReal.ofReal (1 + r)` | `⊢ 1 < 1 + r` |

**R16 · `have h2 := ENNReal.mul_lt_mul_left h0 hfin h1`, then `rw [one_mul] at h2`** change the **context**. The
lemma is `a ≠ 0 → a ≠ ⊤ → b < c → b * a < c * a`: multiply a strict inequality on the right by `a`. With `b = 1`,
the left side `1 * a` is then tidied inside `h2`. Placeholders: `(a c : ENNReal)`.

| Before | After `have` | After `rw … at h2` |
|---|---|---|
| `h1 : 1 < c ⊢ a < c * a` | `h1 : 1 < c, h2 : 1 * a < c * a ⊢ a < c * a` | `h1 : 1 < c, h2 : a < c * a ⊢ a < c * a` |

---

## Traps

- `simp` with only your definitions rewrites `x 0` on one side to `vecHead x`, and `ring` then fails (W1).
- `rw [Matrix.det_fin_two_of]` needs the literal in the goal. On `(eulerMat ω h).det` it finds nothing; unfold the
  name first.
- `volume S` is an `ENNReal`, not a real. `linarith` and `ring` for real numbers do not apply there; move to `ℝ`
  first (R15).
- In `ENNReal`, `1 < c` does not give `a < c * a` for free: it is false for `a = 0` and for `a = ⊤` (R16).
- `ENNReal.mul_lt_mul_left` puts the common factor `a` on the **right** of both products.
- After `rw [steps_are_matrices …]` the image is taken under `fun x => M *ᵥ x`, exactly the left side of
  `area_image_mulVec`. Rewrite in that order.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| equation of vector-valued functions → components | `ext x i; fin_cases i` | R1 |
| evaluate components of `![…]` and `M *ᵥ x` | `simp [names, Matrix.mulVec, dotProduct, Fin.sum_univ_two]` | R2–R6 |
| `vecHead x` in the goal | `simp [vecHead, vecTail]`, or pass R4–R6 | W1 |
| 2×2 determinant | `rw [name, Matrix.det_fin_two_of]; ring` | R7 |
| matrix det → linear-map det | `rw [← LinearMap.det_toLin' M]` | R8 |
| area of a linear image | `Measure.addHaar_image_linearMap volume f S` | R9, R10 |
| use one conjunct of a theorem | `rw [(thm u v).2.1]` | R11 |
| drop `ENNReal.ofReal \|1\| *` | `rw [abs_one, ENNReal.ofReal_one, one_mul]` | R12 |
| `0 < a ^ 2 * b ^ 2` from `a ≠ 0`, `b ≠ 0` | `positivity` | R13 |
| drop an absolute value | `rw [abs_of_pos (by linarith)]` | R14 |
| `1 < ENNReal.ofReal r` | `rw [ENNReal.one_lt_ofReal]; linarith` | R15 |
| multiply `1 < c` by `a` in `ENNReal` | `have h2 := ENNReal.mul_lt_mul_left h0 hfin h1; rw [one_mul] at h2` | R16 |
| see the state | infoview | |
