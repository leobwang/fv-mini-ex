# M401 · Velocity projection is Gauss's principle of least constraint: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** algebra with sums over all indices (`Finset.sum`),
the sign of such a sum, and orthogonality with respect to masses.

## How to read an entry

Each entry is one tactic or one lemma used with `rw` or `apply`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`.
- `Q` is any goal: the step changes a hypothesis and leaves the goal alone.
- `{n : ℕ}` is the number of coordinates, and `f g : Fin n → ℝ` are vectors of `n` real numbers.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

To start, replace the `sorry` under a theorem by `by` and write the tactics on indented lines below it.

## Reading the goals

| You see | It means |
|---|---|
| `m i` | the mass that belongs to velocity coordinate `i`, > 0 |
| `J` | the constraint row; `u` is admissible when `∑ i, J i * u i = 0` |
| `vproj m J v` | the admissible velocity that the solver returns for `v` |
| `KEw m u` | the kinetic energy of `u`; `KEw m (a - b)` acts as a squared distance between `a` and `b` |
| `(∑ k, J k * v k) / ∑ k, J k ^ 2 / m k` | the size α of the impulse. The last `/ m k` is inside the second sum |
| `∑ i, f i` | the sum over all `i : Fin n`; the name of `i` does not matter, and Lean may print `x` |
| `i ∈ Finset.univ` | true for every `i`: `Finset.univ` is the set of all indices |
| `(u - v) i` | coordinate `i` of the vector `u - v`, equal to `u i - v i` (R11) |
| `0 i` | the zero vector at `i`, equal to the number `0` (R2) |

The model has one constraint and a diagonal mass matrix. The constraint is two-sided (`= 0`): the impulse may
push or pull, unlike at a contact. Only velocities appear, so nothing is said about drift of the positions.

---

## Part 1 · `vproj_admissible`

Statement: the corrected velocity satisfies the constraint, `∑ i, J i * vproj m J v i = 0`. The impulse size has
a denominator, so first prove that the denominator is not 0. That is the place where `J ≠ 0` is used.

### A sum with one positive term

**R1 · `obtain ⟨i, hi⟩ := Function.ne_iff.mp h`** changes the **context**. The lemma is
`Function.ne_iff : f ≠ g ↔ ∃ a, f a ≠ g a`; `.mp` takes it from left to right, and `obtain` names the index and
its property. Placeholders: `{n : ℕ} (f : Fin n → ℝ) (Q : Prop)`.

| Before | After |
|---|---|
| `h : f ≠ 0 ⊢ Q` | `i : Fin n, hi : f i ≠ 0 i ⊢ Q` |

**R2 · `rw [Pi.zero_apply] at hi`** changes the **context**: the zero vector at `i` becomes the number `0`.
Placeholders: `(f : Fin n → ℝ) (i : Fin n) (Q : Prop)`.

| Before | After |
|---|---|
| `hi : f i ≠ 0 i ⊢ Q` | `hi : f i ≠ 0 ⊢ Q` |

**R3 · `apply Finset.sum_pos'`** changes the **goal list**. The lemma says that a sum is > 0 when every term is
≥ 0 and some term is > 0. Start the first goal with `intro i _` and the second with
`refine ⟨j, Finset.mem_univ j, ?_⟩`, where `j` is the index of the positive term.
Placeholders: `(f : Fin n → ℝ) (j : Fin n)`.

| | State |
|---|---|
| Before | `⊢ 0 < ∑ i, f i` |
| After, goal 1 | `⊢ ∀ i ∈ Finset.univ, 0 ≤ f i` |
| goal 1 after `intro i _` | `i : Fin n ⊢ 0 ≤ f i` |
| After, goal 2 | `⊢ ∃ i ∈ Finset.univ, 0 < f i` |
| goal 2 after the `refine` | `⊢ 0 < f j` |

**R4 · `have h := hc i`, then `positivity`** **closes** `0 ≤ X` or `0 < X`. `positivity` reads the signs of the
factors from the context. It does not use `hc : ∀ i, 0 < c i` by itself, so add the instance you need first. For a
strict sign, every factor must be nonzero: `x ^ 2` needs `x ≠ 0` in the context.
Placeholders: `(c : Fin n → ℝ) (i : Fin n) (x : ℝ)`.

| Before | After `have h := hc i` | After `positivity` |
|---|---|---|
| `hc : ∀ (i : Fin n), 0 < c i ⊢ 0 ≤ x ^ 2 / c i` | `h : 0 < c i ⊢ 0 ≤ x ^ 2 / c i` | no goals |
| `hx : x ≠ 0 ⊢ 0 < x ^ 2 / c i` | `hx : x ≠ 0, h : 0 < c i ⊢ 0 < x ^ 2 / c i` | no goals |

### Algebra of sums

The pattern for an identity between sums: make one sum of each side (R5, R6), then compare the terms (R7).

**R5 · `rw [Finset.mul_sum]`** changes the **goal**: a factor in front of a sum moves inside. The factor may itself
be a long quotient. Placeholders: `(c : ℝ) (f : Fin n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (c * ∑ i, f i)` | `⊢ P (∑ i, c * f i)` |

**R6 · `rw [← Finset.sum_sub_distrib]`, `rw [← Finset.sum_add_distrib]`** change the **goal**: a difference or a sum
of two sums becomes one sum. The lemmas are stated in the other direction, hence `←`. Both operands must
already be sums: with a factor in front, use R5 first. Placeholders: `(f g : Fin n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i - ∑ i, g i)` | `⊢ P (∑ x, (f x - g x))` |
| `⊢ P (∑ i, f i + ∑ i, g i)` | `⊢ P (∑ x, (f x + g x))` |

**R7 · `apply Finset.sum_congr rfl`, then `intro i _`** changes the **goal**: two sums are equal when their terms
are. `rfl` says that both sums run over the same indices. Placeholders: `(f g : Fin n → ℝ)`.

| Before | After `apply` | After `intro i _` |
|---|---|---|
| `⊢ ∑ i, f i = ∑ i, g i` | `⊢ ∀ x ∈ Finset.univ, f x = g x` | `i : Fin n ⊢ f i = g i` |

**R8 · `simp only [d]`** changes the **goal**: it replaces the defined name `d` by its body and puts the arguments
in. Placeholders: `(a : ℝ) (x : Fin n → ℝ) (i : Fin n)`, and `d` is `shift`, defined by
`def shift (a : ℝ) (x : Fin n → ℝ) : Fin n → ℝ := fun i => x i + a`.

| Before | After |
|---|---|
| `⊢ P (shift a x i)` | `⊢ P (x i + a)` |

### Cancelling the denominator

**R9 · `rw [div_mul_cancel₀ _ hb]`** changes the **goal**. The lemma is `a / b * b = a` for `hb : b ≠ 0`. From
`hD : 0 < b` you get `b ≠ 0` as `hD.ne'`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `hD : 0 < b ⊢ P (a / b * b)` | `⊢ P a` |

The sum that remains in the exercise is subtracted from itself. `ring` closes such a goal: it treats each sum as one
unknown number, and the name of the index does not matter.

**W1: from `f ≠ 0` to `0 < ∑ i, f i ^ 2`.** R1 and R2 give the index, R3 splits, and R4 closes both goals. The
two goals after R3 are

```lean-goal
⊢ ∀ i ∈ Finset.univ, 0 ≤ f i ^ 2
⊢ ∃ i ∈ Finset.univ, 0 < f i ^ 2
```

**W2: an identity between sums.** For `shift` of R8, R5 and R6 make one sum of the right side, R7 goes to the
terms, and R8 unfolds. `ring` closes the last goal:

```lean-goal
⊢ ∑ i, shift a x i * y i = ∑ i, x i * y i + a * ∑ i, y i
⊢ ∑ i, shift a x i * y i = ∑ i, x i * y i + ∑ i, a * y i
⊢ ∑ i, shift a x i * y i = ∑ x_1, (x x_1 * y x_1 + a * y x_1)
⊢ shift a x i * y i = x i * y i + a * y i
⊢ (x i + a) * y i = x i * y i + a * y i
```

---

## Part 2 · `vproj_least`

Statement: for every admissible `u`, `KEw m (vproj m J v - v) ≤ KEw m (u - v)`. The constraint changes the motion
as little as it can. Prove an equation first (Pythagoras), as a lemma of your own, then drop a term that is ≥ 0.

**R10 · `field_simp`** changes the **goal**: it multiplies an equation out until no `/ c i` is left. It has to know
that the denominator is not 0. `h : 0 < c i` in the context is enough, but `hc : ∀ i, 0 < c i` is not. In longer
goals `ring` finishes afterwards. Placeholders: `(c : Fin n → ℝ) (i : Fin n) (x y : ℝ)`.

| Before | After |
|---|---|
| `h : 0 < c i ⊢ x / c i = y` | `⊢ x = c i * y` |

**R11 · `simp only [Pi.sub_apply]`** changes the **goal**: a coordinate of a difference of vectors becomes a
difference of numbers. `ring` needs this step first. Placeholders: `(f g : Fin n → ℝ) (i : Fin n)`.

| Before | After |
|---|---|
| `⊢ P ((f - g) i)` | `⊢ P (f i - g i)` |

For `0 - f`, two more lemmas clean up: `zero_sub : 0 - a = -a` and `neg_sq : (-a) ^ 2 = a ^ 2`. Plain `simp` uses
all of these by itself.

| Before | `Pi.sub_apply, Pi.zero_apply` | `zero_sub` | `neg_sq` |
|---|---|---|---|
| `⊢ P ((0 - f) i ^ 2)` | `⊢ P ((0 - f i) ^ 2)` | `⊢ P ((-f i) ^ 2)` | `⊢ P (f i ^ 2)` |

**R12 · `apply Finset.sum_nonneg`** changes the **goal**: a sum is ≥ 0 when every term is.
Placeholders: `(f : Fin n → ℝ)`.

| Before | After | After `intro i _` |
|---|---|---|
| `⊢ 0 ≤ ∑ i, f i` | `⊢ ∀ i ∈ Finset.univ, 0 ≤ f i` | `i : Fin n ⊢ 0 ≤ f i` |

**R13 · `linarith`** **closes** a goal that is a linear combination of hypotheses. Placeholders: `(A B C : ℝ)`,
where each may stand for a long expression.

| Before | After |
|---|---|
| `h : A = B + C, h0 : 0 ≤ C ⊢ B ≤ A` | no goals |

**W3: vectors subtracted as wholes.** `∑ i, (x - y) i ^ 2 = ∑ i, (y - x) i ^ 2` needs R11, then R7, then `ring`:

```lean-goal
⊢ ∑ i, (x - y) i ^ 2 = ∑ i, (y - x) i ^ 2
⊢ ∑ x_1, (x x_1 - y x_1) ^ 2 = ∑ x_1, (y x_1 - x x_1) ^ 2
⊢ (x i - y i) ^ 2 = (y i - x i) ^ 2
```

---

## Part 3 · `vproj_energy_le`

Statement: `KEw m (vproj m J v) ≤ KEw m v`. A two-sided constraint without friction can only take energy out.
There is no new entry here. Apply your lemma of Part 2 to one well-chosen admissible velocity `u`. The lemma has the
hypothesis `∑ i, J i * u i = 0`, so you must prove it for your `u`; with the right choice, `by simp` does. Then use
R8 and R11 to simplify the energies, and R12, R4 and R13 to finish.

---

## Traps

- `positivity` fails on `0 < J i ^ 2 / m i` while the context says `J i ≠ 0 i`. Rewrite it to `J i ≠ 0` first (R2).
- `positivity` fails on `0 ≤ J i ^ 2 / m i` with only `hm : ∀ i, 0 < m i` in the context. Add `have h := hm i` (R4).
- Without `have h := hm i`, `field_simp` raises no error, but `ring` then stops at a goal that contains
  `m i * … * (m i)⁻¹` (R10).
- `ring` stops at `(a - b) i ^ 2 = (b - a) i ^ 2`: it treats `(a - b) i` as one unknown. Use R11 first.
- `rw [← Finset.sum_add_distrib]` fails on `c * ∑ i, a i + ∑ i, b i` with "Did not find an occurrence of the
  pattern". Move the factor inside first (R5).
- Write the brackets in `(∑ k, J k * v k) / (∑ k, J k ^ 2 / m k)`. A `∑` without brackets takes in every factor and
  divisor to its right, up to the next `+`, `-` or `=`.
- In Lean `x / 0 = 0`, so for `J = 0` the definition gives `vproj m J v = v`. The theorems assume `J ≠ 0`, which is
  the case where the quotient means what the physics says.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a nonzero coordinate of `f ≠ 0` | `obtain ⟨i, hi⟩ := Function.ne_iff.mp h` | R1 |
| `f i ≠ 0 i` → `f i ≠ 0` | `rw [Pi.zero_apply] at hi` | R2 |
| `0 < ∑ i, f i` | `apply Finset.sum_pos'` | R3 |
| choose the positive term | `refine ⟨j, Finset.mem_univ j, ?_⟩` | R3 |
| sign of a fraction or product | `have h := hc i`, then `positivity` | R4 |
| `c * ∑` → `∑ c *` | `rw [Finset.mul_sum]` | R5 |
| `∑ - ∑` or `∑ + ∑` → one `∑` | `rw [← Finset.sum_sub_distrib]`, `rw [← Finset.sum_add_distrib]` | R6 |
| equal sums → equal terms | `apply Finset.sum_congr rfl`, then `intro i _` | R7 |
| definition → formula | `simp only [d]` | R8 |
| `a / b * b` → `a` | `rw [div_mul_cancel₀ _ hD.ne']` | R9 |
| an equation with `/ c i` | `field_simp`, then `ring` | R10 |
| `(f - g) i` → `f i - g i` | `simp only [Pi.sub_apply]` | R11 |
| `0 ≤ ∑ i, f i` | `apply Finset.sum_nonneg` | R12 |
| combine equations and inequalities | `linarith` | R13 |
