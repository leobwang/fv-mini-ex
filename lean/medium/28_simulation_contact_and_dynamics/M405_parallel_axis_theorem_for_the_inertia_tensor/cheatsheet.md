# M405 · The parallel axis theorem for the inertia tensor of point masses: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** sums `∑ i, …` over a finite type, vectors as
functions `Fin 3 → ℝ`, and Mathlib's matrices read entry by entry.

## How to read an entry

Each entry is one tactic or one lemma used with `rw` or `simp only`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before and
after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop` unless the entry says otherwise). The step changes only the
  part inside `P (…)`.
- `{ι : Type} [Fintype ι]` is a finite index type: here, the names of the point masses. `∑ i, f i` adds `f i`
  over all of them. Lean picks the printed name of the index: `∑ x, f x` and `∑ c, f c` are the same sum.
- `rw [A]; rw [B]` can be written `rw [A, B]`, and `simp only [A, B, C]` uses all its lemmas as often as they
  apply, in any order.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

To start, replace the final `sorry` by `by` and write tactics below it.

## Reading the goals

| You see | It means |
|---|---|
| `r i`, `r i k` | the position of mass `i`, a vector `Fin 3 → ℝ`; its coordinate `k`, with `k` = 0, 1 or 2 |
| `(r x - a) ⬝ᵥ (r x - a)` | the dot product of `r x - a` with itself: the squared distance from mass `x` to `a`. `⬝ᵥ` binds tighter than `*` |
| `Matrix.vecMulVec u v` | the matrix `u vᵀ`, with entry `u p * v q` in row `p`, column `q` |
| `c • M`, `c • v` | the number `c` times every entry of a matrix, every coordinate of a vector |
| `M p q` | the entry of `M` in row `p`, column `q` |
| `1 p q` | an entry of the identity matrix: 1 if `p = q`, otherwise 0. The proof treats it as an unknown number. To type it, write `(1 : Matrix (Fin 3) (Fin 3) ℝ) p q` (R11) |
| `s⁻¹` | `1 / s`; for the total mass `s = ∑ i, m i` this needs `s ≠ 0` |
| `inertia m r c` | the inertia tensor about the point `c` |
| `com m r`, `com m r k` | the center of mass; its coordinate `k` |

With `(x, y, z) = r i - c`, entry `(0, 0)` of the tensor is `∑ i, m i * (y² + z²)`, the moment of inertia about
the x-axis through `c`, and entry `(0, 1)` is `-∑ i, m i * (x * y)`. The model has point masses only (no solid
shapes), and the body does not move or rotate. Only the total mass is assumed positive (the proof uses only that
it is not 0); nothing is assumed about a single `m i`.

---

## Part 1 · `parallel_axis`

Statement: the tensor about `a` equals the tensor about the center of mass, plus the tensor about `a` of a single
mass `∑ i, m i` at the center of mass. You prove two lemmas of your own first, then the theorem.

### Lemma A: the deviations from the center of mass add up to 0

**R1 · `simp only [mul_sub]`** changes the **goal**. The lemma is `a * (b - c) = a * b - a * c`. `simp only` also
rewrites under `∑ i`, where the term contains the bound variable `i`; `rw` cannot. Placeholders:
`(w y : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, w i * (y i - c))` | `⊢ P (∑ x, (w x * y x - w x * c))` |

**R2 · `rw [Finset.sum_sub_distrib]`** changes the **goal**: the sum of a difference becomes a difference of two
sums. `Finset.sum_add_distrib` is the same for `+`. Placeholders: `(f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, (f i - g i))` | `⊢ P (∑ x, f x - ∑ x, g x)` |

**R3 · `rw [← Finset.sum_mul]`** changes the **goal**. The lemma is `(∑ i, f i) * c = ∑ i, f i * c`; right to left
it moves a constant right factor out of the sum. `← Finset.mul_sum` does the same for a left factor.
Placeholders: `(f : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i * c)` | `⊢ P ((∑ i, f i) * c)` |

**R4 · `simp only [f]`** changes the **goal**: it replaces the name `f` by its body. Placeholders:
`(v : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop)`, and `twice` defined by
`def twice (v : Fin 3 → ℝ) : Fin 3 → ℝ := v + v`.

| Before | After |
|---|---|
| `⊢ P (twice v)` | `⊢ P (v + v)` |

**R5 · `Pi.smul_apply`, then `smul_eq_mul`** change the **goal**: coordinate `k` of `c • v` becomes a product of
numbers. A vector `Fin 3 → ℝ` is a function (a "Pi type"), hence the names `Pi.…`. Placeholders:
`(c : ℝ) (v : Fin 3 → ℝ) (k : Fin 3)`.

| Before | After `rw [Pi.smul_apply]` | After `rw [smul_eq_mul]` |
|---|---|---|
| `⊢ P ((c • v) k)` | `⊢ P (c • v k)` | `⊢ P (c * v k)` |

**R6 · `Pi.sub_apply`, `Finset.sum_apply`** change the **goal**: a coordinate of a difference, or of a sum of
vectors, is computed coordinate by coordinate. Placeholders:
`(u v : Fin 3 → ℝ) (f : ι → Fin 3 → ℝ) (k : Fin 3)`.

| Lemma | Before | After |
|---|---|---|
| `Pi.sub_apply` | `⊢ P ((u - v) k)` | `⊢ P (u k - v k)` |
| `Finset.sum_apply` | `⊢ P ((∑ i, f i) k)` | `⊢ P (∑ c, f c k)` |

**R7 · `rw [mul_inv_cancel_left₀ h0]`** changes the **goal**. The lemma is `s * (s⁻¹ * y) = y`, given
`h0 : s ≠ 0`. From `hs : 0 < s`, the proof of `s ≠ 0` is `hs.ne'`. Placeholders: `(s y : ℝ) (hs : 0 < s)`.

| Before | After |
|---|---|
| `⊢ P (s * (s⁻¹ * y))` | `⊢ P y` |

**W3: a coordinate of an unfolded definition.** `pull s f` is defined as `s⁻¹ • ∑ i, f i`. One
`simp only [pull, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]` (R4, R5, R6) turns `s * pull s f k = ∑ i, f i k`
into

```lean-goal
⊢ s * (s⁻¹ * ∑ c, f c k) = ∑ c, f c k
```

and R7 closes it.

### Lemma B: one mass seen from two points

This lemma has no sum. Finding the five factors on its right side is the real work. Once the statement is right, the proof is R8, R6
and `ring`. If `ring` fails, the statement is wrong: check signs, the factor 2, and which index goes with which
factor.

**R8 · `simp only [dotProduct]`, then `simp only [Fin.sum_univ_three]`** change the **goal**: a dot product becomes
three products. Placeholders: `(u v : Fin 3 → ℝ)`.

| Before | After `simp only [dotProduct]` | After `simp only [Fin.sum_univ_three]` |
|---|---|---|
| `⊢ P (u ⬝ᵥ v)` | `⊢ P (∑ i, u i * v i)` | `⊢ P (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)` |

### The theorem: matrix equation → numbers

**R9 · `ext p q`** changes the **goal and the context**: two matrices are equal when every entry is.
Placeholders: `(M N : Matrix (Fin 3) (Fin 3) ℝ)`.

| Before | After |
|---|---|
| `⊢ M = N` | `p q : Fin 3 ⊢ M p q = N p q` |

**R10 · `Matrix.sum_apply`** changes the **goal**: an entry of a sum of matrices becomes a sum of numbers.
Placeholders: `(F : ι → Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 3)`.

| Before | After |
|---|---|
| `⊢ P ((∑ i, F i) p q)` | `⊢ P (∑ c, F c p q)` |

**R11 · `Matrix.add_apply`, `Matrix.sub_apply`, `Matrix.smul_apply`** change the **goal**: `+`, `-` and `•` are
computed entry by entry. `smul_eq_mul` (R5) then turns `c • M p q` into `c * M p q`. Placeholders:
`(c : ℝ) (M N : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 3)`.

| Lemma | Before | After |
|---|---|---|
| `Matrix.add_apply` | `⊢ P ((M + N) p q)` | `⊢ P (M p q + N p q)` |
| `Matrix.sub_apply` | `⊢ P ((M - N) p q)` | `⊢ P (M p q - N p q)` |
| `Matrix.smul_apply` | `⊢ P ((c • M) p q)` | `⊢ P (c • M p q)` |
| `Matrix.smul_apply`, `smul_eq_mul` | `⊢ P ((c • 1) p q)` | `⊢ P (c * 1 p q)` |

In the last row `1` is the identity matrix. `1 p q` is only how Lean prints its entry. Typed literally in a lemma's
argument it gives the error `Function expected at 1`; write `((1 : Matrix (Fin 3) (Fin 3) ℝ) p q)`.

**R12 · `Matrix.vecMulVec_apply`** changes the **goal**: an entry of `u vᵀ` becomes a product of two coordinates.
Placeholders: `(u v : Fin 3 → ℝ) (p q : Fin 3)`.

| Before | After |
|---|---|
| `⊢ P (Matrix.vecMulVec u v p q)` | `⊢ P (u p * v q)` |

**W1: a matrix equation by entries.** For `c • vecMulVec u v + c • vecMulVec u w = c • vecMulVec u (v + w)`,
`ext p q` and one `simp only` with R11, R12, R5 and `Pi.add_apply` (the `+` version of R6) give

```lean-goal
⊢ c * (u p * v q) + c * (u p * w q) = c * (u p * (v q + w q))
```

which `ring` closes. The indices `p q` stay general: no case split is needed.

### The theorem: splitting the sum

**R13 · `rw [Finset.sum_congr rfl fun i _ => e i]`** changes the **goal**: every term `f i` of a sum becomes
`g i + y i`, where `e i : f i = g i + y i`. In place of `e i`, write your lemma with its arguments; those that vary
contain `i`. For an argument that Lean can read off the goal, such as Lemma B's `δ`, you may write `_`. An
argument that occurs only on the right side of the lemma, such as Lemma B's `g`, must be given. `rfl` says that
both sums run over the same indices, and the `_` in `fun i _` ignores the proof that `i` is one of them.
Placeholders: `(f g y : ι → ℝ) (e : ∀ i, f i = g i + y i)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (∑ i, (g i + y i))` |

**R14 · `simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]`** changes the **goal**: it
splits one sum at every `+` and `-` and pulls constant left factors out. Add `← Finset.sum_mul` for right
factors. Placeholders: `(f g y : ι → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, (f i + g i - c * y i))` | `⊢ P (∑ x, f x + ∑ x, g x - c * ∑ i, y i)` |

**R15 · `simp only [e]`** with `e : ∀ k, S k = 0` changes the **goal**: every `S k` becomes `0`, whatever `k` is.
A lemma works the same way. If it has a hypothesis, apply it up to that hypothesis: `simp only [lem x hx]`.
Placeholders: `(S : Fin 3 → ℝ) (b c : ℝ) (p q : Fin 3)`.

| Before | After |
|---|---|
| `⊢ P (b * S p + c * S q)` | `⊢ P (b * 0 + c * 0)` |

**W2: an equation for one term, used under `∑`.** The lemma `one_term c x y : (x + c) * y = x * y + c * y` has no
sum. R13 with `one_term c (x i) (y i)` gives

```lean-goal
⊢ ∑ i, (x i * y i + c * y i) = ∑ i, x i * y i + c * ∑ i, y i
```

and R14 closes it. `one_term` puts the constant `c` in front, so that R14 can pull it out.

---

## Traps

- `rw [mul_sub]` fails under a sum with `Did not find an occurrence of the pattern`: the term contains the bound
  variable `i`. Use `simp only [mul_sub]` (R1).
- `ring` directly after the entries are evaluated fails: it treats each `∑` as an unknown and cannot use the
  definition of the center of mass.
- `← Finset.mul_sum` finds a constant only in front. On `∑ i, m i * (c * f i)` and `∑ i, c * m i * f i`
  (which is `(c * m i) * f i`) it makes no progress. Write the leftover terms of Lemma B as
  `c * (μ * (x k - g k))`, with the brackets.
- `simp only [lemmaB]` on the sum fails with `simp made no progress`: `g` occurs only on the right side of Lemma B,
  so `simp` cannot guess it. `simp only [lemmaB (g := com m r)]` fails with `maximum recursion depth has been
  reached`: the right side contains the pattern again, now with `com m r` as the point `x`. `rw` with R13 rewrites
  once. `simp only` also works if you fix the point as well: `simp only [lemmaB _ _ (r _) (com m r) a]`, with the
  arguments in the order `μ δ x g a`.
- `simp only [lemmaA]` makes no progress, although `hM` is in the context: `simp only` does not use hypotheses
  that you do not name. Write `lemmaA m r hM` (R15).
- Do not unfold `com` in the theorem. If you do, one side of the goal shows the center of mass as a formula and
  the other as `com m r`; they no longer match, and the final `ring` fails. Only Lemma A looks inside `com`.
- `rw` compares text. The left side of Lemma B must look like the term in the goal: `(dot product) * δ`, not
  `δ * (dot product)`.
- `hM.ne` is `0 ≠ s`. R7 needs `s ≠ 0`, which is `hM.ne'`.
- `fin_cases p <;> fin_cases q` gives nine goals and is not needed: Lemma B holds for every `p` and `q`, with the
  entry of the identity matrix as the number `δ`.
- `lemmaB (m i) (1 p q) …` fails with `Function expected at 1`: Lean does not know that this `1` is a matrix. Write
  `((1 : Matrix (Fin 3) (Fin 3) ℝ) p q)` or `_` for `δ` (R11, R13).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| multiply out under `∑` | `simp only [mul_sub]` | R1 |
| split a sum at `-` / `+` | `rw [Finset.sum_sub_distrib]` / `rw [Finset.sum_add_distrib]` | R2 |
| constant out of a sum, on the right / left | `rw [← Finset.sum_mul]` / `rw [← Finset.mul_sum]` | R3 |
| definition → body | `simp only [f]` | R4 |
| coordinate of `c • v`, `u - v`, `∑ i, f i` | `simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]` | R5, R6 |
| `s * (s⁻¹ * y)` → `y` | `rw [mul_inv_cancel_left₀ hs.ne']` | R7 |
| dot product → three terms | `simp only [dotProduct, Fin.sum_univ_three]` | R8 |
| matrix equation → one entry | `ext p q` | R9 |
| entry of `∑`, `+`, `-`, `•` | `simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]` | R10, R11 |
| type the entry `1 p q` of the identity matrix | `((1 : Matrix (Fin 3) (Fin 3) ℝ) p q)` | R11 |
| entry of `u vᵀ` | `simp only [Matrix.vecMulVec_apply]` | R12 |
| rewrite every term of a sum | `rw [Finset.sum_congr rfl fun i _ => e i]` | R13 |
| split a long sum completely | `simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]` | R14 |
| replace all instances of a sum that is 0 | `simp only [e]` | R15 |
| polynomial identity | `ring` | TACTIC_STATES |
