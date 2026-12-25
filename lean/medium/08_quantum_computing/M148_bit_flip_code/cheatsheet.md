# M148 · Three-qubit bit-flip code: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's finite sums `∑` (over a
`Fintype`, over a `Finset`, and of functions), scalar multiplication `•` on functions and matrices, `Option`
case splits, `fin_cases` on `Fin 3`, `simp_rw`, `split_ifs`, sums with one nonzero term
(`Finset.sum_ite_eq`), `Complex.normSq`, and the physics of syndrome decoding.

**The physics.** A 3-qubit state is a vector of 8 complex amplitudes, one per basis
label `|abc⟩` with bits `a b c ∈ {0, 1}`. The code state is `enc α β = α|000⟩ + β|111⟩`. A bit flip
`X_k` on qubit `k` permutes the labels (`|abc⟩ ↦` the label with bit `k` negated); `err e v` applies it
(`e = none`: no error). The **syndrome** of a label is the pair of parities
`synd(abc) = (a ⊕ b, b ⊕ c)`, where `⊕` is XOR. `proj σ` is the **projector** onto the labels with
syndrome `σ` (it zeroes every other amplitude), and `guess σ` names the flip that produces syndrome `σ`.

Measuring the syndrome gives one outcome `σ`. The vector left is `proj σ v`, and the squared length
of that vector is the probability of `σ`. Then the flip `guess σ` is undone. Both together are
`branch σ v = err (guess σ) (proj σ v)`.

- Theorem 1: after the single error `e`, `branch σ (err e (enc α β))` is `enc α β` when `guess σ = e`, and the
  zero vector otherwise. So exactly one outcome can happen, and it repairs the state.
- Theorem 2: after a superposition `w = ∑_e c_e X_e (enc α β)` of the errors, `branch σ w = c_{guess σ} · enc α β`.
  Whatever the outcome is, the state is the code state up to a scalar. This is what "measuring the syndrome
  digitises the errors" means.
- Theorem 3: the scalars disappear when you forget the outcome. A state vector `v` has the **density matrix**
  `rho v = v v†`, with entries `v p · conj (v q)`; the state "outcome `σ` with its probability" is the **sum of the
  density matrices** of the branches. That sum is `(∑_e |c_e|²) · rho (enc α β)`, which is `rho (enc α β)` when
  `∑_e |c_e|² = 1`.

**Why not add the branch vectors?** Different outcomes of a measurement do not interfere, so their
probabilities add, not their amplitudes. By theorem 2, `∑_σ branch σ w = (∑_e c_e) · enc α β`. For the
amplitudes `c = (1, -1, 1, -1) / 2` the squares add up to 1 but `∑_e c_e = 0`: this sum is the zero vector,
although every single branch holds the code state.

The model is ideal: only these four errors and their superpositions, and a perfect syndrome measurement
and correction. How likely the errors are is not claimed.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[AddCommMonoid M]`
  is a requirement on the type (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ℂ` | Mathlib's complex numbers (`Complex`) |
| `Q3` | `Fin 2 × Fin 2 × Fin 2`, the 8 basis labels. `abbrev` makes it unfold silently |
| `(a, b, c)` | a label; `×` nests to the right, so it is `(a, (b, c))` |
| `p.1`, `p.2.1`, `p.2.2` | the three bits of `p`: first, second, third |
| `Q3 → ℂ` | a state vector: one complex amplitude per label |
| `a + b` on `Fin 2` | addition mod 2, i.e. XOR: `1 + 1 = 0` |
| `Option (Fin 3)` | either `none` (no error) or `some k` with `k ∈ {0, 1, 2}` |
| `∑ x, f x` | `∑ x ∈ Finset.univ, f x`: the sum over every element of a finite type (`Fintype`). `Finset.univ` is the finite set of all elements, so `a ∈ Finset.univ` (from R14) is always true |
| `∑ c ∈ s, f c` | the sum over a finite set `s : Finset ι` |
| `∑ e, F e` with `F e : Q3 → ℂ` | a sum of **functions**, computed pointwise: `(∑ e, F e) p = ∑ e, F e p` (R7) |
| `c • v` with `v : Q3 → ℂ` | the scalar `c` times every amplitude of `v` (R8); on a matrix, times every entry (R15) |
| `(fun i => i) ⟨0, ⋯⟩` | the index `0`, printed this way after `fin_cases` |
| `match … with \| none, p => p \| …` | `flip` unfolded before its argument is known; `simp` evaluates it once the labels are concrete |
| `inst✝ : Fintype ι` | an unnamed type-class hypothesis (here: `ι` is finite) |
| `x✝`, `h✝` | hypotheses with no name you can type; name them (`split_ifs with h`) to use them |
| `x`, `x_1` in a sum you wrote with `e` | a bound variable that a tactic renamed; only printing |
| `case some.«1»` | the goal for `e = some 1` |
| `case pos`, `case neg` | after `split_ifs` (R10): the goal where the `if` condition holds, and the one where it fails |
| `synd (flip (guess σ) p) = σ` | the `if` condition of `proj` after unfolding: the label `flip (guess σ) p` has syndrome `σ` |
| `Complex.normSq z` | `\|z\|²` as a real number, `re² + im²` |
| `↑(Complex.normSq z)`, `↑1` | the real number seen as a complex one (a *cast* `ℝ → ℂ`) |
| `(starRingEnd ℂ) z`, `star z` | the complex conjugate of `z`; `simp` turns `star z` into the first form |
| `Matrix Q3 Q3 ℂ` | complex matrices with rows and columns indexed by labels |

---

## Part 1 · `corrects`

Statement: `branch σ (err e (enc α β)) = if guess σ = e then enc α β else 0` for every error
`e : Option (Fin 3)` and every syndrome `σ`. Both sides are functions `Q3 → ℂ`. It is a finite check:
4 syndromes × 4 errors × 8 labels = 128 equations of complex numbers, each closed by evaluating everything
with `simp`.

### Splitting into finitely many cases

**R1 · `funext ⟨a, b, c⟩`** changes the **goal and the context**: two functions are equal when they agree
at every point, and the pattern `⟨a, b, c⟩` names the three components of the point at once.
Placeholders: `{α β γ δ : Type} (f g : α × β × γ → δ)`. Plain `funext p` keeps the point as one `p`.

| Before | After |
|---|---|
| `⊢ f = g` | `a : α, b : β, c : γ ⊢ f (a, b, c) = g (a, b, c)` |

**R2 · `rcases e with _ | e`** changes the **goal list and the context**: one goal per constructor of
`Option`. The `none` alternative binds nothing (`_`); the `some` alternative names its argument `e`.
Placeholders: `{α : Type} (P : Option α → Prop) (e : Option α)`.

| Before | After |
|---|---|
| `e : Option α ⊢ P e` | `⊢ P none`, `e : α ⊢ P (some e)` |

**R3 · `fin_cases e`** changes the **goal list and the context**: `e : Fin 3` leaves the context and there is
one goal per value `0, 1, 2`. Placeholders: `(P : Fin 3 → Prop) (e : Fin 3)`. On `a : Fin 2` it gives
two goals (TACTIC_STATES).

| Before | After |
|---|---|
| `e : Fin 3 ⊢ P e` | `⊢ P ((fun i => i) ⟨0, ⋯⟩)`, `⊢ P ((fun i => i) ⟨1, ⋯⟩)`, `⊢ P ((fun i => i) ⟨2, ⋯⟩)` |

**R4 · `all_goals (try fin_cases e)`** changes the **goal list**: `all_goals t` runs `t` on every goal, and
`try t` turns a failure of `t` into "do nothing". After R2 the `none` goal has no `e`, so a bare
`all_goals fin_cases e` would fail there. Placeholders: `(P : Option (Fin 3) → Prop)`.

| Before | After |
|---|---|
| `⊢ P none`, `e : Fin 3 ⊢ P (some e)` | `⊢ P none`, `⊢ P (some ((fun i => i) ⟨0, ⋯⟩))`, `⊢ P (some ((fun i => i) ⟨1, ⋯⟩))`, `⊢ P (some ((fun i => i) ⟨2, ⋯⟩))` |

The syndrome is a pair: `obtain ⟨s, t⟩ := σ` names its two bits. Then split all five bits:
`fin_cases s <;> fin_cases t <;> fin_cases a <;> fin_cases b <;> fin_cases c` gives 32 goals per error
(TACTIC_STATES, "Extensionality and finite case splits").

### Evaluating one case with `simp`

`simp` needs the names of all seven definitions, `simp [branch, err, flip, enc, proj, synd, guess]`; R5 and R6 it
applies by itself. Do not step through the intermediate goals: unfolded, one case fills pages (nested
`match` and `if`). One `simp` call per case is the intended move.

**R5 · `simp` on an `if` with concrete labels** changes the **goal**: `simp` decides the equality of two
concrete tuples (componentwise, `Prod.mk.injEq`) and picks the branch. Placeholders:
`{β : Type} (x y : β)`. This is what evaluates `enc`, `proj` and `guess` once the label is fixed.

| Before | After |
|---|---|
| `⊢ P (if (1, 0) = (0, 0) then x else y)` | `⊢ P y` |

**R6 · `simp` computes in `Fin 2`** changes the **goal**: numerals in `Fin n` are added mod `n` (simprocs
`Fin.isValue`, `Fin.reduceAdd`: *simprocs* are evaluation procedures built into `simp`, applied without being named). This evaluates `flip` and `synd`. Placeholders: `(P : Fin 2 → Prop)`.

| Before | After |
|---|---|
| `⊢ P (1 + 1)` | `⊢ P 0` |

**W1: the brute-force pattern on two bits.** `fl e` flips bit `e` of a two-bit label; flipping twice is
the identity. R1, R2, R4, then `all_goals (fin_cases a <;> fin_cases b <;> simp [fl])`:

```lean-goal
⊢ (fun p => fl e (fl e p)) = fun p => p
⊢ fl e (fl e (a, b)) = (a, b)
⊢ fl none (fl none (a, b)) = (a, b)
⊢ fl (some e) (fl (some e) (a, b)) = (a, b)
```

---

## Part 2 · `corrects_superposition`

Statement: `branch σ (∑ e, c e • err e (enc α β)) = c (guess σ) • enc α β`. The milestone is a helper you add
**between** the first two spec theorems:

```
theorem branch_lin {ι : Type} [Fintype ι] (σ : Fin 2 × Fin 2) (c : ι → ℂ) (v : ι → Q3 → ℂ) :
    branch σ (∑ e, c e • v e) = ∑ e, c e • branch σ (v e)
```

Prove it pointwise (R1 as `funext p`), unfold and push the point inside the sums (R7, R8, R9), then split
the `if` (R10) and call `simp`: in the `pos` goal both sides are the same sum, in the `neg` goal the right side
is a sum of zeros. Then the theorem: `rw [branch_lin]`, rewrite every term with Part 1 (R11 with `corrects`),
move the scalar into the `if` (R12, R13), and keep the one nonzero term (R14).

**R7 · `Finset.sum_apply`** changes the **goal**: a sum of functions evaluated at a point is the sum of the
values, `(∑ c ∈ s, g c) a = ∑ c ∈ s, g c a`. This is how a superposition at a label `p` becomes a sum of numbers.
Placeholders: `{ι α β : Type} [AddCommMonoid β] (s : Finset ι) (g : ι → α → β) (a : α)`. `simp` uses it by
itself; `simp only` needs it named.

| Before | After |
|---|---|
| `⊢ P ((∑ c ∈ s, g c) a)` | `⊢ P (∑ c ∈ s, g c a)` |

**R8 · `Pi.smul_apply`** changes the **goal**: a scalar times a function, evaluated at `i`, is the scalar
times the value. Placeholders: `{ι M α : Type} [SMul M α] (b : M) (x : ι → α) (i : ι)`; `[SMul M α]` means
`M` acts on `α` by `•` (here `ℂ` on `ℂ`).

| Before | After |
|---|---|
| `⊢ P ((b • x) i)` | `⊢ P (b • x i)` |

**R9 · `smul_eq_mul`** changes the **goal**: `•` between two elements of the same ring is `*`.
Placeholders: `{α : Type} [Mul α] (a b : α)`.

| Before | After |
|---|---|
| `⊢ P (a • b)` | `⊢ P (a * b)` |

**R10 · `split_ifs with hc`** changes the **goal list and the context**: for the condition `c` of an `if` in
the goal, one goal assumes `hc : c` (the `then` branch), the other `hc : ¬c`. Every `if` with the same
condition is resolved at once. Without `with`, the hypotheses are unnamed `h✝`; `simp` still uses them.
Placeholders: `{α : Type} (c : Prop) [Decidable c] (x y : α)`.

| Before | After |
|---|---|
| `⊢ P (if c then x else y)` | `hc : c ⊢ P x`, `hc : ¬c ⊢ P y` |

**R11 · `simp_rw [l]`** changes the **goal**: it rewrites with `l` everywhere, also under binders (`fun x =>`,
`∑ x,`). `rw` cannot: when the matched term mentions a bound variable (`a i` below), `rw` fails with
"did not find an occurrence of the pattern". Bound variables may be renamed in the result.
Placeholders: `{ι κ α : Type} [NonUnitalNonAssocSemiring α]`,
`(s : Finset ι) (t : Finset κ) (a : ι → α) (f : ι → κ → α)`; the class asks for `+`, `0` and a `*` that distributes
over `+` (`ℂ` qualifies). The example rewrites with `Finset.mul_sum : a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i`.

| Before | After |
|---|---|
| `⊢ P (∑ i ∈ s, a i * ∑ j ∈ t, f i j)` | `⊢ P (∑ x ∈ s, ∑ i ∈ t, a x * f x i)` |

**R12 · `smul_ite`** changes the **goal**: a scalar moves into both branches of an `if`,
`r • (if c then a else b) = if c then r • a else r • b`. Placeholders:
`{R M : Type} [SMul R M] (c : Prop) [Decidable c] (r : R) (a b : M)`; `[Decidable c]` means `c` can be tested, as
`guess σ = e` can.

| Before | After |
|---|---|
| `⊢ P (r • if c then a else b)` | `⊢ P (if c then r • a else r • b)` |

**R13 · `smul_zero`** changes the **goal**: `r • 0 = 0`. Here `0 : Fin 2 → ℂ` is the zero vector.
Placeholders: `(r : ℂ)`.

| Before | After |
|---|---|
| `⊢ P (r • 0)` | `⊢ P 0` |

**R14 · `Finset.sum_ite_eq`** changes the **goal**: a sum whose terms are zero except at `a` is that one term,
`∑ j ∈ s, (if a = j then f j else 0) = if a ∈ s then f a else 0`. When `s` is `Finset.univ` the condition is
always true and `simp` removes the `if`. Placeholders:
`{ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M] (a : ι) (f : ι → M)`; `DecidableEq ι` means that equality
in `ι` can be tested. The equation must read `a = j` with the bound variable on the right, as
`guess σ = e` does; for `j = a` the lemma is `Finset.sum_ite_eq'`.

| Before | After `rw [Finset.sum_ite_eq]` | After `simp` |
|---|---|---|
| `⊢ P (∑ j, if a = j then f j else 0)` | `⊢ P (if a ∈ Finset.univ then f a else 0)` | `⊢ P (f a)` |

**W2: linearity of another project-then-shift map.** `L s v = fun p => if p = s then v (p + 1) else 0`. The chain
`funext p` → `simp only [L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]` → `split_ifs <;> simp` passes through:

```lean-goal
⊢ L s (∑ e, c e • v e) = ∑ e, c e • L s (v e)
⊢ L s (∑ e, c e • v e) p = (∑ e, c e • L s (v e)) p
⊢ (if p = s then ∑ x, c x * v x (p + 1) else 0) = ∑ x, c x * if p = s then v x (p + 1) else 0
```

**W3: one nonzero term.** With `hg : ∀ j, g j = if a = j then x else 0`, the chain
`simp_rw [hg, smul_ite, smul_zero]` → `rw [Finset.sum_ite_eq]` → `simp` passes through:

```lean-goal
⊢ ∑ j, c j • g j = c a • x
⊢ (∑ x_1, if a = x_1 then c x_1 • x else 0) = c a • x
⊢ (if a ∈ Finset.univ then c a • x else 0) = c a • x
```

---

## Part 3 · `recovers`

Statement: if `∑ e, |c e|² = 1`, then `∑ σ, rho (branch σ (∑ e, c e • err e (enc α β))) = rho (enc α β)`. By
Part 2 each branch is `c (guess σ) • enc α β`, so one more milestone tells what `rho` does with a scalar:

```
theorem rho_smul (z : ℂ) (v : Q3 → ℂ) : rho (z • v) = (Complex.normSq z : ℂ) • rho v
```

Prove it entry by entry: `ext p q`, turn `|z|²` into a product (R16 from right to left), `simp [rho]`
(it applies R8 and R15, and conjugates the product), `ring`. For the theorem you also need the number
`∑ σ, |c (guess σ)|² = 1`: as `σ` runs over the four syndromes, `guess σ` runs over the four errors, each once.
Write both sums out (R19–R22) and let `linarith` reorder the terms.

**R15 · `Matrix.smul_apply`** changes the **goal**: an entry of a scaled matrix is the scaled entry. It is a
`simp` lemma. Placeholders: `(r : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2)`.

| Before | After |
|---|---|
| `⊢ P ((r • A) i j)` | `⊢ P (r • A i j)` |

**R16 · `Complex.mul_conj`** changes the **goal**: `z * conj z = |z|²`, where the right side is the real number
`Complex.normSq z` cast to `ℂ`. In the milestone use it from right to left, `rw [← Complex.mul_conj]`: `ring`
can work with the product, not with `normSq`. Placeholders: `(z : ℂ)`.

| Before | After |
|---|---|
| `⊢ P (z * (starRingEnd ℂ) z)` | `⊢ P ↑(Complex.normSq z)` |

**R17 · `Finset.sum_smul`** changes the **goal**: a sum of scalars times a vector is the sum of the scaled
vectors, `(∑ i ∈ s, r i) • x = ∑ i ∈ s, r i • x`. Placeholders:
`{ι R M : Type} [Semiring R] [AddCommMonoid M] [Module R M] (s : Finset ι) (r : ι → R) (x : M)`;
`Module R M` means `M` is a vector space over `R` (here the matrices over `ℂ`).
In the exercise go from right to left: `rw [← Finset.sum_smul]` pulls the common matrix out of the sum.

| Before | After |
|---|---|
| `⊢ P ((∑ i ∈ s, r i) • x)` | `⊢ P (∑ i ∈ s, r i • x)` |

**R18 · `Complex.ofReal_sum`** changes the **goal**: the cast of a real sum is the sum of the casts,
`↑(∑ i ∈ s, f i) = ∑ i ∈ s, ↑(f i)`. From right to left, `rw [← Complex.ofReal_sum]` leaves one real sum under one
`↑`, and `rw [h]` can replace it. Placeholders: `{ι : Type} (s : Finset ι) (f : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P ↑(∑ i ∈ s, f i)` | `⊢ P (∑ i ∈ s, ↑(f i))` |

**R19 · `Fintype.sum_option`** changes the **goal**: a sum over `Option α` is the `none` term plus the sum over
the `some` terms. Placeholders: `{α M : Type} [Fintype α] [AddCommMonoid M] (f : Option α → M)`.

| Before | After |
|---|---|
| `⊢ P (∑ x, f x)` | `⊢ P (f none + ∑ i, f (some i))` |

**R20 · `Fin.sum_univ_three`** changes the **goal**: a sum over `Fin 3` becomes three terms. Placeholders:
`{M : Type} [AddCommMonoid M] (f : Fin 3 → M)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1 + f 2)` |

**R21 · `Fintype.sum_prod_type`** changes the **goal**: a sum over pairs becomes a double sum,
$\sum_{p \in \alpha\times\beta} f(p) = \sum_x \sum_y f(x, y)$. Placeholders:
`{α β M : Type} [Fintype α] [Fintype β] [AddCommMonoid M] (f : α × β → M)`. `Fintype` means finite (every
`Fin n` and products of them); `AddCommMonoid` means a commutative `+` with `0` (`ℂ`, and also `Q3 → ℂ`).

| Before | After |
|---|---|
| `⊢ P (∑ p, f p)` | `⊢ P (∑ x, ∑ y, f (x, y))` |

**R22 · `Fin.sum_univ_two`** changes the **goal**: a sum over `Fin 2` becomes two terms. Placeholders:
`{β : Type} [AddCommMonoid β] (f : Fin 2 → β)`. R21 then R22 twice turn `∑ σ : Fin 2 × Fin 2` into 4 terms.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1)` |

**R23 · `Complex.ofReal_one`, `one_smul`** change the **goal**: the cast of `1` is `1`, and `1 • x = x`.
Placeholders: `(x : Fin 2 → ℂ)`.

| Before | After `rw [Complex.ofReal_one]` | After `rw [one_smul]` |
|---|---|---|
| `⊢ P (↑1 • x)` | `⊢ P (1 • x)` | `⊢ P x` |

**W4: weights that add up to 1.** `e` lists the four elements of `Option (Fin 3)` by pairs of bits, and
`hw : ∑ i, w i = 1`. First `h : ∑ p, w (e p) = 1` (R21, R22 in the goal, R19, R20 at `hw`, `linarith`), then
`rw [← Finset.sum_smul]`, `rw [← Complex.ofReal_sum]`, `rw [h, Complex.ofReal_one, one_smul]`:

```lean-goal
⊢ ∑ p, ↑(w (e p)) • x = x
⊢ (∑ i, ↑(w (e i))) • x = x
⊢ ↑(∑ i, w (e i)) • x = x
```

---

## Traps

- `rcases e with _ | e` followed by `all_goals fin_cases e` fails: the `none` goal has no `e`. Wrap it in
  `try` (R4).
- `t1 ; t2` runs `t2` on the first goal only. After `rcases`/`fin_cases`, use `<;>` or `all_goals`.
- In `corrects`, `σ` must be split too (`obtain ⟨s, t⟩ := σ`, then `fin_cases s <;> fin_cases t`): `simp` cannot
  evaluate `guess σ` for an unknown `σ`.
- Do not try to read the unfolded goal of a `corrects` case; it is pages of `match`/`if`. Check that one
  `simp` call closes all 128 cases instead.
- `rw [corrects]` on `∑ e, c e • branch σ (err e (enc α β))` fails ("did not find an occurrence"): the `e`
  is bound by the `∑`. Use `simp_rw [corrects]` (R11).
- `simp [branch_lin, corrects]` does not prove `corrects_superposition`: `simp` first splits the sum over
  `Option (Fin 3)` inside `branch`, and then `branch_lin` no longer matches. Start with `rw [branch_lin]`.
- Your helpers go **outside** the spec regions, above the `SKELETON` comment of the theorem that uses them
  (a SKELETON stays directly before its `-- BEGIN SPEC`). State `branch_lin` for an arbitrary finite index
  type `ι`, not just `Option (Fin 3)`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| function equation on triples → one point | `funext ⟨a, b, c⟩` (or `funext p`) | R1 |
| split `e : Option α` | `rcases e with _ \| e` | R2 |
| split `e : Fin 3` / `a : Fin 2` | `fin_cases e` / `fin_cases a <;> fin_cases b <;> fin_cases c` | R3 |
| split only where possible | `all_goals (try fin_cases e)` | R4 |
| evaluate a concrete case | `simp [defs…]` | R5, R6 |
| `(∑ c ∈ s, g c) a → ∑ c ∈ s, g c a` | `Finset.sum_apply` | R7 |
| `(b • x) i → b • x i`, `a • b → a * b` | `Pi.smul_apply`, `smul_eq_mul` | R8, R9 |
| split an `if` | `split_ifs with h` | R10 |
| rewrite under `∑`/`fun` | `simp_rw [l₁, l₂]` | R11 |
| `r • ite → ite (r • ·)`, `r • 0 → 0` | `smul_ite`, `smul_zero` | R12, R13 |
| a sum with one nonzero term | `rw [Finset.sum_ite_eq]`, then `simp` | R14 |
| an entry of `r • A` | `Matrix.smul_apply` | R15 |
| `↑(normSq z) → z * conj z` | `rw [← Complex.mul_conj]` | R16 |
| `∑ r i • x → (∑ r i) • x` | `rw [← Finset.sum_smul]` | R17 |
| `∑ ↑(f i) → ↑(∑ f i)` | `rw [← Complex.ofReal_sum]` | R18 |
| write out a sum over `Option (Fin 3)` | `Fintype.sum_option`, `Fin.sum_univ_three` | R19, R20 |
| write out a sum over `Fin 2 × Fin 2` | `Fintype.sum_prod_type`, `Fin.sum_univ_two` | R21, R22 |
| `↑1 • x → x` | `rw [Complex.ofReal_one, one_smul]` | R23 |
| see the state | infoview | |
