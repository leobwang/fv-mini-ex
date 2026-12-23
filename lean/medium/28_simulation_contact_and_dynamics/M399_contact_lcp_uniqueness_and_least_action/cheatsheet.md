# M399 · Multi-contact LCP: uniqueness and the contact QP: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E191 is the same contact condition for one contact.
**New here:** Mathlib's dot product `⬝ᵥ` and matrix-vector product `*ᵥ` for any size `n`, and proofs that
combine a few dot products of known sign.

**The model.** `M` is called the Delassus matrix: `M i j` is the change of separating velocity at contact `i`
per unit impulse at contact `j`. Minimizing `cost` over `x ≥ 0` is a quadratic program (QP), and for a
symmetric `M` the vector `M *ᵥ x + q` is the gradient of `cost` at `x`. So `LCP` states the QP's
optimality conditions (the KKT conditions). The model has no friction and no restitution, and the exercise
does not claim that a solution exists.

## How to read an entry

Each entry is one tactic, or one lemma used with `rw`, `simp only` or `have`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before and
after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`, or a predicate on vectors). The step changes only the part
  inside `P (…)`.
- `G` alone is any goal: the step changes the hypotheses and leaves the goal alone.
- In R3–R14, `n : ℕ`, `u v w : Fin n → ℝ` are vectors and `A : Matrix (Fin n) (Fin n) ℝ` is a square matrix.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The final `sorry` of each theorem is replaced by `by` followed by your tactics.

## Reading the goals

| You see | It means |
|---|---|
| `Fin n → ℝ` | a vector with `n` real entries |
| `0 ≤ z` | every entry of the vector `z` is ≥ 0 |
| `M *ᵥ z` | matrix `M` times column vector `z`, a vector |
| `z ᵥ* M` | row vector `z` times matrix `M`, a vector |
| `u ⬝ᵥ v` | the dot product `∑ i, u i * v i`, a number |
| `z ⬝ᵥ M *ᵥ y` | `z ⬝ᵥ (M *ᵥ y)`: Lean drops these parentheses |
| `Mᵀ` | the transpose of `M` |
| `∀ (x : Fin n → ℝ), x ≠ 0 → …` | for every vector `x` that is not 0; the statement writes it `∀ x ≠ 0, …` |
| `¬z = y` | the same as `z ≠ y` |

---

## Part 1 · `lcp_unique`

Statement: if `0 < x ⬝ᵥ (M *ᵥ x)` for every `x ≠ 0`, then two solutions `z` and `y` of the same contact problem
are equal.

### Hypotheses

**R1 · `obtain ⟨h1, h2, h3⟩ := h`** changes the **context**: a hypothesis made of three parts joined by `∧` is
replaced by the parts. It sees through a definition, so no unfolding is needed. Placeholders: `(a : ℝ)`, with
`def Small (a : ℝ) : Prop := 0 ≤ a ∧ a ≤ 1 ∧ a ≠ 1 / 2`.

| Before | After |
|---|---|
| `h : Small a ⊢ G` | `h1 : 0 ≤ a, h2 : a ≤ 1, h3 : a ≠ 1 / 2 ⊢ G` |

**R2 · `by_contra hne`** changes the **goal and the context**: assume the goal is false and look for a
contradiction. Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `⊢ A` | `hne : ¬A ⊢ False` |

**R3 · `sub_ne_zero.mpr hne`** is a **term**, a proof of `u - v ≠ 0`. The lemma is
`sub_ne_zero : a - b ≠ 0 ↔ a ≠ b`, and `.mpr` uses it from right to left. `exact` with it **closes** this goal:

| Before | After |
|---|---|
| `hne : ¬u = v ⊢ u - v ≠ 0` | no goals |

**R4 · `have hp := H u hu`** changes the **context**: it adds the `∀` fact `H` at a vector you choose. `hu`
proves the condition `u ≠ 0`; leave it out when `H` has no condition. `u` can be any expression, in
parentheses if it is compound. Placeholders: `(F : (Fin n → ℝ) → ℝ)`.

| Before | After |
|---|---|
| `H : ∀ (x : Fin n → ℝ), x ≠ 0 → 0 < F x, hu : u ≠ 0 ⊢ G` | `hp : 0 < F u ⊢ G` |

**R5 · `have h1 := dotProduct_nonneg_of_nonneg hu hv`** changes the **context**. The lemma says that
`0 ≤ u` and `0 ≤ v` give `0 ≤ u ⬝ᵥ v`: a sum of products of numbers ≥ 0.

| Before | After |
|---|---|
| `hu : 0 ≤ u, hv : 0 ≤ v ⊢ G` | `h1 : 0 ≤ u ⬝ᵥ v ⊢ G` |

### Multiplying out

**R6 · `mulVec_sub`** changes the **goal**. The lemma is `A *ᵥ (u - v) = A *ᵥ u - A *ᵥ v`.

| Before | After |
|---|---|
| `⊢ P (A *ᵥ (u - v))` | `⊢ P (A *ᵥ u - A *ᵥ v)` |

**R7 · `dotProduct_sub`** changes the **goal**: a difference on the right of `⬝ᵥ` is multiplied out.

| Before | After |
|---|---|
| `⊢ P (u ⬝ᵥ (v - w))` | `⊢ P (u ⬝ᵥ v - u ⬝ᵥ w)` |

**R8 · `sub_dotProduct`** changes the **goal**: the same for a difference on the left.

| Before | After |
|---|---|
| `⊢ P ((u - v) ⬝ᵥ w)` | `⊢ P (u ⬝ᵥ w - v ⬝ᵥ w)` |

**R9 · `dotProduct_add`** changes the **goal**: a sum on the right of `⬝ᵥ` is multiplied out.

| Before | After |
|---|---|
| `⊢ P (u ⬝ᵥ (v + w))` | `⊢ P (u ⬝ᵥ v + u ⬝ᵥ w)` |

**R10 · `simp only [lemmas] at h1 h2`** changes the **context**: it rewrites the listed hypotheses with the
listed lemmas until none applies. Use it to apply R6–R9 to several facts in one line.

| Before | After |
|---|---|
| `h1 : 0 ≤ u ⬝ᵥ (v - w), h2 : 0 ≤ w ⬝ᵥ (u + v) ⊢ G` | `h1 : 0 ≤ u ⬝ᵥ v - u ⬝ᵥ w, h2 : 0 ≤ w ⬝ᵥ u + w ⬝ᵥ v ⊢ G` |

Without `at` it changes the **goal**. With the name of a definition it replaces the name by its body, here
`noncomputable def half (a : ℝ) : ℝ := a / 2`:

| Before | After |
|---|---|
| `⊢ P (half a)` | `⊢ P (a / 2)` |

**R11 · `linarith`** **closes** a goal that follows from the hypotheses by adding them up with constant
factors. The goal is `=`, `≤`, `<`, or `False`. Each dot product counts as one unknown number, so it must be
written the same way everywhere.

| Before | After |
|---|---|
| `h1 : 0 < u ⬝ᵥ v - u ⬝ᵥ w, h2 : u ⬝ᵥ v = 0, h3 : 0 ≤ u ⬝ᵥ w ⊢ False` | no goals |

### Worked combinations (W1–W2, not the exercise's statements)

**W1: definiteness applied to a difference.** Goal `u = v`, from `h : A *ᵥ u = A *ᵥ v`. R2, then R3 and R4:

| After R2 | After R3 and R4 |
|---|---|
| `hne : ¬u = v ⊢ False` | `hp : 0 < (u - v) ⬝ᵥ A *ᵥ (u - v) ⊢ False` |

Here `A *ᵥ (u - v)` is 0, so `rw` turns `hp` into `0 < 0`. In the exercise it is not 0, and you need R5.

**W2: multiply out, then `linarith`.** The goal bounds the two mixed products by the two pure ones. R10 with
R6–R8 turns `hp`, which is `H (u - v)`, into four separate products, and R11 finishes:

| Before | After |
|---|---|
| `hp : 0 ≤ (u - v) ⬝ᵥ A *ᵥ (u - v) ⊢ u ⬝ᵥ A *ᵥ v + v ⬝ᵥ A *ᵥ u ≤ u ⬝ᵥ A *ᵥ u + v ⬝ᵥ A *ᵥ v` | `hp : 0 ≤ u ⬝ᵥ A *ᵥ u - v ⬝ᵥ A *ᵥ u - (u ⬝ᵥ A *ᵥ v - v ⬝ᵥ A *ᵥ v) ⊢ u ⬝ᵥ A *ᵥ v + v ⬝ᵥ A *ᵥ u ≤ u ⬝ᵥ A *ᵥ u + v ⬝ᵥ A *ᵥ v` |

---

## Part 2 · `lcp_minimizes_cost`

Statement: if `Mᵀ = M` and `0 ≤ x ⬝ᵥ (M *ᵥ x)` for every `x`, then a solution `z` satisfies
`cost M q z ≤ cost M q x` for every `x` with `0 ≤ x`. Use R1, R4–R11 as in Part 1, plus three lemmas for the
cross terms.

**R12 · `rw [dotProduct_mulVec]`** changes the **goal**: the matrix moves from the right vector to the left
one. The lemma is `u ⬝ᵥ A *ᵥ v = u ᵥ* A ⬝ᵥ v`.

| Before | After |
|---|---|
| `⊢ P (u ⬝ᵥ A *ᵥ v)` | `⊢ P (u ᵥ* A ⬝ᵥ v)` |

**R13 · `rw [← mulVec_transpose]`** changes the **goal**. The lemma is `Aᵀ *ᵥ u = u ᵥ* A`, and `←` uses it
right to left.

| Before | After |
|---|---|
| `⊢ P (u ᵥ* A)` | `⊢ P (Aᵀ *ᵥ u)` |

**R14 · `rw [dotProduct_comm u v]`** changes the **goal**: it turns one dot product around. Name the two
vectors to say which one. Without them, `rw` takes the first `⬝ᵥ` it finds.

| Before | After |
|---|---|
| `⊢ P (w ⬝ᵥ u + u ⬝ᵥ v)` | `⊢ P (w ⬝ᵥ u + v ⬝ᵥ u)` |

**W3: a transpose moves across `⬝ᵥ`.** R13 and R12, both in the opposite direction; `rw` closes the last
goal by itself:

```lean-goal
⊢ Aᵀ *ᵥ u ⬝ᵥ v = u ⬝ᵥ A *ᵥ v
⊢ u ᵥ* A ⬝ᵥ v = u ⬝ᵥ A *ᵥ v
```

---

## Traps

- `linarith` does not know that `q ⬝ᵥ x` and `x ⬝ᵥ q` are equal, nor `z ⬝ᵥ M *ᵥ x` and `x ⬝ᵥ M *ᵥ z`. The first
  pair needs R14, the second needs `Mᵀ = M`.
- `linarith` does not multiply out `⬝ᵥ` either. Run R10 on every fact you want it to use, including the
  equations `… = 0` from `LCP`.
- `simp only [...] at h` fails with "`simp` made no progress" if no lemma applies to `h`. With several
  hypotheses listed, it fails only if none of them changes.
- `0 ≤ z` is about a vector. `positivity` and `nlinarith` do not turn it into facts about `⬝ᵥ`; R5 does.
- Pairing a solution with its own velocities gives nothing new: that product is already 0.
- The lemma names work without the `Matrix.` prefix because the file says `open Matrix`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the three facts inside a definition | `obtain ⟨h1, h2, h3⟩ := h` | R1 |
| assume the goal is false | `by_contra hne` | R2 |
| `u - v ≠ 0` from `¬u = v` | `sub_ne_zero.mpr hne` | R3 |
| a `∀` fact at a chosen vector | `have hp := H (u - v) (sub_ne_zero.mpr hne)` | R4 |
| `0 ≤ u ⬝ᵥ v` | `have h1 := dotProduct_nonneg_of_nonneg hu hv` | R5 |
| multiply out several facts | `simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, dotProduct_add] at h1 h2` | R6–R10 |
| unfold a definition in the goal | `simp only [half]` | R10 |
| add up facts, or find a contradiction | `linarith` | R11 |
| move a matrix to the left vector | `rw [dotProduct_mulVec]` | R12 |
| `u ᵥ* A → Aᵀ *ᵥ u` | `rw [← mulVec_transpose]` | R13 |
| turn one dot product around | `rw [dotProduct_comm u v]` | R14 |
| see the state | infoview | |
