# E175 · Rescaling a running exponential: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `rw`, `simp`, `apply`, `intro` and `exact`.
**New here:** the correction factor `exp (m - m')` that every online-softmax problem of the GPU-kernel
topic multiplies into its running sums (the softmax merge and FlashAttention reuse it), sums
`∑ i ∈ s` over a finite set `s : Finset ι`, and three Mathlib lemmas: `Real.exp_add`,
`sub_add_sub_cancel` and `Finset.sum_mul`, plus `Finset.sum_congr` to compare two sums term by term.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`/`apply`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{ι : Type}` is any index type; `s : Finset ι` is a finite
  set of indices (the indices of the scores seen so far). A bracket such as `[AddGroup α]` is a
  requirement on `α` (a *type class*); each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Real.exp t` | the real exponential `e^t` (the kernel's `tl.exp`; Triton's tutorial uses `exp2`, base 2) |
| `x : ι → ℝ` | the scores of one row, `x i` for index `i` |
| `s : Finset ι` | a finite set of indices: the scores the kernel has read so far |
| `∑ i ∈ s, f i` | the sum of `f i` over the indices `i` in `s` |
| `(∑ i ∈ s, f i) * b` | the whole sum times `b` |
| `∑ i ∈ s, f i * b` | `∑ i ∈ s, (f i * b)`: the `* b` is inside the sum |
| `∀ x ∈ s, Q x` | `∀ x, x ∈ s → Q x` (the bound name `x` is Lean's choice, as in `Finset.sum_congr`) |
| `x_1` | a bound variable Lean renamed because `x` is already taken (the spec's scores are called `x`) |
| `hi : i ∈ s` | the hypothesis that `i` is one of the indices in `s` |

---

## Part 1 · `exp_rescale`

Statement: `Real.exp (x - m) * Real.exp (m - m') = Real.exp (x - m')`. One score `x`, the old max `m`, the
new max `m'`: the term the kernel stored relative to `m`, times the correction `exp (m - m')`, is the
term relative to `m'`.

**R1 · `rw [← Real.exp_add]`** changes the **goal**. The lemma is
`Real.exp_add : Real.exp (x + y) = Real.exp x * Real.exp y`; `←` uses it right to left and merges two
exponentials into one. The exponent comes out as written, `a + b`: `rw` does not simplify it.
Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (Real.exp a * Real.exp b)` | `⊢ P (Real.exp (a + b))` |

**R2 · `rw [sub_add_sub_cancel]`** changes the **goal**. The lemma is
`sub_add_sub_cancel : a - b + (b - c) = a - c`: the middle term cancels. If the goal becomes `t = t`, `rw`
closes it by itself (it tries `rfl`). Placeholders: `{α : Type} [AddGroup α] (a b c : α)` (α has `+`, `-`
and `0`; `ℤ`, `ℚ`, `ℝ`, `ℂ` qualify).

| Before | After |
|---|---|
| `⊢ P (a - b + (b - c))` | `⊢ P (a - c)` |

**R3 · `simp [← Real.exp_add]`** changes the **goal**: R1 and R2 in one step. `simp` merges the
exponentials, then simplifies the exponent with its own lemmas (`sub_add_sub_cancel` is one of them). On
the exercise's goal both sides become equal and `simp` closes it. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (Real.exp (a - b) * Real.exp (b - c))` | `⊢ P (Real.exp (a - c))` |

**W1 · two rescalings in a row** (max `b`, then `c`, then `d`; guide W1): R1, R2, R1, R2. `*` groups to
the left, so the first `rw [← Real.exp_add]` merges the first two factors.

```lean-goal
⊢ Real.exp (a - b) * Real.exp (b - c) * Real.exp (c - d) = Real.exp (a - d)
⊢ Real.exp (a - b + (b - c)) * Real.exp (c - d) = Real.exp (a - d)
⊢ Real.exp (a - c) * Real.exp (c - d) = Real.exp (a - d)
⊢ Real.exp (a - c + (c - d)) = Real.exp (a - d)
```

The last `rw [sub_add_sub_cancel]` closes it. `simp [← Real.exp_add]` (R3) does all four steps at once.

---

## Part 2 · `sum_exp_rescale`

Statement: `(∑ i ∈ s, Real.exp (x i - m)) * Real.exp (m - m') = ∑ i ∈ s, Real.exp (x i - m')`. The running
sum relative to `m`, times the correction, is the running sum relative to `m'`. Move the factor inside
the sum, then use Part 1 on each term.

**R4 · `rw [Finset.sum_mul]`** changes the **goal**. The lemma is
`Finset.sum_mul : (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a` (distributivity over a finite sum).
Placeholders: `{ι : Type} (s : Finset ι) (f : ι → ℝ) (b : ℝ)` (it holds in any semiring: `ℕ`, `ℤ`, `ℝ`
qualify).

| Before | After |
|---|---|
| `⊢ P ((∑ i ∈ s, f i) * b)` | `⊢ P (∑ i ∈ s, f i * b)` |

**R5 · `apply Finset.sum_congr rfl`** changes the **goal**. The lemma is
`Finset.sum_congr : s₁ = s₂ → (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g`: two sums are equal when they
run over the same set and agree term by term. `rfl` proves `s = s`; what is left is the term-by-term
equation. Placeholders: `{ι : Type} (s : Finset ι) (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∑ i ∈ s, f i = ∑ i ∈ s, g i` | `⊢ ∀ x ∈ s, f x = g x` |

**R6 · `intro i hi`** changes the **context**: `∀ x ∈ s, Q x` is `∀ x, x ∈ s → Q x`, so `intro` takes two
names, the index and the membership proof. Placeholders: `{ι : Type} (s : Finset ι) (Q : ι → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ x ∈ s, Q x` | `i : ι, hi : i ∈ s ⊢ Q i` |

**W2 · a factor times a sum, when you know the fact for one term** (guide W2, with
`h : ∀ i, f i * c = g i` in place of Part 1): R4, R5, R6, then `exact h i`.

```lean-goal
⊢ (∑ i ∈ s, f i) * c = ∑ i ∈ s, g i
⊢ ∑ i ∈ s, f i * c = ∑ i ∈ s, g i
⊢ ∀ x ∈ s, f x * c = g x
⊢ f i * c = g i
```

In the exercise, Part 1 plays the role of `h`: `exp_rescale (x i) m m'` is the equation for term `i`.

---

## Traps

- `rw` cannot rewrite under `∑ i ∈ s, …` when the pattern mentions the bound `i`. After R4,
  `rw [← Real.exp_add]` and `rw [exp_rescale]` both fail with "Did not find an occurrence of the
  pattern". Go term by term with R5 and R6 (or use `simp_rw`, which does rewrite under binders).
- `rw [← Real.exp_add]` alone leaves `Real.exp (x - m + (m - m'))`: the exponent is not simplified, and
  `rfl` does not see that it equals `x - m'`. Follow it with R2, or use R3.
- `rw [Finset.sum_mul]` needs the factor on the **right** of the sum, `(∑ …) * b`. For `b * ∑ …` the
  lemma is `Finset.mul_sum`.
- After R5 the bound variable may print as `x_1` (the spec already uses the name `x` for the scores).
  `intro i hi` gives it your own name.
- Plain `simp`, `grind`, `aesop` and `exact?` do not close Part 1: they do not merge exponentials unless
  you hand `simp` the lemma `← Real.exp_add`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `exp a * exp b → exp (a + b)` | `rw [← Real.exp_add]` | R1 |
| `a - b + (b - c) → a - c` | `rw [sub_add_sub_cancel]` | R2 |
| both at once, closes Part 1 | `simp [← Real.exp_add]` | R3 |
| `(∑ i ∈ s, f i) * b → ∑ i ∈ s, f i * b` | `rw [Finset.sum_mul]` | R4 |
| two sums over `s`, term by term | `apply Finset.sum_congr rfl` | R5 |
| open `∀ x ∈ s, …` | `intro i hi` | R6 |
| one term from Part 1 | `exact exp_rescale (x i) m m'` | |
| see the state | infoview | |
