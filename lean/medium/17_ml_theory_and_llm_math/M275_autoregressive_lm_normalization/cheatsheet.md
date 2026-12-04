# M275 · An autoregressive model defines a distribution over sequences: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular structural recursion (E002), `exact`
(E003), `rw` (E009), `simp` and `simp only` (E010), and induction on `ℕ` and on lists (E014, E015).
`induction … generalizing` (R1) comes from E085, `norm_num` from E036, `∑` over a finite type from
E042 and E070, and rewriting under binders with `simp` from E064; this problem uses them and explains
them again. **New here:** sums over all sequences `s : Fin T → V` of a fixed length; `List.ofFn`;
re-indexing a sum through an equivalence (`Fin.consEquiv`, `Equiv.sum_comp`); splitting a sum over
pairs (`Fintype.sum_prod_type`); pulling a factor out of a sum (`Finset.mul_sum`) under another sum;
and why the induction must be generalized over a context that grows at every step.

Why it matters: a language model only ever outputs next-token distributions `model ctx`. Sampling a
sequence token by token (each token appended to the context) gives the sequence the probability
`seqProb model ctx s`, a product of next-token probabilities (the chain rule). Part 1 and Part 2
prove that this really is a probability distribution on sequences of each length `T`. Part 3 proves
that it is consistent across lengths: the probability of a prefix `s` is what you get by summing over
every way to continue it.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `simp only` or `exact`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the
proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. In R1 and R2, `P : ℕ → List α → Prop` is the whole statement
  being proved by induction.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{α : Type} [Fintype α]` is any finite type (`Bool`,
  `Fin 5`, a vocabulary `V`), which a `∑` over all its elements needs. `Fin m → α` is then finite too.
- **Roles.** The guide's `pw w k s` (multiply the weights `w k a₀ * w (k + 1) a₁ * …` along `s`)
  plays the role of `seqProb model ctx s`: its weight `w` plays `model`, and its counter `k`, which
  becomes `k + 1` at each step, plays the context `ctx`, which becomes `ctx ++ [v]`. `F : List α → ℝ`
  stands for "`seqProb model ctx` applied to a list"; `c`, `g` and `S` in R10 and R11 stand for
  `model ctx`, the terms of the inner sum, and the inner sum itself.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `List V` | a finite list of tokens; `[]` is empty, `v :: s` is `v` followed by `s`, `ctx ++ [v]` appends `v` at the end |
| `model ctx v` | the probability the model gives to next token `v` after the context `ctx` |
| `seqProb model ctx s` | the probability of generating exactly `s` after `ctx`; `1` for `s = []` |
| `Fin T → V` | a sequence of `T` tokens, indexed `0, …, T - 1` |
| `List.ofFn s` | the list `[s 0, s 1, …, s (T - 1)]` |
| `∑ s, f s` | the sum over every element of a finite type: here every token, or every sequence of a length |
| `∑ x, ∑ y, f (x, y)` | a sum over pairs, done as a double sum (R7) |
| `(Fin.consEquiv fun i => α) (a, f)` | the sequence that starts with the token `a` and continues with `f` (R6) |
| `Fin.cons a f` | the same sequence as a function: `0 ↦ a`, `i.succ ↦ f i` (R8) |
| `i.succ` | the index `i + 1` in `Fin (m + 1)`, for `i : Fin m` |
| `List.ofFn fun i => f i` | the same as `List.ofFn f`: Lean shows the function unevaluated (η-expanded) |
| `a :: s ++ t` | `(a :: s) ++ t` (R13) |
| `case nil`, `case cons`, `case zero`, `case succ` | the two goals of an induction (R1) |

---

## Part 1 · `seqProb_nonneg`

Statement: if every next-token probability is `≥ 0`, then `0 ≤ seqProb model ctx s` for every context
and sequence. The proof is an induction on `s`, and the context grows at each step.

**R1 · `induction s generalizing k with | nil => … | cons a s ih => …`** changes the **goal list and the
context**. One goal becomes two: the `nil` goal (`s = []`) and the `cons` goal (`s = a :: s`, with the
induction hypothesis `ih` about the shorter `s`). `generalizing k` puts `∀ k` in front of `ih`, so you
can use it at another value: `ih (k + 1)`. The guide writes each arm as `?_` so both goals stay open; in
a proof write the arm's tactics after `=>`. `induction T generalizing ctx with | zero => … | succ T ih
=> …` is the same for a natural number `T`. Placeholders: `{α : Type} (P : ℕ → List α → Prop)
(k : ℕ) (s : List α)`.

| Before | After |
|---|---|
| `⊢ P k s` | `k : ℕ ⊢ P k []`, `ih : ∀ (k : ℕ), P k s, k : ℕ ⊢ P k (a :: s)` |

**R2 · `induction s with | nil => … | cons a s ih => …`** (no `generalizing`) changes the same things,
but `ih` is about the fixed `k` only. When the recursion moves to `k + 1` (or `ctx ++ [v]`), this `ih`
is useless. Placeholders: as in R1, with `k` fixed.

| Before | After |
|---|---|
| `⊢ P k s` | `⊢ P k []`, `ih : P k s ⊢ P k (a :: s)` |

**R3 · `rw [pw]`** changes the **goal**: it rewrites with the equation of the definition that matches,
`pw w k [] = 1` or `pw w k (a :: s) = w k a * pw w (k + 1) s`. The list must be a literal `[]` or
`a :: s`. When the result is `1 = 1`, `rw` closes the goal by itself. Placeholders:
`{α : Type} (w : ℕ → α → ℝ) (k : ℕ) (a : α) (s : List α)`.

| Before | After |
|---|---|
| `⊢ P (pw w k (a :: s))` | `⊢ P (w k a * pw w (k + 1) s)` |

**R4 · `exact mul_nonneg ha hb`** **closes** the goal. The lemma is `mul_nonneg : 0 ≤ a → 0 ≤ b →
0 ≤ a * b`. Its arguments can be terms such as `h0 ctx v` or `ih (ctx ++ [v])`. Placeholders:
`(a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)`.

| Before | After |
|---|---|
| `ha : 0 ≤ a, hb : 0 ≤ b ⊢ 0 ≤ a * b` | no goals |

**W1: the `cons` step for `pw`, using `ih` at `k + 1`** (R3, then R4 with `ih (k + 1)`):

```lean-goal
⊢ 0 ≤ pw w k (a :: s)
⊢ 0 ≤ w k a * pw w (k + 1) s
```

The `rw [pw]` only shows you the product: `exact mul_nonneg (hw k a) (ih (k + 1))` alone also closes
`0 ≤ pw w k (a :: s)` (guide W1b), because `exact` unfolds the definition (R12).

---

## Part 2 · `sum_seqProb_eq_one`

Statement: if every next-token distribution sums to `1`, then for every length `T` and context `ctx`,
`∑ s : Fin T → V, seqProb model ctx (List.ofFn s) = 1`. Induct on `T`, generalizing `ctx` (R1). The
step splits each sequence of length `T + 1` into its first token `x` and a sequence of length `T`.

### Length 0

**R5 · `simp`** changes the **goal**: a sum over all sequences of length 0 has one term, and that
sequence's list is `[]`. Placeholders: `{α : Type} [Fintype α] (F : List α → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ s, F (List.ofFn s))` | `⊢ P (F [])` |

In the exercise this leaves `seqProb model ctx [] = 1`, and `rw [seqProb]` closes it (R3).

### Length T + 1: split off the first token

**R6 · `rw [← (Fin.consEquiv _).sum_comp]`** changes the **goal**: a sum over sequences of length
`m + 1` becomes a sum over pairs (first token, rest). `Fin.consEquiv _ : α × (Fin m → α) ≃
(Fin (m + 1) → α)` is a bijection (`≃`), and `Equiv.sum_comp e g : ∑ i, g (e i) = ∑ i, g i` says
that re-indexing a sum through a bijection does not change it. `←` uses it right to left. Lean fills
`_` with `fun i => α` itself. Placeholders: `{α : Type} [Fintype α] {m : ℕ} (F : List α → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ s, F (List.ofFn s))` | `⊢ P (∑ i, F (List.ofFn ((Fin.consEquiv fun i => α) i)))` |

**R7 · `rw [Fintype.sum_prod_type]`** changes the **goal**: a sum over pairs becomes a double sum.
The lemma is `∑ x, f x = ∑ x, ∑ y, f (x, y)` for `x` in a product type `β × γ`. Placeholders:
`{β γ : Type} [Fintype β] [Fintype γ] (f : β × γ → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ p, f p)` | `⊢ P (∑ x, ∑ y, f (x, y))` |

**R8 · `simp only [List.ofFn_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]`** changes the
**goal**: the list of the sequence `(a, f)` becomes `a :: List.ofFn f`. `List.ofFn_succ : List.ofFn f
= f 0 :: List.ofFn fun i => f i.succ` splits off the first entry; `Fin.consEquiv_apply` turns the
equivalence into `Fin.cons a f`; `Fin.cons_zero : Fin.cons a f 0 = a` and `Fin.cons_succ :
Fin.cons a f i.succ = f i` evaluate it. In the exercise all four go in one `simp only`. Placeholders:
`{α : Type} {m : ℕ} (F : List α → ℝ) (a : α) (f : Fin m → α)`.

| Before | After `List.ofFn_succ` | After `Fin.consEquiv_apply` | After `Fin.cons_zero, Fin.cons_succ` |
|---|---|---|---|
| `⊢ P (F (List.ofFn ((Fin.consEquiv fun x => α) (a, f))))` | `⊢ P (F ((Fin.consEquiv fun x => α) (a, f) 0 :: List.ofFn fun i => (Fin.consEquiv fun x => α) (a, f) i.succ))` | `⊢ P (F (Fin.cons a f 0 :: List.ofFn fun i => Fin.cons a f i.succ))` | `⊢ P (F (a :: List.ofFn fun i => f i))` |

**W2: split off the first token of every sequence** (R6 → R7 → R8; the `simp only` closes the goal):

```lean-goal
⊢ ∑ s, F (List.ofFn s) = ∑ a, ∑ f, F (a :: List.ofFn f)
⊢ ∑ i, F (List.ofFn ((Fin.consEquiv fun i => α) i)) = ∑ a, ∑ f, F (a :: List.ofFn f)
⊢ ∑ x, ∑ y, F (List.ofFn ((Fin.consEquiv fun i => α) (x, y))) = ∑ a, ∑ f, F (a :: List.ofFn f)
```

### Length T + 1: factor and use the hypotheses

**R9 · `simp only [pw]`** changes the **goal**: the same equations as R3, but `simp only` also rewrites
under the binder `∑ x`, where `rw` fails. Placeholders: `{α : Type} [Fintype α] (w : ℕ → α → ℝ)
(k : ℕ) (s : List α)`.

| Before | After |
|---|---|
| `⊢ P (∑ x, pw w k (x :: s))` | `⊢ P (∑ x, w k x * pw w (k + 1) s)` |

**R10 · `simp only [← Finset.mul_sum]`** changes the **goal**: a factor common to every term moves out
of the sum. The lemma is `Finset.mul_sum : a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i`, used right to left.
Here the factor `c x` mentions the outer bound variable `x`, so `rw` cannot reach it; at the top level
`rw [← Finset.mul_sum]` works (W4). Placeholders: `{β γ : Type} [Fintype β] [Fintype γ] (c : β → ℝ)
(g : β → γ → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x, ∑ y, c x * g x y)` | `⊢ P (∑ x, c x * ∑ i, g x i)` |

**R11 · `simp only [ih]`, then `simp only [mul_one]`** changes the **goal**. With `ih : ∀ x, S x = 1`,
`simp only` rewrites every `S (…)` to `1`, choosing the argument itself, even one that mentions the
bound `x` (in the exercise: `ih (ctx ++ [x])`). `rw [ih]` cannot. `mul_one : a * 1 = a` then clears
the `* 1`. In the exercise, `ih`'s sum shows as `List.ofFn fun i_1 => i i_1`; `simp only` matches it
anyway. Placeholders: `{β : Type} [Fintype β] (c S : β → ℝ) (ih : ∀ x, S x = 1)`.

| Before | After `simp only [ih]` | After `simp only [mul_one]` |
|---|---|---|
| `ih : ∀ (x : β), S x = 1 ⊢ P (∑ x, c x * S x)` | `⊢ P (∑ x, c x * 1)` | `⊢ P (∑ x, c x)` |

**W3: inner sums equal to 2** (R9, R10, then R11 with `hS : ∀ j, ∑ f, pw w j (List.ofFn f) = 2`; the
last `simp only` closes the goal). The list starts in the form R8 leaves, `List.ofFn fun i => f i`, and
after R10 the inner sum shows `List.ofFn fun i_1 => i i_1`; `simp only [hS]` still matches it:

```lean-goal
⊢ ∑ a, ∑ f, pw w k (a :: List.ofFn fun i => f i) = ∑ a, w k a * 2
⊢ ∑ x, ∑ x_1, w k x * pw w (k + 1) (List.ofFn fun i => x_1 i) = ∑ a, w k a * 2
⊢ ∑ x, w k x * ∑ i, pw w (k + 1) (List.ofFn fun i_1 => i i_1) = ∑ a, w k a * 2
```

---

## Part 3 · `sum_seqProb_append`

Statement: `∑ s' : Fin T → V, seqProb model ctx (s ++ List.ofFn s') = seqProb model ctx s`. Summing
over every continuation of length `T` gives back the probability of the prefix `s`. Induct on `s`,
generalizing `ctx` (R1). The `[]` case is Part 2. The `v :: s` case factors out `model ctx v`.

**R12 · `exact h` up to unfolding** **closes** the goal when it is `h`'s type after unfolding
definitions: `[] ++ t` unfolds to `t`, `pw w k []` to `1`, `pw w k (a :: s)` to `w k a * pw w (k + 1) s`.
So no rewriting is needed before `exact`. In the `[]` case of Part 3 the goal unfolds to
`sum_seqProb_eq_one` at `ctx`. Placeholders: `{α : Type} [Fintype α] {m : ℕ} (F : List α → ℝ)
(w : ℕ → α → ℝ) (k : ℕ)`.

| Before | After |
|---|---|
| `h : ∑ s, F (List.ofFn s) = 1 ⊢ ∑ s, F ([] ++ List.ofFn s) = pw w k []` | no goals |

**R13 · `simp only [List.cons_append]`** changes the **goal**.
`List.cons_append : a :: as ++ bs = a :: (as ++ bs)` moves the first token to the front, where the
equation of `seqProb` can match it (R9). Under `∑ x` with the appended list mentioning `x`, `rw`
fails, so use `simp only`, together with the equations of the definition in one call.
Placeholders: `{α : Type} [Fintype α] {m : ℕ} (F : List α → ℝ) (a : α) (s : List α)`.

| Before | After |
|---|---|
| `⊢ P (∑ x, F (a :: s ++ List.ofFn x))` | `⊢ P (∑ x, F (a :: (s ++ List.ofFn x)))` |

**W4: at the top level `rw` works** (`rw [← Finset.mul_sum]`, then `rw [ih]`, which closes
`c * r = c * r`). In the `v :: s` case of Part 3 the factor `model ctx v` does not mention the summed
variable, and the goal is exactly this shape:

```lean-goal
⊢ ∑ f, c * G f = c * r
⊢ c * ∑ i, G i = c * r
```

---

## Traps

- Without `generalizing ctx`, `ih` is about the original `ctx` only (R2). The step needs it at
  `ctx ++ [v]`: `ih (ctx ++ [v])` fails with "Function expected", and `exact … ih` fails with a type
  mismatch between `seqProb model ctx s` and `seqProb model (ctx ++ [v]) s`.
- `rw` cannot rewrite under `∑ x` when the pattern mentions `x`. In Part 2 every step after R7 fails
  with `rw` ("Did not find an occurrence of the pattern", or "Failed to rewrite using equation
  theorems for `seqProb`"). Use `simp only` (R8–R11). The same holds for `v :: s ++ List.ofFn s'` in
  Part 3 (R13).
- `rw [seqProb]` needs a literal `[]` or `v :: s`. On `seqProb model ctx (List.ofFn s)` it fails:
  first split off a token (R6–R8) or evaluate the length-0 sum (R5).
- `rw [← (Fin.consEquiv _).sum_comp]` needs the sum to range over `Fin (T + 1) → V`. In the `succ` case
  of `induction T` it does; on `Fin T → V` with an unknown `T` there is no first token to split off.
- After R8 the inner sum shows `List.ofFn fun i_1 => i i_1`, not `List.ofFn i`. Do not try to
  rewrite it first: `simp only [ih]` matches it as it is (W3).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction with a parameter that changes | `induction s generalizing ctx with \| nil => … \| cons v s ih => …` | R1 |
| the same on a length | `induction T generalizing ctx with \| zero => … \| succ T ih => …` | R1 |
| one equation of a recursive definition | `rw [seqProb]` (top level) / `simp only [seqProb]` (under `∑`) | R3, R9 |
| `0 ≤ a * b` | `exact mul_nonneg ha hb` | R4 |
| `0 ≤ 1` | `norm_num` | TACTIC_STATES |
| sum over sequences of length 0 | `simp` | R5 |
| sequences of length `m + 1` → (first token, rest) | `rw [← (Fin.consEquiv _).sum_comp]` | R6 |
| sum over pairs → double sum | `rw [Fintype.sum_prod_type]` | R7 |
| list of `(a, f)` → `a :: List.ofFn f` | `simp only [List.ofFn_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]` | R8 |
| `∑ y, c * g y` → `c * ∑ y, g y` | `simp only [← Finset.mul_sum]` (under `∑`) / `rw [← Finset.mul_sum]` (top level) | R10, W4 |
| use `ih : ∀ c, … = 1` under `∑` | `simp only [ih, mul_one]` | R11 |
| use an earlier theorem, up to unfolding `[] ++` and `seqProb … []` | `exact sum_seqProb_eq_one model ctx h1` | R12 |
| `a :: s ++ t` → `a :: (s ++ t)` | `simp only [List.cons_append]` | R13 |
| see the state | infoview | |
