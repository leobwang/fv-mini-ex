# M336 · Split-K with atomics in any arrival order: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (E001–E033), E174 (`Matrix`, `Matrix.of`, `ext i j`, `Matrix.mul_apply`) and
M335: the topic's model of a kernel as a function for **one thread** (`kernel …`) plus a **launch** (a
`Matrix.of` whose entry (i, j) the owning thread stores), and reindexing a sum through
`finProdFinEquiv : Fin a × Fin b ≃ Fin (a * b)`. **New here:** split-K, where S CTAs each own a strided
slice of K and add their partial sums into the same output with `atomicAdd`; the atomic adds as a left
fold over the arrival order (`List.foldl`); induction on a list with a **generalized** accumulator; and
`List.Perm` ("the same list, reordered") to say that every CTA arrives exactly once.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp only`/`have`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. `[Fintype α]` asks that `α` be
  finite, so that `∑ a : α` makes sense; `Fin n` and products `Fin a × Fin b` qualify.
- Bound variables get renamed when a rewrite rebuilds a sum (`∑ t` may come back as `∑ x`). The name
  does not matter: `exact`, `rfl` and `rw` compare terms up to it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Matrix (Fin m) (Fin (kc * S)) ℤ` | an integer matrix with M = m rows and K = kc·S columns (`A`); `B` is K × N with N = n |
| `Fin (kc * S)` | a flat K index k = 0, …, K − 1 |
| `finProdFinEquiv (kk, s)` | the flat index `s + S * kk`: step `kk` of CTA `s`'s grid-stride loop. The **first** component is the loop step `kk`, the **second** the CTA `s` |
| `kernel A B s i j` | the partial sum that thread (i, j) of CTA `s` computes over its K slice |
| `∑ s, kernel A B s i j` | all S partial sums for output (i, j) added up |
| `∑ y, ∑ x, f (x, y)` | the double loop over pairs with the **second** component outside |
| `List (Fin S)` | a list of CTA indices: an arrival order |
| `[]`, `a :: l` | the empty list; the list with first element `a` and the rest `l` |
| `List.foldl f c l` | start from `c`, then apply `f` to the running value and each element of `l`, left to right: `f (f c l₀) l₁ …` |
| `fun c s => c + x s` | one `atomicAdd`: the old value `c` plus CTA `s`'s contribution `x s` |
| `List.map f l` | the list of `f a` for `a` in `l`, in the same order |
| `l.sum`, `(List.map x l).sum` | the sum of a list's elements; `0` for `[]` |
| `l₁.Perm l₂` | `l₂` is a reordering of `l₁`: the same elements, each the same number of times (also written `l₁ ~ l₂`) |
| `List.finRange S` | the list `[0, 1, …, S − 1]` of every `s : Fin S` once, in order |
| `ih : ∀ (c : ℤ), …` | an induction hypothesis that holds for every start value (R6) |
| `case cons` | the goal for a list of the form `a :: l` |
| `↑x` with `x : Fin n` | the natural number `x` (W1) |
| `i_1`, `j_1`, `x_1` | a bound variable that Lean renamed to avoid a clash with `i`, `j`, `x` |

---

## Part 1 · `sum_kernel_eq_mul_entry`

Statement: the S partial sums that the threads (i, j) of all CTAs compute add up to entry (i, j) of `A * B`.
After unfolding, the left side is a double sum over (CTA `s`, loop step `kk`) and the right side one sum
over the flat K index. Reindex the right side by pairs (kk, s) and split it with `s` outside; then both
sides read the same entries of `A` and `B`.

### Unfolding under `∑` and expanding the product

**R1 · `simp only [d]`** changes the **goal**: a defined name is replaced by its body, also under `∑` and
`fun`. In `∑ s, kernel A B s i j` the call mentions the bound variable `s`, and `rw [kernel]` fails with
"Failed to rewrite using equation theorems for `kernel`". Placeholders: `{ι : Type} [Fintype ι]
(v : ι → ℤ)`, with the guide's `sq x = x * x`. Combine with R2 in one call: `simp only [d, Matrix.mul_apply]`.

| Before | After |
|---|---|
| `⊢ P (∑ t, sq (v t))` | `⊢ P (∑ x, v x * v x)` |

**R2 · `Matrix.mul_apply`** is the lemma `(M * N) i k = ∑ j, M i j * N j k`. Placeholders:
`{l m n : Type} [Fintype m] (M : Matrix l m ℤ) (N : Matrix m n ℤ) (i : l) (k : n)`.

| Before | After `rw [Matrix.mul_apply]` |
|---|---|
| `⊢ P ((M * N) i k)` | `⊢ P (∑ j, M i j * N j k)` |

### Reindexing the flat K sum by (step, CTA)

**R3 · `rw [← Equiv.sum_comp e]`** changes the **goal**. The lemma is
`Equiv.sum_comp : ∑ i, g (e i) = ∑ k, g k` for an equivalence `e : ι ≃ κ` (a bijection with inverse
`e.symm`). Right to left it turns a plain sum over `κ` into a sum over `ι`. Placeholders:
`{ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (g : κ → ℤ)`.

| Before | After |
|---|---|
| `⊢ P (∑ k, g k)` | `⊢ P (∑ i, g (e i))` |

**R4 · `rw [← Equiv.sum_comp finProdFinEquiv]` with several sums** changes the **goal**, and only one sum
in it. With `e := finProdFinEquiv : Fin a × Fin b ≃ Fin (a * b)` the pattern is a sum over a
`Fin (_ * _)`. In Part 1, after R1 and R2, the goal has three sums: `∑ s : Fin S` and `∑ kk : Fin kc` on
the left, `∑ k : Fin (kc * S)` on the right. Only the right one has the shape `Fin (_ * _)` (`S` and `kc`
are variables, not products), so that is the one rewritten. The guide shows the same choice with two
sums. Placeholders: `{c S : ℕ} (w : Fin S → ℤ) (v : Fin (c * S) → ℤ) (P : ℤ → ℤ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (∑ s, w s) (∑ p, v p)` | `⊢ P (∑ s, w s) (∑ i, v (finProdFinEquiv i))` |

**R5 · `rw [Fintype.sum_prod_type_right]`** changes the **goal**: a sum over pairs becomes a double sum
with the **second** component outside. The lemma is `∑ x, f x = ∑ y, ∑ x, f (x, y)`. In Part 1 the pair is
`(kk, s)` and the kernel's outer sum is over the CTA `s`, the second component, so this is the split that
matches. M335's `Fintype.sum_prod_type` puts the first component outside. Placeholders:
`{α β : Type} [Fintype α] [Fintype β] (f : α × β → ℤ)`.

| Before | After |
|---|---|
| `⊢ P (∑ p, f p)` | `⊢ P (∑ y, ∑ x, f (x, y))` |

**W1 · what the strided index computes.** Loop step 2 of CTA 3, with S = 4 CTAs: k = 3 + 4·2 = 11.
`rw [finProdFinEquiv_apply_val]`, then `rfl`:

```lean-goal
⊢ ↑(finProdFinEquiv (2, 3)) = 11
⊢ ↑(2, 3).2 + 4 * ↑(2, 3).1 = 11
```

**W2 · a grid-stride vector sum is the flat sum.** `stridedSum v = ∑ s, ∑ kk, v (fpf (kk, s))`. R1, then
R3/R4 on the only `Fin (_ * _)` sum, then R5, which closes the goal (`rw` tries `rfl`). This is the shape of
Part 1:

```lean-goal
⊢ stridedSum v = ∑ p, v p
⊢ ∑ s, ∑ kk, v (finProdFinEquiv (kk, s)) = ∑ p, v p
⊢ ∑ s, ∑ kk, v (finProdFinEquiv (kk, s)) = ∑ i, v (finProdFinEquiv i)
```

---

## Part 2 · `foldl_atomicAdd`

Statement: if the value `c0` is already at an address and the CTAs in the list `l` each atomically add
`x s` to it, in that order, the result is `c0` plus the sum of the `x s` that arrived. The proof is an
induction on `l`. The start value changes at every add (after the first add it is `c0 + x a`), so the
induction hypothesis must hold for **every** start value: induct with `generalizing c0`.

**R6 · `induction l generalizing c with`** changes the **goal list** and the **context**. One goal for
`[]` and one for `a :: l`. `generalizing c` takes `c` out of the context first, so `ih` begins with
`∀ c` and each case gets its own `c`. Write the cases as `| nil => …` and `| cons a l ih => …`.
Placeholders: `(Q : List ℕ → ℤ → Prop) (l : List ℕ) (c : ℤ)`.

| Before | After |
|---|---|
| `l : List ℕ, c : ℤ ⊢ Q l c` | `c : ℤ ⊢ Q [] c` and `ih : ∀ (c : ℤ), Q l c, c : ℤ ⊢ Q (a :: l) c` |

Without `generalizing`, `ih` is about the one fixed `c` (`ih : Q l c`), which is useless once the start
value has changed.

**R7 · `List.foldl_cons`** changes the **goal**: one step of a left fold. The lemma is
`List.foldl f b (a :: l) = List.foldl f (f b a) l`. When `f` is a `fun` (as in the exercise), `rw`
substitutes `b` and `a` into its body, so `(fun c s => c + x s) c0 a` shows up as `c0 + x a` (W3).
Placeholders: `{α β : Type} (f : β → α → β) (b : β) (a : α) (l : List α)`.

| Before | After `rw [List.foldl_cons]` |
|---|---|
| `⊢ P (List.foldl f b (a :: l))` | `⊢ P (List.foldl f (f b a) l)` |

Then `rw [ih]` uses the generalized hypothesis at the new start value (`c := c0 + x a`); `rw` finds that
value itself.

**R8 · `List.map_cons`** changes the **goal**. The lemma is `List.map f (a :: l) = f a :: List.map f l`.
Placeholders: `{α β : Type} (f : α → β) (a : α) (l : List α)`.

| Before | After `rw [List.map_cons]` |
|---|---|
| `⊢ P (List.map f (a :: l))` | `⊢ P (f a :: List.map f l)` |

**R9 · `List.sum_cons`** changes the **goal**. The lemma is `(a :: l).sum = a + l.sum`. Placeholders:
`(a : ℤ) (l : List ℤ)`.

| Before | After `rw [List.sum_cons]` |
|---|---|
| `⊢ P (a :: l).sum` | `⊢ P (a + l.sum)` |

**R10 · `add_assoc`** changes the **goal**. The lemma is `a + b + c = a + (b + c)` (`+` groups to the
left, so `a + b + c` is `(a + b) + c`). Placeholders: `(a b c : ℤ)`; any additive semigroup works.

| Before | After `rw [add_assoc]` |
|---|---|
| `⊢ P (a + b + c)` | `⊢ P (a + (b + c))` |

**W3 · a product fold** `l.foldl (fun p a => p * a) c = c * l.prod`, the multiplicative twin of Part 2:
R6 with `generalizing c`; the `[]` case by `simp`; in the `a :: l` case R7, `rw [ih]`, then
`List.prod_cons` and `mul_assoc` (the `prod`/`*` versions of R9 and R10), which closes the goal. The
`a :: l` case:

```lean-goal
⊢ List.foldl (fun p a => p * a) c (a :: l) = c * (a :: l).prod
⊢ List.foldl (fun p a => p * a) (c * a) l = c * (a :: l).prod
⊢ c * a * l.prod = c * (a :: l).prod
⊢ c * a * l.prod = c * (a * l.prod)
```

---

## Part 3 · `accum_eq_mul`

Statement: the launch `accum A B order`, where each address C[i*N + j] starts at 0 and receives the S
partial sums in its own arrival order `order i j`, equals `A * B`, for every family of orders in which
each `order i j` is a permutation of `List.finRange S`. Go to one entry with `ext i j`, unfold `accum`
with `rw [accum]` and read the entry (R11). Part 2 with `c0 := 0` and R12 turn the atomic adds into
`(List.map (fun s => kernel A B s i j) (order i j)).sum`. The permutation `h i j` replaces `order i j`
by `List.finRange S` (R13, R14), R15 turns that list sum into `∑ s`, and Part 1 finishes.

**R11 · `Matrix.of_apply`** changes the **goal**: the entry `Matrix.of f i j` becomes `f i j`; when `f` is
a `fun`, `i` and `j` are substituted into its body. Use it before Part 2: until then the fold is hidden
inside `Matrix.of (fun i j => …) i j` and `rw [foldl_atomicAdd]` does not find it. Placeholders:
`{m n : Type} (g : m → n → ℤ) (i : m) (j : n)`.

| Before | After `rw [Matrix.of_apply]` |
|---|---|
| `⊢ P (Matrix.of (fun r c => g r c * 2) i j)` | `⊢ P (g i j * 2)` |

**R12 · `zero_add`** changes the **goal**. The lemma is `0 + a = a`. Placeholders: `(a : ℤ)`.

| Before | After `rw [zero_add]` |
|---|---|
| `⊢ P (0 + a)` | `⊢ P a` |

**R13 · `List.Perm.map`** changes the **context** when used in a `have` (or builds a term inside `rw`).
From `hp : l₁.Perm l₂` it gives `hp.map f : (List.map f l₁).Perm (List.map f l₂)`: mapping both lists
keeps them reorderings of each other. Placeholders: `{α β : Type} (f : α → β) (l₁ l₂ : List α)`. In Part 3,
`hp` is `h i j`, and `f` may be written `_` inside `rw`; Lean finds it from the goal.

| Before | After `have hm := hp.map f` |
|---|---|
| `hp : l₁.Perm l₂ ⊢ G` | `hm : (List.map f l₁).Perm (List.map f l₂) ⊢ G` |

**R14 · `List.Perm.sum_eq`** changes the **goal**. From `hp : l₁.Perm l₂` it gives
`hp.sum_eq : l₁.sum = l₂.sum`: reordering does not change a sum over `ℤ` (an additive commutative monoid).
Combine with R13: `rw [(hp.map f).sum_eq]`. Placeholders: `(l₁ l₂ : List ℤ) (hp : l₁.Perm l₂)`.

| Before | After `rw [hp.sum_eq]` |
|---|---|
| `hp : l₁.Perm l₂ ⊢ P l₁.sum` | `⊢ P l₂.sum` |

**R15 · `rw [← Fin.sum_univ_def]`** changes the **goal**. The lemma is
`Fin.sum_univ_def : ∑ i, f i = (List.map f (List.finRange n)).sum`; backwards it turns the list sum over
`[0, …, n − 1]` into the `Finset` sum `∑ i`. Placeholders: `{n : ℕ} (f : Fin n → ℤ)`.

| Before | After |
|---|---|
| `⊢ P (List.map f (List.finRange n)).sum` | `⊢ P (∑ i, f i)` |

**W4 · a warp's 4 values arrive in any order `l`.** With `hp : l.Perm (List.finRange 4)`: R13 with R14,
then R15, which closes the goal:

```lean-goal
⊢ (List.map v l).sum = ∑ i, v i
⊢ (List.map v (List.finRange 4)).sum = ∑ i, v i
```

---

## Traps

- `rw [kernel]` on `∑ s, kernel A B s i j` fails with "Failed to rewrite using equation theorems for
  `kernel`": the call is under `∑ s` and mentions `s`. Use `simp only [kernel, Matrix.mul_apply]` (R1, R2).
- `simp only [kernel]` without `Matrix.mul_apply` leaves `(A * B) i j`, and R3/R4 then find no
  `Fin (_ * _)` sum ("Did not find an occurrence of the pattern ∑ i, ?g i").
- `rw [Equiv.sum_comp finProdFinEquiv]` (no `←`) looks for a sum `∑ i, g (finProdFinEquiv i)`, which the
  goal does not have yet. You want the other direction, on the flat sum.
- Which sum R4 rewrites: the only one over a `Fin (_ * _)`, i.e. the right-hand flat K sum. The sums over
  `Fin S` and `Fin kc` on the left do not match the pattern.
- `Fintype.sum_prod_type` (M335's split) leaves
  `∑ x, ∑ kk, … (kk, x) … = ∑ x, ∑ y, … (x, y) …`: the two sides loop in different orders. In
  `finProdFinEquiv (kk, s)` the CTA `s` is the **second** component (the `s` in `s + S·kk`), so use
  `Fintype.sum_prod_type_right` (R5).
- `induction l` without `generalizing c0` gives `ih : List.foldl (fun c s => c + x s) c0 l = …` for the
  original `c0` only; after R7 the goal has start value `c0 + x a`, and `rw [ih]` fails with "Did not find
  an occurrence of the pattern".
- `rw [ih]` before `rw [List.foldl_cons]` fails too: the goal still has `(a :: l)`, not `l`.
- In Part 3, `rw [accum, foldl_atomicAdd]` fails: after `rw [accum]` the fold sits inside
  `Matrix.of (fun i j => …) i j`. Put R11 (`Matrix.of_apply`) in between.
- Forgetting `zero_add` leaves `0 + (A * B) i j = (A * B) i j` at the end: `rw` closes a goal only by
  `rfl`, and `0 + x = x` is not `rfl`-true for a variable `x` here.
- The permutation hypothesis is per address: use `h i j`, not `h`. Each address may see its own order.
- `simp`, `grind`, `aesop`, `exact?` and `try?` prove none of the three parts on their own; the
  reindexing (Part 1), the generalized induction (Part 2) and the permutation (Part 3) are steps you write.
- A failing `rw` here may add "Note: The target expression is not type-correct under the `instances`
  transparency level … function expected". The note is harmless; read the first error line
  ("Did not find an occurrence of the pattern").
- `rw` already closes `x = x`, so a trailing `rfl` after the last rewrite fails with "No goals".
- All values are in `ℤ`, so the arrival order cannot change the result: the only thing that matters is
  that every CTA arrives exactly once (the `Perm` hypothesis). The next problem, M337, shows that with
  floating-point adds the order does matter.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a definition under `∑` | `simp only [d]` | R1 |
| entry of a product → sum | `rw [Matrix.mul_apply]` | R2 |
| sum over `κ` → sum over `ι` through `e : ι ≃ κ` | `rw [← Equiv.sum_comp e]` | R3 |
| flat `Fin (a * b)` sum → sum over pairs (loop step `kk`, CTA `s`) | `rw [← Equiv.sum_comp finProdFinEquiv]` (hits the `Fin (_ * _)` sum) | R4, W2 |
| `finProdFinEquiv (kk, s)` | `s + S * kk` | W1 |
| pair sum → double sum, SECOND component outside | `rw [Fintype.sum_prod_type_right]` | R5 |
| pair sum → double sum, first component outside | `rw [Fintype.sum_prod_type]` | M335 |
| list induction, hypothesis for every accumulator | `induction l generalizing c with \| nil => … \| cons a l ih => …` | R6, W3 |
| one step of `foldl` | `rw [List.foldl_cons]` | R7 |
| `map f (a :: l)` → `f a :: map f l` | `rw [List.map_cons]` | R8 |
| `(a :: l).sum` → `a + l.sum` | `rw [List.sum_cons]` | R9 |
| `a + b + c` → `a + (b + c)` | `rw [add_assoc]` | R10 |
| entry of `Matrix.of` | `rw [Matrix.of_apply]` | R11 |
| `0 + a` → `a` | `rw [zero_add]` | R12 |
| map a permutation | `hp.map f` | R13 |
| a reordered list has the same sum | `rw [(hp.map f).sum_eq]` | R13, R14, W4 |
| list sum over `List.finRange n` → `∑ i` | `rw [← Fin.sum_univ_def]` | R15 |
| matrix equation → entry (i, j) | `ext i j` | TACTIC_STATES |
| see the state | infoview | |
