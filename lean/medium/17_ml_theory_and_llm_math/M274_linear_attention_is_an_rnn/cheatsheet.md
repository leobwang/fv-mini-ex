# M274 · Causal linear attention is a recurrent network: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `intro`, `have` (E021) and `constructor`.
Induction on ℕ and unfolding one equation of a recursive definition come from E014 (R1, R2 recall them);
`unfold` comes from E151 (R6). **New here:** Mathlib's vector and matrix notation for attention: the dot
product `u ⬝ᵥ w`, a row vector times a matrix `r ᵥ* A`, the outer product `vecMulVec u w`; sums over a
prefix `∑ j ∈ range n` and the two lemmas that peel them (`Finset.sum_range_zero`,
`Finset.sum_range_succ`); and the lemmas that move a query vector into a sum (`Matrix.vecMul_sum`,
`dotProduct_sum`) and through an outer product (`Matrix.vecMul_vecMulVec`).

Why it matters: causal linear attention (Katharopoulos et al., 2020) replaces `exp (q ⬝ k)` by a product
of feature maps, so step `t` outputs `num t / den t` with `num t = ∑ j ≤ t, (q t ⬝ᵥ k j) • v j`. Written
that way, step `t` reads all `t + 1` past tokens. The theorem says the same numbers come from a fixed-size
state, a d×e matrix `S` and a vector `z`, updated once per token: a recurrent network whose work per token
is O(d·e), independent of `t`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw` or `simp only`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ℝ → Prop`, or `P : M → Prop` for a sum of vectors or matrices).
  The step changes only the part inside `P (…)`, wherever it sits in a larger goal.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `{M : Type} [AddCommMonoid M]` is any type with `+` and `0`
  where sums make sense: `ℝ`, vectors `Fin e → ℝ`, matrices `Matrix (Fin d) (Fin e) ℝ`.
- Which guide object plays which role:
  - `cum a` (a running product, `cum a 0 = 1`, `cum a (n + 1) = cum a n * a n`) plays the recursive
    states `S k v` and `z k` for `rw` (R2) and induction (W1).
  - `pre f t = ∑ j ∈ range (t + 1), f j` plays `num` and `den` for `unfold` (R6).
  - `r` plays the query `q t`; `u j` and `w j` play `k j` and `v j`; `A i` plays one matrix summand.
  - In R5, `F` plays `S k v` (or `z k`) and `G` its prefix sum.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin d → ℝ` | a real vector with `d` entries |
| `ℕ → Fin d → ℝ` | a stream of vectors: `k j` is the key of token `j` |
| `Matrix (Fin d) (Fin e) ℝ` | a d×e real matrix; `0` is the zero matrix |
| `u ⬝ᵥ w` | the dot product `∑ i, u i * w i` (a real number) |
| `r ᵥ* A` | the row vector `r` times the matrix `A`: entry `j` is `∑ i, r i * A i j` |
| `vecMulVec u w` | the outer product `u wᵀ`: the matrix with entry `(i, j)` equal to `u i * w j` |
| `c • w` | the vector `w` scaled by the number `c` |
| `range n` | the finset `{0, 1, …, n - 1}`; `range (t + 1)` is `{0, …, t}`, the tokens up to `t` |
| `∑ j ∈ range n, f j` | `f 0 + f 1 + … + f (n - 1)`; for `n = 0` it is `0` |
| `∑ x ∈ range n, f x` | the same sum; after a rewrite Lean may rename the bound variable to `x` or `i` |
| `case zero`, `case succ` | the two goals made by `induction n` (R1) |
| `ih : P n` | the induction hypothesis: the statement for `n` |
| `(fun j => …) j` | the function applied to `j`, not yet simplified (W3) |

---

## Part 1 · `recurrent_eq_parallel`

Statement: for every step `t`, `q t ᵥ* S k v (t + 1) = num q k v t` and `q t ⬝ᵥ z k (t + 1) = den q k t`.
Do not induct on `t` here (Traps). Instead prove, for every `n`, that the state after `n` tokens is a
prefix sum: `S k v n = ∑ j ∈ range n, vecMulVec (k j) (v j)` and `z k n = ∑ j ∈ range n, k j`. Then the
query enters only at the end, and it moves inside the sum.

### The state after n tokens is a prefix sum

**R1 · `induction n with | zero => ?_ | succ n ih => ?_`** changes the **goal list and the context**: one
goal becomes the `zero` goal and the `succ` goal. In the `succ` goal the context gains `ih : P n`. In the
exercise write the tactics directly after each `=>`. Placeholders: `(P : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P n` | `⊢ P 0`, `ih : P n ⊢ P (n + 1)` |

**R2 · `rw [cum]`** changes the **goal**: it replaces `cum a 0` or `cum a (n + 1)` by the right side of the
matching equation of the recursive definition. `cum a n` with an unknown `n` matches neither equation:
`rw` leaves it alone when another occurrence matches (third row), and fails with "Failed to rewrite using
equation theorems" when nothing else does.
`rw [S]` and `rw [z]` work the same way on the exercise's states. Placeholders:
`(a : ℕ → ℝ) (n : ℕ)`; in the third row `P : ℝ → ℝ → Prop`.

| Before | After |
|---|---|
| `⊢ P (cum a (n + 1))` | `⊢ P (cum a n * a n)` |
| `⊢ P (cum a 0)` | `⊢ P 1` |
| `⊢ P (cum a n) (cum a (n + 1))` | `⊢ P (cum a n) (cum a n * a n)` |

**R3 · `rw [Finset.sum_range_zero]`** changes the **goal**. The lemma is
`Finset.sum_range_zero f : ∑ k ∈ range 0, f k = 0`: the empty sum is `0` (the zero vector, the zero
matrix). When the goal becomes `0 = 0`, `rw` closes it. Placeholders:
`{M : Type} [AddCommMonoid M] (f : ℕ → M)`.

| Before | After |
|---|---|
| `⊢ P (∑ j ∈ range 0, f j)` | `⊢ P 0` |

**R4 · `rw [Finset.sum_range_succ]`** changes the **goal**. The lemma is
`Finset.sum_range_succ f n : ∑ x ∈ range (n + 1), f x = ∑ x ∈ range n, f x + f n`: the last term splits
off. It rewrites only a bound written `n + 1`, so in the `succ` goal it leaves the `range n` sum from
`ih` alone and changes the right side. Placeholders: `{M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ j ∈ range (n + 1), f j)` | `⊢ P (∑ x ∈ range n, f x + f n)` |

In the `succ` goal, `rw [S, ih, Finset.sum_range_succ]` (R2, then `rw [ih]`, then R4) makes both sides
`∑ x ∈ range n, … + vecMulVec (k n) (v n)`, and `rw` closes the goal.

**W1: a running product is a product over `range n`** (R1; then R2 and `Finset.prod_range_zero`, the `∏`
mirror of R3; then R2, `rw [ih]` and `Finset.prod_range_succ`, the `∏` mirror of R4). Each `rw` line
closes its goal:

```lean-goal
⊢ ∀ (n : ℕ), cum a n = ∏ j ∈ range n, a j
⊢ cum a n = ∏ j ∈ range n, a j
⊢ cum a 0 = ∏ j ∈ range 0, a j
⊢ cum a (n + 1) = ∏ j ∈ range (n + 1), a j
```

### Reading the state with the query

**R5 · `rw [hF]`** changes the **goal**. `hF : ∀ n, F n = G n` holds for every `n`; `rw` finds the first
`F _` in the goal and picks `n` itself (here `n := t + 1`). Your `hS` and `hz` are used this way.
Placeholders: `(F G : ℕ → ℝ) (hF : ∀ n, F n = G n) (t : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (F (t + 1))` | `⊢ P (G (t + 1))` |

**R6 · `unfold pre`** changes the **goal**: the defined name is replaced by its body. `unfold num` and
`unfold den` work the same way. Placeholders: `(f : ℕ → ℝ) (t : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (pre f t)` | `⊢ P (∑ j ∈ range (t + 1), f j)` |

**R7 · `rw [Matrix.vecMul_sum]`** changes the **goal**. The lemma is
`Matrix.vecMul_sum r s A : r ᵥ* ∑ i ∈ s, A i = ∑ i ∈ s, r ᵥ* A i`: a row vector times a sum of matrices
is the sum of the products. Placeholders: `{m n : ℕ} (r : Fin m → ℝ) (s : Finset ℕ)
(A : ℕ → Matrix (Fin m) (Fin n) ℝ)`.

| Before | After |
|---|---|
| `⊢ P (r ᵥ* ∑ i ∈ s, A i)` | `⊢ P (∑ i ∈ s, r ᵥ* A i)` |

**R8 · `rw [dotProduct_sum]`** changes the **goal**. The lemma is
`dotProduct_sum u s w : u ⬝ᵥ ∑ i ∈ s, w i = ∑ i ∈ s, u ⬝ᵥ w i`. It is a root name (no `Matrix.`
prefix). Placeholders: `{m : ℕ} (u : Fin m → ℝ) (s : Finset ℕ) (w : ℕ → Fin m → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (u ⬝ᵥ ∑ i ∈ s, w i)` | `⊢ P (∑ i ∈ s, u ⬝ᵥ w i)` |

**R9 · `simp only [Matrix.vecMul_vecMulVec]`** changes the **goal**. The lemma is
`Matrix.vecMul_vecMulVec r u w : r ᵥ* vecMulVec u w = (r ⬝ᵥ u) • w`: a row vector times the outer product
`u wᵀ` is `w` scaled by the number `r ⬝ᵥ u`. Every such product sits under `∑ j`, where `rw` cannot
reach; `simp only` rewrites there (Traps). If both sides then agree, `simp only` closes the goal.
Placeholders: `{m n : ℕ} (r : Fin m → ℝ) (s : Finset ℕ) (u : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ j ∈ s, r ᵥ* vecMulVec (u j) (w j))` | `⊢ P (∑ x ∈ s, (r ⬝ᵥ u x) • w x)` |

**W2: a row vector times a sum of three outer products** (R7, then R9, which closes the goal):

```lean-goal
⊢ r ᵥ* ∑ j ∈ range 3, vecMulVec (u j) (w j) = ∑ j ∈ range 3, (r ⬝ᵥ u j) • w j
⊢ ∑ i ∈ range 3, r ᵥ* vecMulVec (u i) (w i) = ∑ j ∈ range 3, (r ⬝ᵥ u j) • w j
```

**W3: a prefix sum of dot products is one dot product with a prefix sum** (R6, then R8, which closes the
goal). `unfold` leaves `(fun j => u ⬝ᵥ w j) j`; it means `u ⬝ᵥ w j`, and the `rfl` that `rw` tries at the
end sees through it:

```lean-goal
⊢ pre (fun j => u ⬝ᵥ w j) t = u ⬝ᵥ ∑ j ∈ range (t + 1), w j
⊢ ∑ j ∈ range (t + 1), (fun j => u ⬝ᵥ w j) j = u ⬝ᵥ ∑ j ∈ range (t + 1), w j
```

---

## Traps

- A plain `induction t` on the theorem itself gets stuck. The query `q t` moves with `t`: in the `succ`
  goal the hypothesis is
  `ih : q t ᵥ* S k v (t + 1) = num q k v t ∧ q t ⬝ᵥ z k (t + 1) = den q k t`
  but the goal is
  `q (t + 1) ᵥ* S k v (t + 1 + 1) = num q k v (t + 1) ∧ q (t + 1) ⬝ᵥ z k (t + 1 + 1) = den q k (t + 1)`,
  about another query. (`induction t generalizing q` can be made to work, but it is a longer route.)
  Induct on a statement without the query (the state as a prefix sum, for every `n`), then use it at
  `n := t + 1`.
- `rw [Matrix.vecMul_vecMulVec]` fails with "Did not find an occurrence of the pattern
  `?u ᵥ* vecMulVec ?v ?w`": after R7 every product sits under `∑ i`. Use `simp only` (R9).
- `rw` closes a goal only when both sides are then syntactically equal (up to bound-variable names). It
  does not unfold `num` or `den`: without `unfold den`, `rw [hz, dotProduct_sum]` stops at
  `∑ i ∈ range (t + 1), q t ⬝ᵥ k i = den q k t`. Unfold first (R6).
- In the `zero` case, `rw [S]` alone stops at `0 = ∑ j ∈ range 0, vecMulVec (k j) (v j)`: the empty sum
  still needs R3.
- `rw [S]` on `S k v (t + 1)` in the main goal unfolds one step only, to `S k v t + vecMulVec …`; it does
  not reach a sum. The prefix-sum fact `hS` is what removes `S`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact for every `n` | `have hS : ∀ n, … := by intro n; induction n with …` | R1 |
| prove `P n` for all `n : ℕ` | `induction n with \| zero => … \| succ n ih => …` | R1 |
| one step of a recursive definition | `rw [S]`, `rw [z]` | R2 |
| `∑ j ∈ range 0, f j` → `0` | `rw [Finset.sum_range_zero]` | R3 |
| split off the last term | `rw [Finset.sum_range_succ]` | R4 |
| use the induction hypothesis | `rw [ih]` | TACTIC_STATES |
| replace a state by its prefix sum | `rw [hS]` | R5 |
| expose `num` / `den` | `unfold num` / `unfold den` | R6 |
| `r ᵥ* ∑ i ∈ s, A i` → `∑ i ∈ s, r ᵥ* A i` | `rw [Matrix.vecMul_sum]` | R7 |
| `u ⬝ᵥ ∑ i ∈ s, w i` → `∑ i ∈ s, u ⬝ᵥ w i` | `rw [dotProduct_sum]` | R8 |
| `r ᵥ* vecMulVec u w` → `(r ⬝ᵥ u) • w`, under `∑` | `simp only [Matrix.vecMul_vecMulVec]` | R9 |
| split `A ∧ B` | `constructor` | TACTIC_STATES |
