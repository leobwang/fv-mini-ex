# M287 · The two-asset minimum-variance portfolio: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), and
[M277](../M277_no_arbitrage_dominance/problem.lean): sums `∑ x, …` over a finite type, `simp [f]` to
unfold a definition, and `linarith`;
[M278](../M278_put_call_parity/problem.lean): `linear_combination` with equation facts. **New here:**
finite expectation, variance and covariance as `Finset` sums; moving constants into and out of sums;
comparing two sums term by term; `generalize`; and `linear_combination` with an inequality fact, to
complete a square.

Finance glossary:

- **Return** `X ω`: what one unit of wealth in the asset gains (or loses) if state `ω` occurs.
- **Weights** `p ω`: the probability of state `ω`. A probability has `p ω ≥ 0` and `∑ ω, p ω = 1`;
  the two theorems of this problem hold for any real weights.
- **Expected return** `E p X = ∑ ω, p ω * X ω`; **variance** `Var p X`, the expected squared distance from
  the mean, is the usual measure of risk; **covariance** `Cov p X Y` measures how `X` and `Y` move
  together.
- **Portfolio weight** `w`: the fraction of wealth in asset `X`, with `1 - w` in `Y`. `w < 0` or `w > 1`
  is a short sale. The portfolio's return is `mix w X Y ω = w * X ω + (1 - w) * Y ω`.
- **Minimum-variance portfolio**: the `w` with the least risk, `w* = (Var Y - Cov(X, Y)) / A` with
  `A = Var X + Var Y - 2 Cov(X, Y)`. For a probability, `A = Var(X - Y)`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{ι : Type}` is any type. A bracket such as `[Fintype ι]` is a
  requirement on `ι` (a *type class*): here, that `ι` is finite, so `∑ i, …` over all of it makes sense.
  `Fin n` and `Bool` qualify.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `p : Ω → ℝ`, `X Y : Ω → ℝ` | weights of the states, and the returns of the two assets in each state |
| `E p X` | `∑ ω, p ω * X ω`, the expected return |
| `E p fun ω => (X ω - a) ^ 2` | `E` of the function `ω ↦ (X ω - a)²` (Lean drops the brackets around a final `fun`) |
| `mix w X Y ω` | `w * X ω + (1 - w) * Y ω`, the portfolio's return in state `ω` |
| `wStar p X Y` | the minimum-variance weight `(Var p Y - Cov p X Y) / (Var p X + Var p Y - 2 * Cov p X Y)` |
| `∑ x, f x` | the sum of `f x` over every `x` of a finite type |
| `Finset.univ`, `x ∈ Finset.univ` | the set of all elements of a finite type; every `x` is in it (R4) |
| `x✝` | a hypothesis without a name (here `x ∈ Finset.univ`) |
| `(fun i => …) i` | a function applied to `i` that has not been simplified yet (R1) |

---

## Part 1 · `var_portfolio`

Statement: `Var p (mix w X Y) = w ^ 2 * Var p X + (1 - w) ^ 2 * Var p Y + 2 * w * (1 - w) * Cov p X Y`.
The portfolio's variance is a quadratic in `w`. First compute the portfolio's mean (`hE`); then the
deviation from it in state `ω` is `w (X ω - a) + (1 - w) (Y ω - b)`, and squaring it inside the sum gives
the three terms.

### Linearity of a weighted sum

The guide works on `score c f = ∑ i, c i * f i` (a judge's score with weight `c i` and mark `f i`), not on
the exercise's `E`.

**R1 · `simp only [f]`** changes the **goal**: a defined name is replaced by its body, and a `fun` applied
to an argument is reduced. `unfold f` also replaces the name but leaves `(fun i => …) i` standing.
Placeholders: `{n : ℕ} (c f : Fin n → ℝ)`.

| Before | After `simp only [score]` | After `unfold score` instead |
|---|---|---|
| `⊢ P (score c fun i => f i + 1)` | `⊢ P (∑ x, c x * (f x + 1))` | `⊢ P (∑ i, c i * (fun i => f i + 1) i)` |

**R2 · `Finset.mul_sum`** changes the **goal**. The lemma is `a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i`: a
constant factor moves into the sum. Each `rw` moves one factor (the first one it finds), so two factors
need `rw [Finset.mul_sum, Finset.mul_sum]`. Placeholders: `{ι : Type} [Fintype ι] (a : ℝ) (f : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a * ∑ i, f i)` | `⊢ P (∑ i, a * f i)` |

**R3 · `rw [← Finset.sum_add_distrib]`** changes the **goal**. The lemma is
`∑ x ∈ s, (f x + g x) = ∑ x ∈ s, f x + ∑ x ∈ s, g x`; with `←` it merges two sums into one. Three sums
need it twice. Placeholders: `{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i + ∑ i, g i)` | `⊢ P (∑ x, (f x + g x))` |

**R4 · `refine Finset.sum_congr rfl (fun x _ => ?_)`** changes the **goal and the context**:
`Finset.sum_congr : s₁ = s₂ → (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g`. Two sums over the same set
are equal when their terms are; `rfl` proves "same set", and the new goal is one term. The context gains
`x` and the unnamed `x ∈ Finset.univ`. Placeholders: `{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∑ x, f x = ∑ x, g x` | `x : ι, x✝ : x ∈ Finset.univ ⊢ f x = g x` |

**W1: a score is linear in the marks.** `score c (fun i => 3 * f i + 2 * g i) = 3 * score c f + 2 * score c g`
by R1, two R2, R3, R4 and `ring`. This is the shape of `hE` in step 1:

```lean-goal
⊢ (score c fun i => 3 * f i + 2 * g i) = 3 * score c f + 2 * score c g
⊢ ∑ x, c x * (3 * f x + 2 * g x) = 3 * ∑ i, c i * f i + 2 * ∑ i, c i * g i
⊢ ∑ x, c x * (3 * f x + 2 * g x) = ∑ i, 3 * (c i * f i) + ∑ i, 2 * (c i * g i)
⊢ ∑ x, c x * (3 * f x + 2 * g x) = ∑ x, (3 * (c x * f x) + 2 * (c x * g x))
⊢ c i * (3 * f i + 2 * g i) = 3 * (c i * f i) + 2 * (c i * g i)
```

`ring` closes the last goal. It cannot close the one before: `ring` treats each sum as an unknown, and the
two sums have different terms.

### Rewriting inside `fun` and naming constants

**R5 · `rw [h]` inside `fun x => …`** changes the **goal**. `rw` can rewrite under a `fun` when the term it
replaces does not mention the bound variable `x`. `E p (mix w X Y)` in step 2 is such a term: it does not
depend on `ω`. Placeholders: `{ι : Type} (m e : ℝ) (f : ι → ℝ) (Q : (ι → ℝ) → Prop) (hm : m = e)`.

| Before | After |
|---|---|
| `⊢ Q fun x => f x - m` | `⊢ Q fun x => f x - e` |

**R6 · `generalize e = a`** changes the **goal and the context**: every copy of the term `e` in the goal
becomes a new variable `a`. The new `a` is an arbitrary real number with no connection to `e`, so later
steps such as R1 can no longer unfold it. Use it to protect the means `E p X` and `E p Y` before unfolding
the outer `E`s. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `a : ℝ ⊢ P a` |

**W2: name the inner score first.** In `score c (fun i => 2 * (f i - score c f))` the inner `score c f` is a
constant. `generalize score c f = m` turns it into `m`, then R1, R2, R4 and `ring` finish:

```lean-goal
⊢ (score c fun i => 2 * (f i - score c f)) = 2 * score c fun i => f i - score c f
⊢ (score c fun i => 2 * (f i - m)) = 2 * score c fun i => f i - m
⊢ ∑ x, c x * (2 * (f x - m)) = 2 * ∑ x, c x * (f x - m)
⊢ ∑ x, c x * (2 * (f x - m)) = ∑ i, 2 * (c i * (f i - m))
⊢ c i * (2 * (f i - m)) = 2 * (c i * (f i - m))
```

---

## Part 2 · `min_variance`

Statement: if `0 < Var p X + Var p Y - 2 * Cov p X Y`, then
`Var p (mix (wStar p X Y) X Y) ≤ Var p (mix w X Y)` for every `w`. By Part 1 both sides are the same
quadratic in the weight, with leading coefficient `A = Var X + Var Y - 2 Cov(X, Y)`. Write `w*` for
`wStar p X Y`. Completing the square gives

$$\mathrm{Var}(w) - \mathrm{Var}(w^*) = A\,(w - w^*)^2 + 2\,(w - w^*)\,\bigl(A w^* - (\mathrm{Var}\,Y - \mathrm{Cov}(X,Y))\bigr),$$

and the second term is 0 by the definition of `w*`.

### Using a proved theorem, cancelling, and squares

**R7 · `rw [thm, thm]`** changes the **goal**, where `thm` is a theorem with an argument left open, such as
`var_portfolio … w` or the guide's `sqSubSelf (t : ℝ) : t ^ 2 - t = t * (t - 1)`. The first `rw` fixes the
argument at the first match it finds and rewrites that; the second `rw` takes the next one.
Placeholders: `(u v : ℝ)`.

| Before | After the first `rw [sqSubSelf]` | After the second |
|---|---|---|
| `⊢ u ^ 2 - u ≤ v ^ 2 - v` | `⊢ u * (u - 1) ≤ v ^ 2 - v` | `⊢ u * (u - 1) ≤ v * (v - 1)` |

**R8 · `rw [mul_div_cancel₀ _ hb]`** changes the **goal**. The lemma is `b ≠ 0 → b * (a / b) = a`
(`mul_div_cancel₀ (a : G₀) (h : b ≠ 0)`); the `_` is `a`, which `rw` finds itself. Placeholders:
`(a b : ℝ) (hb : b ≠ 0)`.

| Before | After |
|---|---|
| `⊢ P (b * (a / b))` | `⊢ P a` |

**R9 · `h.ne'` and `h.le`** are terms: from `h : 0 < x` they give `x ≠ 0` and `0 ≤ x`. Use them as
arguments, e.g. `mul_div_cancel₀ _ hA.ne'` (R8) and `mul_nonneg hA.le …` (R10). Placeholders: `(x : ℝ)`.

**R10 · `have hs := mul_nonneg hk (sq_nonneg t)`** changes the **context**. `sq_nonneg t : 0 ≤ t ^ 2`, and
`mul_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a * b`. Placeholders: `(k t : ℝ) (hk : 0 ≤ k)`.

| Before | After |
|---|---|
| `⊢ G` | `hs : 0 ≤ k * t ^ 2 ⊢ G` |

**R11 · `linear_combination e₁ + c * e₂`** **closes** a goal `lhs ≤ rhs` (or `lhs = rhs`). It checks with
`ring` that `lhs - rhs` equals the same combination of the facts' `left - right`. An inequality fact may only
get a coefficient that `positivity` can show is `≥ 0` (a number such as `2`, or a term such as `t ^ 2`;
`-1` or a bare `t` fails with `could not establish the nonnegativity of …`); an equation may get any
coefficient, a variable included. In the
guide, `a * t - (b * t + t ^ 2) = 1 * (0 - t ^ 2) + t * (a - b)`, so `linear_combination hs + t * h` closes
the goal. When the combination is wrong, `linear_combination` fails with `ring failed` and shows what is
left over. Placeholders: `(a b t : ℝ) (hs : 0 ≤ t ^ 2) (h : a = b)`.

| Before | After |
|---|---|
| `hs : 0 ≤ t ^ 2, h : a = b ⊢ a * t ≤ b * t + t ^ 2` | no goal |

**W3: completing the square on another parabola.** If `0 < k` and `k * v = m`, then `v` minimises
`k t² - 2 m t`, because `k u² - 2 m u - (k v² - 2 m v) = k (u - v)² + 2 (u - v) (k v - m)`. The goal's
`lhs - rhs` is minus that: `1 * (0 - k (u - v)²) + (-2 (u - v)) * (k v - m)`. So the coefficient of `hv` is
`-2 * (u - v)`: R10, then `linear_combination hs - 2 * (u - v) * hv`.

```lean-goal
⊢ k * v ^ 2 - 2 * m * v ≤ k * u ^ 2 - 2 * m * u
```

---

## Traps

- After `simp only [Var, Cov]` and `rw [hE]`, do not unfold `E` before step 3. `simp only [E]` unfolds the
  means too, `Finset.mul_sum` then moves `w` into the inner sum `∑ ω, p ω * X ω`, and the second
  `← Finset.sum_add_distrib` fails with `Did not find an occurrence of the pattern`.
- `ring` sees a sum `∑ x, …` as one unknown and does not look at its terms. Two sums with different terms
  need R4 first, even when the terms are equal by `ring`.
- `unfold E` leaves `(fun ω => …) ω` in the goal. `ring` still copes, but the goal is hard to read; prefer
  `simp only [E, mix]` (R1).
- `wStar p X Y` is a division. If `A = 0`, Lean's `x / 0 = 0` makes `w* = 0`, and the theorem can fail;
  that is why `hA` is there. R8 needs `A ≠ 0`, which is `hA.ne'` (R9).
- The sign in `linear_combination`: it compares `lhs - rhs` of the goal. The goal here is
  `Var(w*) ≤ Var(w)`, so its `lhs - rhs` is minus the completed square, and every coefficient you read
  off that square changes sign (W3).
- `field_simp` also proves `hw` after `simp only [wStar]`. Use it as a shortcut once R8 is clear.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold definitions, reduce `fun` | `simp only [E, mix]` | R1 |
| constant into a sum | `rw [Finset.mul_sum]` (once per constant) | R2 |
| two sums → one | `rw [← Finset.sum_add_distrib]` | R3 |
| equal sums from equal terms | `refine Finset.sum_congr rfl (fun ω _ => ?_)`, then `ring` | R4 |
| rewrite under `fun ω => …` | `rw [h]` (the term must not mention `ω`) | R5 |
| freeze a term as a variable | `generalize E p X = a` | R6 |
| use part (1) on both sides | `rw [var_portfolio, var_portfolio]` | R7 |
| `b * (a / b) → a` | `rw [mul_div_cancel₀ _ hb]` | R8 |
| `0 < x` → `x ≠ 0` / `0 ≤ x` | `h.ne'` / `h.le` | R9 |
| `0 ≤ k * t ^ 2` | `have hs := mul_nonneg hk (sq_nonneg t)` | R10 |
| finish from a square and an equation | `linear_combination hs + c * hw` (`c` read off `lhs - rhs`, sign included) | R11, W3 |
| see the state | infoview | |
