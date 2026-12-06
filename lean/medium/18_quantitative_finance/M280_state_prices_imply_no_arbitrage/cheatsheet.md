# M280 · State prices rule out arbitrage: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033),
[E156](../../../easy/E156_spot_an_arbitrage/problem.lean): the one-period market of topic 18 (`Market`,
`cost`, `value`, `IsArbitrage`, `NoArbitrage`), and
[M277](../M277_no_arbitrage_dominance/problem.lean): `unfold`, sums `∑ x, …` over all of `Fin n`,
`apply`/`intro` through `NoArbitrage`, `obtain` on an `∃`, and `linarith`.

**New here:** sums over a finite set of states `Ω` (`[Fintype Ω]`), rewriting inside sums, swapping a
double sum, and the sign of a sum from the signs of its terms. In finance terms:

- A **state-price vector** `ψ : Ω → ℝ` gives each state `ω` a price `ψ ω > 0` today for a claim that
  pays 1 unit of money tomorrow if `ω` occurs and nothing otherwise (an *Arrow security* for `ω`). It
  is consistent with the market when every asset costs its payoffs valued at these prices:
  `M.price i = ∑ ω, ψ ω * M.payoff i ω`.
- **Linear pricing** (part 1): then every portfolio costs its payoffs valued at the same prices,
  `cost M θ = ∑ ω, ψ ω * value M θ ω`.
- **No arbitrage** (part 2): a portfolio that never pays a negative amount then costs `≥ 0`, and
  costs `> 0` if it pays a positive amount somewhere. This is the easy direction of the fundamental theorem
  of asset pricing (state prices exist ⇔ no arbitrage); H169 proves the converse and the full
  equivalence.
- `∑ ω, ψ ω` is the price of 1 unit paid in every state (the discount factor). Nothing here needs it
  to be 1.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[Fintype α]` is a
  requirement on `α` (a *type class*): here, that `α` is finite, so `∑ x, f x` over all of it makes sense.
  `Fin n` meets it, and so does `Ω` in the exercise.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `M : Market Ω n` | a market with `n` assets (numbered by `Fin n = {0, …, n-1}`) and states `ω : Ω` |
| `inst✝ : Fintype Ω` | the assumption `[Fintype Ω]`: there are finitely many states |
| `ψ : Ω → ℝ` | a state-price vector: `ψ ω` is today's price of 1 unit paid in state `ω` only |
| `IsStatePrice M ψ` | `(∀ ω, 0 < ψ ω) ∧ ∀ i, M.price i = ∑ ω, ψ ω * M.payoff i ω` |
| `cost M θ`, `value M θ ω` | `∑ i, θ i * M.price i` and `∑ i, θ i * M.payoff i ω` |
| `∑ ω, ψ ω * value M θ ω` | the payoffs of `θ` valued at the state prices |
| `∑ x, ∑ i, f x i` | a double sum: for each `x`, the inner sum over `i`, then all of those added |
| `∑ x, …` where you wrote `∑ i, …` | the same sum: `simp` and `rw` may rename a bound variable (R3, R4) |
| `∀ ω ∈ Finset.univ, P ω` | `P ω` for every `ω` (`Finset.univ` is the set of all states) |
| `¬A` | `A → False` |
| `case inl`, `case inr` | the two goals after splitting an `∨`: left side, right side (R12) |

---

## Part 1 · `cost_eq_state_price_value`

Statement: if `ψ` prices every asset, it prices every portfolio:
`cost M θ = ∑ ω, ψ ω * value M θ ω`. Both sides are the double sum of `θ i * ψ ω * M.payoff i ω` over
assets `i` and states `ω`: the left side adds asset by asset, the right side state by state.

### Unfolding and taking hypotheses apart

**R1 · `unfold f g`** changes the **goal**: each name applied to its arguments is replaced by its body.
Placeholders: `weighted` and `total` (guide-only `def`s), `{k : ℕ} (w f : Fin k → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (weighted w f) (total f)` | `⊢ P (∑ x, w x * f x) (∑ x, f x)` |

**R2 · `obtain ⟨-, hb⟩ := h`** changes the **context**: `h : A ∧ B` is replaced by `hb : B`, and the `-`
throws `A` away. `obtain ⟨ha, -⟩ := h` keeps `A` instead. Either way `h` itself is gone afterwards. It
sees through `IsStatePrice`, whose body is an `∧`. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `hb : B ⊢ G` |

### Rewriting inside sums

**R3 · `simp only [h]`** with `h : ∀ i, f i = g i` changes the **goal**: every `f i` becomes `g i`, also
under a `∑`. `rw [h]` fails there with *Did not find an occurrence of the pattern*: under `∑ i` the `i` is
bound, and `rw` cannot rewrite a term that mentions a bound variable. Placeholders:
`{k : ℕ} (f g c : Fin k → ℝ)`.

| Before | After |
|---|---|
| `h : ∀ (i : Fin k), f i = g i ⊢ P (∑ i, c i * f i)` | `⊢ P (∑ x, c x * g x)` |

**R4 · `Finset.mul_sum`** changes the **goal**. The lemma is `a * ∑ j, f j = ∑ j, a * f j`: a factor
outside a sum moves into every term. With `simp only` it also works inside an outer sum. Placeholders:
`{k m : ℕ} (a : Fin k → ℝ) (f : Fin m → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, a i * ∑ j, f j)` | `⊢ P (∑ x, ∑ i, a x * f i)` |

`simp` renamed the bound variables (`i, j` became `x, i`); the sum is the same.

**R5 · `rw [Finset.sum_comm]`** changes the **goal**. The lemma is
`∑ x, ∑ y, f x y = ∑ y, ∑ x, f x y`: a finite double sum may be added in either order. `rw` swaps the first
double sum it meets, which is the one on the left of `=`. Placeholders:
`{α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x, ∑ y, f x y)` | `⊢ P (∑ y, ∑ x, f x y)` |

**R6 · `simp only [mul_left_comm]`** **closes** a goal whose two sides are right-nested products
`a * (b * c)` that differ only by moving a factor to the front. The lemma is
`mul_left_comm : a * (b * c) = b * (a * c)`. `simp` uses it only in the direction that puts the front
factors in one fixed order, on both sides and under `∑`. It is not a general "any factor order" tactic:
on `a * b = b * a` and `a * (b * c) = a * (c * b)` it makes no progress, and on
`a * (b * c) = c * (b * a)` it leaves the goal open. For any reordering of a product use `ac_rfl`
(it also works under `∑`), or `ring` when there is no `∑`. Placeholders:
`{k : ℕ} (a c : Fin k → ℝ) (b : ℝ)`.

| Before | After |
|---|---|
| `⊢ ∑ x, a x * (b * c x) = ∑ x, b * (a x * c x)` | no goal |

**W1: a table read by rows, then by columns.** For a table `t i j` and weights `a`, R1, then
`simp only [Finset.mul_sum]` (R4), then `rw [Finset.sum_comm]` (R5). Here the factors already agree after
the swap, so `rw` closes the goal by itself:

```lean-goal
⊢ (weighted a fun i => ∑ j, t i j) = ∑ j, ∑ i, a i * t i j
⊢ ∑ x, a x * (fun i => ∑ j, t i j) x = ∑ j, ∑ i, a i * t i j
⊢ ∑ x, ∑ i, a x * t x i = ∑ j, ∑ i, a i * t i j
```

In the exercise the factors come out in different orders on the two sides, so R6 is the last step.

---

## Part 2 · `state_prices_imply_no_arbitrage`

Statement: a market with a state-price vector has no arbitrage. Suppose `θ` were one. By part 1 its cost
is `∑ ω, ψ ω * value M θ ω`, a sum of terms `≥ 0`. If the cost is `< 0`, that is impossible. If instead
`θ` pays a positive amount in some state `ω₀`, the term at `ω₀` is `> 0`, so the cost is `> 0`, against
`cost M θ ≤ 0`.

### Assuming an arbitrage

**R7 · `intro x hx`** changes the **goal and the context**: a goal `∀ x, ¬A x` becomes `False`, with `x`
and `hx : A x` in the context, because `¬A x` is `A x → False`. It sees through `NoArbitrage M`, which
unfolds to `∀ θ, ¬IsArbitrage M θ`. Placeholders: `{α : Type} (A : α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (x : α), ¬A x` | `x : α, hx : A x ⊢ False` |

**R8 · `obtain ⟨ha, hb, hc⟩ := h`** changes the **context**: `h : A ∧ B ∧ C` becomes three hypotheses.
It sees through `IsArbitrage`. Placeholders: `(A B C G : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ∧ C ⊢ G` | `ha : A, hb : B, hc : C ⊢ G` |

**R9 · `have h := e`** changes the **context**: it adds `h` with the type of `e`, which you need not write.
Use it to apply part 1 to the objects at hand: `have hlin := cost_eq_state_price_value M ψ hψ θ`.
Do it before R2 destructures `hψ`. Placeholders: `(Q : ℕ → Prop) (hq : ∀ m, Q m)`.

| Before | After |
|---|---|
| `hq : ∀ (m : ℕ), Q m ⊢ G` | `h : Q 3 ⊢ G` |

### Signs of products and sums

**R10 · `mul_nonneg`, `h.le`** **close** a sign goal: `mul_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a * b`, and for
`h : 0 < a` the term `h.le` proves `0 ≤ a`. To prove a statement about every term at once, write a
function: `fun ω _ => mul_nonneg (hpos ω).le (hv ω)` proves `∀ ω ∈ Finset.univ, 0 ≤ ψ ω * value M θ ω`
(the `_` is the unused proof of `ω ∈ Finset.univ`). Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `ha : 0 < a, hb : 0 ≤ b ⊢ 0 ≤ a * b` | no goal |

**R11 · `Finset.sum_nonneg`** changes the **context** when used in `have`. The lemma is
`(∀ i ∈ s, 0 ≤ f i) → 0 ≤ ∑ i ∈ s, f i`. Here `s` is `Finset.univ` and the sum prints as `∑ i, f i`.
Placeholders: `{α : Type} [Fintype α] (f : α → ℝ)`.

| Before | After `have hs := Finset.sum_nonneg h` |
|---|---|
| `h : ∀ i ∈ Finset.univ, 0 ≤ f i ⊢ G` | `hs : 0 ≤ ∑ i, f i ⊢ G` |

**R12 · `rcases h with hc | ⟨w, hw⟩`** changes the **goal list**: `h : C ∨ ∃ ω, D ω` gives two goals. The
first has `hc : C`; the second has a witness `w` and `hw : D w`. Placeholders:
`{Ω : Type} (C G : Prop) (D : Ω → Prop)`.

| Before | After |
|---|---|
| `h : C ∨ ∃ ω, D ω ⊢ G` | `hc : C ⊢ G`, `w : Ω, hw : D w ⊢ G` |

**R13 · `mul_pos`** **closes** `0 < a * b` from `0 < a` and `0 < b`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `ha : 0 < a, hb : 0 < b ⊢ 0 < a * b` | no goal |

**R14 · `Finset.sum_pos'`, `Finset.mem_univ`** change the **context** when used in `have`. The lemma is
`(∀ i ∈ s, 0 ≤ f i) → (∃ i ∈ s, 0 < f i) → 0 < ∑ i ∈ s, f i`: terms `≥ 0` with one term `> 0` make a
positive sum. Its second argument is `⟨w, Finset.mem_univ w, hw⟩`: the index, the proof that it lies in
`Finset.univ`, and `hw : 0 < f w` (in the exercise, R13 gives this). Placeholders:
`{α : Type} [Fintype α] (f : α → ℝ) (w : α)`.

| Before | After `have hs := Finset.sum_pos' h ⟨w, Finset.mem_univ w, hw⟩` |
|---|---|
| `h : ∀ i ∈ Finset.univ, 0 ≤ f i, hw : 0 < f w ⊢ G` | `hs : 0 < ∑ i, f i ⊢ G` |

**R15 · `linarith`** **closes** `False` or a linear goal from linear hypotheses. It treats a whole sum
`∑ i, f i` (and `cost M θ`) as one unknown, so it needs the sum's sign as a hypothesis (R11, R14).
Placeholders: `(c S : ℝ)`.

| Before | After |
|---|---|
| `h1 : c = S, h2 : 0 ≤ S, h3 : c < 0 ⊢ False` | no goal |

**W2: positive weights times squares.** `0 ≤ weighted w (fun x => f x ^ 2)` from `hw : ∀ x, 0 < w x`:
R1, then R11 with an R10 function, `Finset.sum_nonneg (fun x _ => mul_nonneg (hw x).le (sq_nonneg (f x)))`.

```lean-goal
⊢ 0 ≤ weighted w fun x => f x ^ 2
⊢ 0 ≤ ∑ x, w x * (fun x => f x ^ 2) x
```

**W3: a deal that is strictly good in one of two ways.** From `hc : 0 ≤ c`, terms `w x * f x ≥ 0`, and
`h : 0 < c ∨ ∃ x, 0 < f x`, prove `0 < c + ∑ x, w x * f x`: build `hnn` (R10), split `h` (R12), and in the
goals use R11 then R15, and R13, R14 then R15. Every goal along the way is the same:

```lean-goal
⊢ 0 < c + ∑ x, w x * f x
```

---

## Traps

- `rw [hp]` cannot replace `M.price i` inside `∑ i, θ i * M.price i`: the `i` is bound by the sum. Use
  `simp only [hp]` (R3), and put `Finset.mul_sum` in the same call (R4).
- The sum swap: after R4 the left side sums over assets outside and states inside, the right side the
  other way round. `rw [Finset.sum_comm]` (R5) swaps the left side only, which is what you want here.
- The bound names in the infoview change under `simp` and `rw` (`x`, `i`, `y`). Read a sum by the types:
  in the exercise `θ` takes an asset and `ψ` takes a state.
- `obtain` on `hψ` removes `hψ`. In part 2, apply part 1 to `hψ` (R9) before you destructure it (R2).
- `linarith` does not prove that a sum is `≥ 0` or `> 0`; give it `hsum` from R11 or R14 first.
- In the second case of the `∨` the cost may be exactly 0, so `cost M θ < 0` is not available: the
  contradiction comes from `hsum : 0 < …`, `hlin` and `hc : cost M θ ≤ 0`.
- `simp only [mul_left_comm]` (R6) only moves a factor to the front of a right-nested product. It fails on
  `a * b = b * a` ("no progress"); use `ac_rfl` when the factor orders differ in other ways.
- An empty `Ω` needs no special case: then every sum over states is 0.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold definitions | `unfold cost value` | R1 |
| keep one half of an `∧` | `obtain ⟨-, hp⟩ := hψ` / `obtain ⟨hpos, -⟩ := hψ` | R2 |
| rewrite with `hp : ∀ i, …` under a `∑` | `simp only [hp]` | R3 |
| `a * ∑ j, f j → ∑ j, a * f j` | `simp only [Finset.mul_sum]` | R4 |
| swap a double sum | `rw [Finset.sum_comm]` | R5 |
| `a * (b * c)` vs `b * (a * c)` (front factor moved) | `simp only [mul_left_comm]` | R6 |
| sides equal up to any factor order | `ac_rfl` (or `ring` with no `∑`) | R6 |
| assume an arbitrage `θ` | `intro θ hθ` | R7 |
| split `A ∧ B ∧ C` | `obtain ⟨hc, hv, hs⟩ := hθ` | R8 |
| use an earlier theorem | `have hlin := thm args` | R9 |
| every term `≥ 0` | `fun ω _ => mul_nonneg (hpos ω).le (hv ω)` | R10 |
| sum `≥ 0` | `have hsum := Finset.sum_nonneg hnn` | R11 |
| split `C ∨ ∃ ω, D ω` | `rcases hs with hneg \| ⟨ω₀, hω₀⟩` | R12 |
| `0 < a * b` | `mul_pos ha hb` | R13 |
| sum `> 0` from one term | `Finset.sum_pos' hnn ⟨ω₀, Finset.mem_univ ω₀, h⟩` | R14 |
| linear contradiction | `linarith` | R15 |
| see the state | infoview | |
