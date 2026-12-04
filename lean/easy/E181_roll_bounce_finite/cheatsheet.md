# E181 · Bid-ask bounce on a 32-outcome model: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `simp`, `rw`, `refine` and `<;>`.
**New here:** the trading topic's finite probability model: a sample space `Ω` built from `Bool`s
with `×`, every outcome equally likely, and the expectation `E f = 1/32 * ∑ ω, f ω` as a plain
average. Roll's model: a trade prints at the efficient price plus or minus half the spread, so the
price changes `dp1`, `dp2` share the middle trade's sign `q₁` and are negatively correlated. Two
Mathlib lemmas, `Fintype.sum_prod_type` and `Fintype.sum_bool`, that turn the average into an
explicit sum of 32 terms.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as
  `[Fintype α]` is a requirement on `α` (a *type class*): here, that `α` is finite, so that a sum over
  all of it makes sense. `Bool`, `Fin n` and products of finite types such as `Ω` qualify.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Ω` | `(Bool × Bool × Bool) × (Bool × Bool)`: an outcome `((q₀, q₁, q₂), (u₁, u₂))`, 2⁵ = 32 of them |
| `A × B × C` | `A × (B × C)`: `×` nests to the right, and so do tuples, `(a, b, c) = (a, (b, c))` |
| `ω.1`, `ω.2` | the first and second component of a pair; `ω.1.2.1` is `q₁`, `ω.2.2` is `u₂` |
| `((a, b, c), d, e)` | how Lean prints `((a, b, c), (d, e))`: the last pair loses its parentheses |
| `∑ x, f x` | the sum of `f x` over **every** `x` of a finite type (`Finset.univ`) |
| `∑ x, ∑ y, f (x, y)` | a sum over pairs, written as a sum of sums |
| `sgn b` | `if b then 1 else -1`: `+1` for a buy (or an up shock), `-1` for a sell (or a down shock) |
| `if x.2.1 = true then σ else -σ` | `simp`'s form of `σ * sgn x.2.1` while `x` is still a variable |
| `32⁻¹` | `1 / 32`, written by `simp` as an inverse |
| `x_1` | a bound variable Lean renamed because `x` is already taken |

---

## Part 1 · `roll_means`

Statement: `E (dp1 s σ) = 0 ∧ E (dp2 s σ) = 0`. Averaged over the 32 outcomes, each price change is 0:
every sign is `+1` in exactly half of the outcomes. Split with `refine ⟨?_, ?_⟩`, then expand each
average into its 32 terms.

### Expanding a sum over `Ω`

**R1 · `rw [Fintype.sum_prod_type]`** changes the **goal**. The lemma is
`Fintype.sum_prod_type : ∑ x, f x = ∑ x, ∑ y, f (x, y)` for `f : α × β → γ`: a sum over pairs is a sum
over the first component of sums over the second. It splits only the **outermost** `×` (W3).
Placeholders: `{α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x, f x)` | `⊢ P (∑ x, ∑ y, f (x, y))` |

**R2 · `rw [Fintype.sum_bool]`** changes the **goal**. The lemma is
`Fintype.sum_bool : ∑ b, f b = f true + f false`. It is a `simp` lemma, so `simp` applies it without
being told. Placeholders: `(f : Bool → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ b, f b)` | `⊢ P (f true + f false)` |

**R3 · `simp [Fintype.sum_prod_type]`** changes the **goal**: `simp` repeats R1 on every `×` at every
depth, and R2 on every `Bool`, until only concrete terms are left. On `(Bool × Bool) × Bool` that is 8
terms; on `Ω` it is 32. Placeholders: `(f : (Bool × Bool) × Bool → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ ω, f ω)` | `⊢ P (f ((true, true), true) + f ((true, true), false) + (f ((true, false), true) + f ((true, false), false)) + (f ((false, true), true) + f ((false, true), false) + (f ((false, false), true) + f ((false, false), false))))` |

### Evaluating each term

`simp` applies R5 and R6 by itself once you name the definitions; R4 is what naming a definition does.

**R4 · `simp only [avg]`** changes the **goal**: a defined name is replaced by its body. In the guide
`avg f = 1 / 4 * ∑ ω, f ω` averages over `Bool × Bool`; in the exercise you name `E`, `dp1`, `dp2`,
`p0`, `p1`, `p2` and `sgn` the same way. Placeholders: `(f : Bool × Bool → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (avg f)` | `⊢ P (1 / 4 * ∑ ω, f ω)` |

**R5 · `simp [up]` on a concrete `Bool`** changes the **goal**: a definition by `if b then … else …`,
applied to `true` or `false`, becomes the chosen branch. In the guide `up b = if b then 1 else 0`; in
the exercise this turns `sgn true` into `1` and `sgn false` into `-1`. Placeholders: `(P : ℤ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (up true) ∧ P (up false)` | `⊢ P 1 ∧ P 0` |

**R6 · projections of a concrete tuple (`simp`)** changes the **goal**: once R3 has put a concrete
outcome in place of `ω`, `simp` reads off its components. Placeholders: `{α : Type} (a b c d e : α)`.

| Before | After |
|---|---|
| `⊢ P ((a, b, c), d, e).1.2.1` | `⊢ P b` |

### Closing

**R7 · `ring`** **closes** an identity between polynomials in the parameters, here `s` and `σ`, however
many terms it has. After R3–R6 no `∑`, `if` or `sgn` is left, so `ring` finishes. `norm_num` does
not: it does not collect the terms of a polynomial.

| Before | After |
|---|---|
| `⊢ 1 / 4 * (a + b + (a - b) + (-a + b + (-a - b))) = 0` | no goals |

**W1 · two independent coins** (guide W1; on `Bool × Bool`, coin values `±a` and `±c`): the second
moment of their sum is `a² + c²`. One `simp [avg, Fintype.sum_prod_type]` (R4, R3, R6, R5) gives the
four terms, then `ring` (R7):

```lean-goal
⊢ (avg fun ω => ((if ω.1 = true then a else -a) + if ω.2 = true then c else -c) ^ 2) = a ^ 2 + c ^ 2
⊢ 4⁻¹ * ((a + c) ^ 2 + (a + -c) ^ 2 + ((-a + c) ^ 2 + (-a + -c) ^ 2)) = a ^ 2 + c ^ 2
```

**W2 · without `Fintype.sum_prod_type`** (guide W2): `simp [avg]` unfolds the average but leaves the sum
over the pairs untouched. A second `simp [Fintype.sum_prod_type]` expands it.

```lean-goal
⊢ 4⁻¹ * ∑ x, ((if x.1 = true then a else -a) + if x.2 = true then c else -c) ^ 2 = a ^ 2 + c ^ 2
```

**W3 · one `rw [Fintype.sum_prod_type]` splits only the outer `×`** (guide W3): on
`(Bool × Bool) × Bool`, after the `rw` and a plain `simp`, the inner sum over `Bool × Bool` is still
there.

```lean-goal
⊢ P (∑ x, ∑ y, f (x, y))
⊢ P (∑ x, (f (x, true) + f (x, false)))
```

---

## Part 2 · `roll_bounce_finite`

Statement: `E (fun ω => dp1 s σ ω * dp2 s σ ω) = -s ^ 2 / 4`. Since both means are 0 (Part 1), this
average is the covariance of consecutive price changes. Both changes contain the middle trade's half
spread, `+(s/2)·sgn q₁` in `dp1` and `-(s/2)·sgn q₁` in `dp2`, so their product contributes
`-(s/2)² = -s²/4` in every outcome; every other product averages to 0. The proof is the same as one
conjunct of Part 1: one `simp` call with all the definitions and R3, then R7. After the `simp` the goal
is `32⁻¹ * (…) = -s ^ 2 / 4`, with 32 products inside the parentheses.

---

## Traps

- Plain `simp [E, …]` without `Fintype.sum_prod_type` stops at `∑ x, …` over the pairs (W2): `simp`
  knows how to sum over `Bool`, but not how to split a sum over a product.
- `rw [Fintype.sum_prod_type]` once is not enough: `Ω` is a product of products, and `rw` splits only the
  outer `×` (W3). Give the lemma to `simp`, which uses it at every depth.
- Name every definition the goal mentions, `sgn` included. A name left out stays folded, and `ring`
  cannot see inside it.
- `decide` does not work here: the values are real numbers. `norm_num` leaves the polynomial
  unsolved; `ring` (or `linarith`) closes it.
- After `refine ⟨?_, ?_⟩`, `simp …; ring` works on the first goal only. Use `<;>` or `all_goals`
  (TACTIC_STATES, "Structure").

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| split `A ∧ B` | `refine ⟨?_, ?_⟩` | TACTIC_STATES |
| sum over pairs → sum of sums (outer `×` only) | `rw [Fintype.sum_prod_type]` | R1 |
| sum over `Bool` → two terms | `rw [Fintype.sum_bool]` (in `simp` already) | R2 |
| expand a sum over nested `Bool` pairs | `simp [Fintype.sum_prod_type]` | R3 |
| unfold `E`, the prices, `sgn` | `simp [E, dp1, dp2, p0, p1, p2, sgn, …]` | R4 |
| `if` on `true` / `false`, components of a tuple | done by the same `simp` | R5, R6 |
| polynomial identity in `s`, `σ` | `ring` | R7 |
| see the state | infoview | |
