# H165 · Early exercise never improves an American call: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033);
[E155](../../../easy/E155_risk_neutral_probability/problem.lean): the binomial conventions (`u`, `d`, `r`),
the risk-neutral `q r u d = (1 + r - d) / (u - d)`, and `field_simp` after a nonzero fact;
[M282](../../../medium/18_quantitative_finance/M282_binomial_replication/problem.lean): one binomial step
priced as `(q * up value + (1 - q) * down value) / (1 + r)`, `field_simp` and `linear_combination`;
[E154](../../../easy/E154_call_put_payoff_identity/problem.lean): the call payoff
`callPayoff K s = max (s - K) 0`.

**New here:** functions defined by recursion on the number of periods, induction that keeps the
stock price free (`generalizing s`), unfolding one step of a recursive definition, inequalities
with a denominator, and helper theorems (milestones) that you prove first and then use. The finance:

- **Binomial tree** with `m` periods: from a node with stock price `s` the next node is `u * s` (up)
  or `d * s` (down). After `m` periods there are `m + 1` possible prices.
- **European call** with strike `K`: the right, not the obligation, to buy the stock for `K` at the
  end. At the end it pays `callPayoff K s = max (s - K) 0`.
- **American call**: the same right, but it can be used (**exercised**) at any node. Exercising at
  a node with price `s` pays `callPayoff K s` and ends the contract.
- **Backward induction**: the value with `m + 1` periods left is computed from the two values with
  `m` periods left. For the European call it is the **continuation value**
  `(q * value up + (1 - q) * value down) / (1 + r)`. The American call takes the larger of the
  continuation value and exercising now.
- **Discounting**: a payment `K` made `m` periods from now is worth `K / (1 + r) ^ m` today (its
  present value). With `r ≥ 0` that is at most `K`.
- **The theorem** (Merton, 1973): on a stock without dividends, and with `r ≥ 0`, exercising an
  American call early is never better than holding it, so it is worth exactly the European call.
  The reason (milestone 4): the call is always worth at least `s - K / (1 + r) ^ m`, the stock
  minus the present value of the strike, and that is at least `s - K`, what exercising pays.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means no goal is left.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `G : Prop` is any goal, and `g` a way to finish it.
- Placeholders are written as Lean binders: `(a b : ℝ)` are any real numbers, `(n : ℕ)` any natural
  number, `P : ℕ → ℝ → Prop` any statement about a number of rounds and a real number.
- The guide's own objects are `share a b` (the weight `a / (a + b)`), the backward-valued game
  `walk p c n x` (`n` rounds to go at position `x`, moves `+1` with weight `p` and `-c` with weight
  `1 - p`, pays `max x 0` at the end), the same game `quit p c n x` with the option to walk away
  with 0 before each round, and the one-branch recursion `grow g n x`. They are not the exercise's
  objects.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `callPayoff K s` | what a call with strike `K` pays when exercised at stock price `s`: `max (s - K) 0` |
| `q r u d` | the risk-neutral up probability `(1 + r - d) / (u - d)` |
| `euro r u d K m s` | the European call's value with `m` periods to go at stock price `s` |
| `amer r u d K m s` | the American call's value with `m` periods to go at stock price `s` |
| `euro r u d K (m + 1) s` | the value one period further from the end; `rw [euro]` writes it with `euro r u d K m` (R9) |
| `max a b` | the larger of `a` and `b` |
| `(1 + r) ^ m`, `K / (1 + r) ^ m` | money growth over `m` periods; the strike's present value |
| `case zero`, `case succ` | the two goals of `induction m` (R8): `m = 0`, and `m + 1` with `ih` |
| `ih : ∀ (s : ℝ), …` | the induction hypothesis for `m`, at every stock price (R8) |
| `case ha`, `case hb`, `case h₁`, `case h₂` | the goals that `apply div_pos`, `add_nonneg`, `max_le`, … made |
| `hq1.le` | `q r u d ≤ 1`, from `hq1 : q r u d < 1` (R14) |

---

## Part 1 · `q_mem` (milestone 1)

Statement: if `d < 1 + r < u` then `0 < q r u d < 1`, so `q` and `1 - q` are positive weights.

**R1 · `unfold f`** changes the **goal**: the name `f` becomes the body of its definition.
Placeholders: `(a b : ℝ)`, `share a b := a / (a + b)`. It works on `q` and on `callPayoff` (Part 5).

| Before | After |
|---|---|
| `⊢ P (share a b)` | `⊢ P (a / (a + b))` |

**R2 · `apply div_pos`** changes the **goal list**: `div_pos : 0 < a → 0 < b → 0 < a / b`. Placeholders:
`(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 < a / b` | `⊢ 0 < a`, `⊢ 0 < b` |

**R3 · `div_lt_one`** changes the **goal**: `div_lt_one (hb : 0 < b) : a / b < 1 ↔ a < b`. Write
`rw [div_lt_one hb]`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `hb : 0 < b ⊢ a / b < 1` | `⊢ a < b` |

**R4 · `linarith`** closes the **goal** when it follows from the hypotheses by adding up multiples of
them. It first multiplies out every product of sums, so `(x + y) * z` and `x * z + y * z` are the
same to it; each remaining product of unknowns, such as `x * z`, then counts as one unknown. It never
fills in a `∀`: pass the instance in brackets, `linarith [h 2]`. Placeholders: `(x y z w : ℝ)`,
`(f : ℝ → ℝ)`.

| Before | After |
|---|---|
| `h1 : x < y, h2 : y ≤ z + 1 ⊢ x - 1 < z` | ∅ |
| `h : x * z + y * z ≤ w ⊢ (x + y) * z ≤ w` | ∅ |
| `h : ∀ (t : ℝ), f t ≤ t ⊢ f 2 < 3` (with `linarith [h 2]`) | ∅ |

**W1 · a weight strictly between 0 and 1** (R1, R2, R3, R4), on `share a b` with `0 < a`, `0 < b`:
first `hab : 0 < a + b` by R4, then

```lean-goal
⊢ 0 < share a b ∧ share a b < 1
⊢ 0 < a / (a + b) ∧ a / (a + b) < 1
⊢ 0 < a / (a + b)
⊢ a / (a + b) < 1
⊢ a < a + b
```

## Part 2 · `q_martingale` (milestone 2)

Statement: `q * u + (1 - q) * d = 1 + r`. Under the weights `q`, `1 - q` the stock grows on average
by `1 + r`, like money.

**R5 · `h.ne'` and `sub_ne_zero.2`** change the **context** (with `have`): from `h : b < a`, `h.ne'` is
`a ≠ b`, and `sub_ne_zero.2` turns `a ≠ b` into `a - b ≠ 0`. Placeholders: `(a b : ℝ)`.

| Before | After `have h' : a ≠ b := h.ne'` |
|---|---|
| `h : b < a ⊢ a - b ≠ 0` | `h' : a ≠ b ⊢ a - b ≠ 0` |

**R6 · `field_simp`** changes the **goal**: it multiplies out every denominator it knows is nonzero.
It reads `b ≠ 0` or `0 < b` from the context; without such a fact it leaves the division. It may
order the factors its own way (`b * x`). Placeholders: `(a b x : ℝ)`.

| Before | After |
|---|---|
| `hb : b ≠ 0 ⊢ a / b = x` | `⊢ a = b * x` |
| `hb : 0 < b ⊢ a / b = x` | `⊢ a = b * x` |

**W2 · an identity with a weight** (R1, R6, then `ring`), with `hab : a + b ≠ 0`:

```lean-goal
⊢ share a b * x + (1 - share a b) * y = (a * x + b * y) / (a + b)
⊢ a / (a + b) * x + (1 - a / (a + b)) * y = (a * x + b * y) / (a + b)
⊢ a * x + (a + b - a) * y = a * x + b * y
```

## Part 3 · `euro_nonneg` (milestone 3)

Statement: `0 ≤ euro r u d K m s` for every `m` and `s`. A call never has negative value.

**R7 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: `h : A ∧ B` is replaced by its two halves.
Write `obtain ⟨hq0, hq1⟩ := q_mem hd hu` to use milestone 1. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `h1 : A, h2 : B ⊢ G` |

**R8 · `induction n generalizing x with`** changes the **goal list**: one goal for `0` and one for
`n + 1`, with the hypothesis `ih` for `n`. With `generalizing x`, `ih` holds **for every `x`**, so you
can use it at `u * s` and at `d * s`. Without it, `ih` speaks about the one `x` of the goal.
Placeholders: `(P : ℕ → ℝ → Prop) (n : ℕ) (x : ℝ)`. Write the cases as
`| zero => …` and `| succ n ih => …`.

| Before | After (`generalizing x`) |
|---|---|
| `⊢ P n x` | `⊢ P 0 x`, `ih : ∀ (x : ℝ), P n x ⊢ P (n + 1) x` |

| Before | After (no `generalizing`) |
|---|---|
| `⊢ P n x` | `⊢ P 0 x`, `ih : P n x ⊢ P (n + 1) x` |

**R9 · `rw [f]` on a recursive definition** changes the **goal**: one step of the recursion. On
`walk p c (n + 1) x` it uses the `n + 1` line of the definition, on `walk p c 0 x` the `0` line.
`rw [walk] at h ⊢` does the same in `h` and in the goal. Placeholders: `(p c x y : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (walk p c (n + 1) x)` | `⊢ P (p * walk p c n (x + 1) + (1 - p) * walk p c n (x - c))` |
| `⊢ P (walk p c 0 x)` | `⊢ P (max x 0)` |
| `h : y ≤ walk p c (n + 1) x ⊢ y ≤ walk p c (n + 1) x` | `h : y ≤ p * walk p c n (x + 1) + (1 - p) * walk p c n (x - c) ⊢ y ≤ p * walk p c n (x + 1) + (1 - p) * walk p c n (x - c)` |

**R10 · `le_max_left`, `le_max_right`** close the **goal**: `le_max_left a b : a ≤ max a b` and
`le_max_right a b : b ≤ max a b`. `exact` sees through definitions, so `exact le_max_right _ _` also
proves `0 ≤ walk p c 0 x` (and `0 ≤ euro r u d K 0 s`, through `callPayoff`). Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 ≤ walk p c 0 x` | ∅ |
| `⊢ a ≤ max a b` | ∅ |

**R11 · `apply div_nonneg _ hb`** changes the **goal**: `div_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a / b`. The `_`
is left as the new goal; `hb.le` turns `hb : 0 < b` into `0 ≤ b`. Placeholders: `(a b : ℝ)`.

| Before | After `apply div_nonneg _ hb.le` |
|---|---|
| `hb : 0 < b ⊢ 0 ≤ a / b` | `⊢ 0 ≤ a` |

**R12 · `apply add_nonneg`** changes the **goal list**: `add_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a + b`.

| Before | After |
|---|---|
| `⊢ 0 ≤ a + b` | `⊢ 0 ≤ a`, `⊢ 0 ≤ b` |

**R13 · `mul_nonneg`** : `0 ≤ a → 0 ≤ b → 0 ≤ a * b`. As `apply mul_nonneg` it changes the **goal
list**; `exact mul_nonneg ha hb` closes the goal at once.

| Before | After `apply mul_nonneg` |
|---|---|
| `⊢ 0 ≤ a * b` | `⊢ 0 ≤ a`, `⊢ 0 ≤ b` |

**R14 · `h.le` and `sub_nonneg`**: `hp.le` turns `hp : p < 1` into `p ≤ 1`, and
`sub_nonneg : 0 ≤ b - a ↔ a ≤ b`. `sub_nonneg.2 h` turns `h : a ≤ b` into `0 ≤ b - a`; as a rewrite
it changes the **goal**. Placeholders: `(p : ℝ)`.

| Before | After `rw [sub_nonneg]` |
|---|---|
| `hp : p < 1 ⊢ 0 ≤ 1 - p` | `⊢ p ≤ 1` |

**W3 · a backward value is never negative** (R8, R10, R9, R12, R13, R14), on `walk`:

```lean-goal
⊢ 0 ≤ walk p c n x
⊢ 0 ≤ walk p c (n + 1) x
⊢ 0 ≤ p * walk p c n (x + 1) + (1 - p) * walk p c n (x - c)
⊢ 0 ≤ p * walk p c n (x + 1)
⊢ 0 ≤ (1 - p) * walk p c n (x - c)
```

## Part 4 · `euro_lower` (milestone 4)

Statement: `s - K / (1 + r) ^ m ≤ euro r u d K m s`. The call is worth at least the stock minus the
present value of the strike. The step: by `ih` the two next values are at least
`u * s - K / (1 + r) ^ m` and `d * s - K / (1 + r) ^ m`; their `q`-average is
`(1 + r) * s - K / (1 + r) ^ m` by milestone 2, and dividing by `1 + r` gives the bound for `m + 1`.

Getting milestone 2 into the context: its `{r}` appears in none of its explicit arguments (only
`d < u` is explicit), so write the fact with its type,
`have hmart : q r u d * u + (1 - q r u d) * d = 1 + r := q_martingale (by linarith)`, or name the
argument with `q_martingale (r := r) (by linarith : d < u)` (R19, Part 5; `u` and `d` are
implicit too, so `by linarith` needs the stated goal `: d < u`).

**R15 · `pow_zero`, `div_one`** change the **goal**: `g ^ 0 = 1` and `a / 1 = a`. Placeholders:
`(g x K : ℝ)`.

| Before | After `rw [pow_zero]` | After `rw [div_one]` |
|---|---|---|
| `⊢ P (x - K / g ^ 0)` | `⊢ P (x - K / 1)` | `⊢ P (x - K)` |

**R16 · `le_div_iff₀`** changes the **goal**: `le_div_iff₀ (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b`. The
denominator moves to the left side. Placeholders: `(a b c : ℝ)`.

| Before | After `rw [le_div_iff₀ hc]` |
|---|---|
| `hc : 0 < c ⊢ a ≤ b / c` | `⊢ a * c ≤ b` |

**R17 · `mul_le_mul_of_nonneg_left`** changes the **context** (with `have`):
`mul_le_mul_of_nonneg_left : a ≤ b → 0 ≤ w → w * a ≤ w * b`. Placeholders: `(a b w : ℝ)`.

| Before | After `have h := mul_le_mul_of_nonneg_left hab hw` |
|---|---|
| `hab : a ≤ b, hw : 0 ≤ w ⊢ G` | `h : w * a ≤ w * b ⊢ G` |

**R18 · `linear_combination e * h`** closes an equation **goal** that is `e` times the equation `h`,
up to ring algebra. Here it multiplies an equation by a variable, which `linarith` cannot do.
Placeholders: `(a b s w : ℝ)`.

| Before | After `linear_combination s * h` |
|---|---|
| `h : w * a + (1 - w) * b = 1 ⊢ w * (a * s) + (1 - w) * (b * s) = s` | ∅ |

**W4 · a lower bound with a growing denominator** (R8, R15, R10, R9, R16, R6, R4), on `grow`
(`grow g (n + 1) x = grow g n (g * x) / g`, with `hg : 0 < g`). The goals in order: the statement,
the `succ` goal, the goal after `rw [grow, le_div_iff₀ hg]`:

```lean-goal
⊢ x - 1 / g ^ n ≤ grow g n x
⊢ x - 1 / g ^ (n + 1) ≤ grow g (n + 1) x
⊢ (x - 1 / g ^ (n + 1)) * g ≤ grow g n (g * x)
```

Then `have h := ih (g * x)`, `have hk : 1 / g ^ (n + 1) * g = 1 / g ^ n` (by `field_simp`, `ring`), and
`linarith`. It multiplies out `(x - 1 / g ^ (n + 1)) * g` into `x * g - 1 / g ^ (n + 1) * g` (R4),
so `hk` matches the second monomial. In milestone 4 the same happens to
`(s - K / (1 + r) ^ (m + 1)) * (1 + r)`, which `hk` and `hlin` then fit.

## Part 5 · `payoff_le_euro` (milestone 5)

Statement: with `r ≥ 0` and `K ≥ 0`, `callPayoff K s ≤ euro r u d K m s`: exercising now never pays
more than the European call is worth.

**R19 · `f (a := e)`** fills an implicit argument `{a}` by name. Needed when `a` appears in none of
the explicit arguments: milestones 3 and 4 have `{K}`, but `hd hu hr1 m s` do not mention `K`;
milestone 2 has `{r}`, but its one explicit argument `d < u` does not mention `r`. (Stating the
fact's type with `have h : … := …` also fixes the argument.)
Without it Lean reports `don't know how to synthesize implicit argument`. Placeholder:
`walk_zero_nonneg {p c : ℝ} (x : ℝ) : 0 ≤ walk p c 0 x`.

| Before | After `have h := walk_zero_nonneg (p := 1 / 2) (c := 1) x` |
|---|---|
| `⊢ G` | `h : 0 ≤ walk (1 / 2) 1 0 x ⊢ G` |

**R20 · `apply one_le_pow₀`** changes the **goal**: `one_le_pow₀ : 1 ≤ g → 1 ≤ g ^ n`. Placeholders:
`(g : ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `hg : 1 ≤ g ⊢ 1 ≤ g ^ n` | `⊢ 1 ≤ g` |

**R21 · `div_le_self`** : `0 ≤ a → 1 ≤ b → a / b ≤ a`. As `apply div_le_self` it changes the **goal
list**. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ a / b ≤ a` | `⊢ 0 ≤ a`, `⊢ 1 ≤ b` |

**R22 · `apply max_le`** changes the **goal list**: `max_le : a ≤ c → b ≤ c → max a b ≤ c`.

| Before | After |
|---|---|
| `⊢ max a b ≤ c` | `⊢ a ≤ c`, `⊢ b ≤ c` |

## Part 6 · `american_eq_european`

Statement: `amer r u d K m s = euro r u d K m s` for every `m` and every real `s`. With `m + 1` periods
left the American value is `max (callPayoff K s) (continuation)`; by `ih` the continuation is the
European value, and by milestone 5 the `max` is that value.

**R23 · `max_eq_right`** changes the **goal**: `max_eq_right : a ≤ b → max a b = b`. Use it with
`rw [max_eq_right hab]`, or close `max a b = b` with `exact max_eq_right hab`. Placeholders: `(a b : ℝ)`.

| Before | After `rw [max_eq_right hab]` |
|---|---|
| `hab : a ≤ b ⊢ P (max a b)` | `⊢ P b` |

**W5 · walking away early is never better** (R8, R9 with `rw [quit, ih, ih]`, R23), on `quit` and
`walk`. After `rw [quit, ih, ih]` both `ih` rewrites are done (one per next position); then `h` from
W3 at `n + 1`, and `rw [walk] at h ⊢`:

```lean-goal
⊢ quit p c n x = walk p c n x
⊢ quit p c (n + 1) x = walk p c (n + 1) x
⊢ max 0 (p * walk p c n (x + 1) + (1 - p) * walk p c n (x - c)) = walk p c (n + 1) x
⊢ max 0 (p * walk p c n (x + 1) + (1 - p) * walk p c n (x - c)) = p * walk p c n (x + 1) + (1 - p) * walk p c n (x - c)
```

## Traps

- **Forgetting `generalizing s`.** Without it `ih` is `amer r u d K m s = euro r u d K m s` for the one
  `s` of the goal, and `rw [ih]` fails on `amer r u d K m (u * s)`. The same holds in milestones 3
  and 4.
- **`rw [euro]` needs `0` or `m + 1`.** On `euro r u d K m s` with a variable `m` it fails with
  "Failed to rewrite using equation theorems for `euro`". Induct first, then rewrite.
- **`linarith` does not multiply hypotheses.** It multiplies out products inside a term (R4), but
  it cannot multiply the hypothesis `hmart` by `s`. Give it the product as an
  equation (`hlin`, by `linear_combination s * hmart`, R18), or it fails.
- **`field_simp` needs a nonzero fact.** Without `hud : u - d ≠ 0` in the context it cannot clear
  `u - d`, and the following `ring` fails. For `(1 + r) ^ m` it uses `hr1 : 0 < 1 + r`.
- **Implicit `K` and `r`.** `euro_lower hd hu hr1 m s` alone fails (`don't know how to synthesize
  implicit argument`): write `euro_lower (K := K) hd hu hr1 m s` (R19). Likewise
  `have hmart := q_martingale (by linarith)` in milestone 4 fails on `{r}`: write
  `q_martingale (r := r) (by linarith : d < u)` or give `hmart` its type.
- **`0 ≤ r` is needed.** With `r = -1/2`, `u = 2`, `d = 1/4`, `K = 1` and one period at `s = 10`:
  `q = 1/7`, the European call is worth `8`, but exercising pays `9`, so `amer = 9 ≠ 8 = euro`. The
  proof uses `0 ≤ r` only in `K / (1 + r) ^ m ≤ K` (milestone 5).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| replace a name by its body | `unfold q`, `unfold callPayoff` | R1 |
| `0 < a / b` | `apply div_pos` | R2 |
| `a / b < 1` | `rw [div_lt_one hb]` | R3 |
| finish from linear facts | `linarith`, `linarith [h x]` | R4 |
| `a - b ≠ 0` from `b < a` | `sub_ne_zero.2 h.ne'` | R5 |
| clear denominators | `field_simp` (with `≠ 0` or `0 <` facts in context), then `ring` | R6 |
| split `h : A ∧ B` | `obtain ⟨h1, h2⟩ := h` | R7 |
| induction with `ih` for every `s` | `induction m generalizing s with \| zero => … \| succ m ih => …` | R8 |
| one step of a recursive def | `rw [euro]`, `rw [amer, ih, ih]`; `rw [euro] at h` (add ⊢ to rewrite the goal too) | R9 |
| `a ≤ max a b`, `b ≤ max a b` | `exact le_max_left _ _`, `exact le_max_right _ _` | R10 |
| `0 ≤ a / b` | `apply div_nonneg _ hb.le` | R11 |
| `0 ≤ a + b`, `0 ≤ a * b` | `apply add_nonneg`, `exact mul_nonneg ha hb` | R12, R13 |
| `a ≤ b` from `a < b`; `0 ≤ 1 - p` | `h.le`; `sub_nonneg.2 h` | R14 |
| `g ^ 0`, `a / 1` | `rw [pow_zero, div_one]` | R15 |
| `a ≤ b / c` | `rw [le_div_iff₀ hc]` | R16 |
| multiply an inequality by `w ≥ 0` | `mul_le_mul_of_nonneg_left hab hw` | R17 |
| an equation times a variable | `linear_combination s * h` | R18 |
| give an implicit argument | `euro_lower (K := K) …`, `q_martingale (r := r) …` | R19 |
| `1 ≤ g ^ n` | `one_le_pow₀ hg` | R20 |
| `a / b ≤ a` | `div_le_self ha hb` | R21 |
| `max a b ≤ c` | `apply max_le` | R22 |
| `max a b = b` | `exact max_eq_right hab` | R23 |
