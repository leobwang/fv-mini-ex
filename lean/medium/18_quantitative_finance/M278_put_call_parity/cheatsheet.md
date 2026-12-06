# M278 · Put-call parity from no-arbitrage: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033);
[E154](../../../easy/E154_call_put_payoff_identity/problem.lean): call and put payoffs, the case split
`rcases le_total` and `max_eq_left`/`max_eq_right`;
[E156](../../../easy/E156_spot_an_arbitrage/problem.lean): the one-period market of topic 18 (`Market`,
`cost`, `value`, `IsArbitrage`, `NoArbitrage`);
[M277](../M277_no_arbitrage_dominance/problem.lean): building an arbitrage by contradiction
(`by_contra`, `apply hM θ`, `refine ⟨?_, fun ω => ?_, Or.inl ?_⟩`). **New here:** a market with four
assets and a portfolio written as `![…]` (sums over `Fin 4`), naming a family of portfolios `θ` with
`let`, a division that `field_simp` cancels, `linear_combination`, and the family `θ s` used at two
values of `s`. The finance:

- **The bond** costs 1 today and pays `1 + r` tomorrow in every state; `r` is the riskless interest
  rate for the period, and `-1 < r`. Buying `b` bonds is **lending** `b` at rate `r`; selling them
  short is borrowing.
- **Present value.** `K / (1 + r)` bonds cost `K / (1 + r)` today and pay exactly `K` tomorrow:
  `K / (1 + r)` is the price today of `K` paid for sure tomorrow (`K` *discounted* by `1 + r`).
- **The call and the put** are European options on the stock with the same strike `K` and expiry
  tomorrow (E154): the call pays `callPayoff K (S ω) = max (S ω - K) 0`, the put
  `putPayoff K (S ω) = max (K - S ω) 0`, where `S ω` is the stock price tomorrow in state `ω`.
  `C` and `P` are their prices today, `S0` the stock's.
- **Put-call parity** is `C - P = S0 - K / (1 + r)`: long call plus short put pays `S ω - K` in every
  state, exactly like one share plus a loan of `K / (1 + r)` (borrowing it now and repaying `K`
  tomorrow). Two positions that pay the same in every state must cost the same, or buying the cheap
  one and selling the dear one is an arbitrage.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` in an entry is "the rest of your goal" (`P : ℝ → Prop`), **not** the put price of the exercise.
  The step changes only the part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type; `(a b : ℝ)` are real numbers.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `parityMarket r K S S0 C P` | the market: bond (index 0), stock (1), call (2), put (3) |
| `Market Ω 4` | a market with 4 assets (`Fin 4 = {0, 1, 2, 3}`) and states `ω : Ω` |
| `![a, b, c, d]` | the function on `Fin 4` with values `a, b, c, d` at `0, 1, 2, 3` |
| `θ : ℝ → Fin 4 → ℝ := fun s => …` | a `let` (R7): `θ` is your family of portfolios, and Lean keeps its body |
| `θ s`, `θ s 2` | the portfolio for the number `s`, and how many units of asset 2 (the call) it holds |
| `![1, S0, C, P] x` | the price of asset `x` (inside a sum over `x : Fin 4`) |
| `cost M θ`, `value M θ ω` | `∑ i, θ i * M.price i` and `∑ i, θ i * M.payoff i ω` |
| `callPayoff K (S ω)`, `putPayoff K (S ω)` | what the call and the put pay in state `ω` |
| `-(a * b)`, `-S ω` | `simp` writes `-a * b` as `-(a * b)`; `field_simp` (R10) factors a common `s` out of the whole sum, so `-(s * S ω)` becomes `-S ω` inside `s * (…)` |
| `x⁻¹` | `1 / x`; `field_simp` leaves `(1 + r)⁻¹` when it cannot cancel it (no `1 + r ≠ 0` in the context) |
| `a ≠ b` | `a = b → False` |
| `¬A` | `A → False` |
| `case inl`, `case inr` | the two goals `rcases … with h \| h` produced |
| `case refine_2` | the second goal that `refine` produced |

---

## Part 1 · `put_call_parity`

Statement: in the four-asset market with no arbitrage, `C - P = S0 - K / (1 + r)`. The idea: find
a family of portfolios `θ s` that pays 0 in every state and costs `s * (C - P - S0 + K / (1 + r))`.
If that cost were negative for some `s`, `θ s` would be an arbitrage. So the cost is never negative,
whatever the sign of `s`, and that pins the bracket to `0`.

### Facts to prove first

**R1 · `linarith`** **closes** a goal `a ≠ b` when `a < b` or `b < a` follows linearly from the
hypotheses. Use it for `hr1 : 1 + r ≠ 0`, which `field_simp` needs (R10). Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `ha : -1 < a ⊢ 1 + a ≠ 0` | no goal |

**R2 · `intro x y`** changes the **goal and the context**: a goal `∀ x y, Q x y` loses its `∀`, and
`x`, `y` join the context. `hpay`, `hcost`, `hval` and `key` all start with it.
Placeholders: `{α β : Type} (Q : α → β → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (x : α) (y : β), Q x y` | `x : α, y : β ⊢ Q x y` |

### Removing a `max` (as in E154)

**R3 · `unfold f g`** changes the **goal**: the names `f`, `g` applied to their arguments are replaced by
their bodies. Placeholders: the guide-only `lift x = max (x + 1) 1` and `sink x = max (1 - x) 1`,
`(x : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (lift x - sink x)` | `⊢ P (max (x + 1) 1 - max (1 - x) 1)` |

**R4 · `rcases le_total a b with h | h`** changes the **goal list**: `le_total a b : a ≤ b ∨ b ≤ a`, so
the goal is proved twice, once with `h : a ≤ b` and once with `h : b ≤ a`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : a ≤ b ⊢ G`, `h : b ≤ a ⊢ G` |

**R5 · `rw [max_eq_left (by linarith)]`** changes the **goal**. The lemma is
`max_eq_left : b ≤ a → max a b = a`; `(by linarith)` proves the side condition `b ≤ a` from the
context. `rw` rewrites the **first** `max` that fits, so remove the `max`s in the order they appear.
Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `hab : b < a ⊢ P (max a b)` | `hab : b < a ⊢ P a` |

**R6 · `rw [max_eq_right (by linarith)]`** changes the **goal**: `max_eq_right : a ≤ b → max a b = b`.
Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `hab : a < b ⊢ P (max a b)` | `hab : a < b ⊢ P b` |

**W1: `lift x - sink x = x`.** R2, R3, then `rcases le_total 0 x with h | h` (R4) gives two goals:

```lean-goal
⊢ max (x + 1) 1 - max (1 - x) 1 = x
```

with `h : 0 ≤ x` and with `h : x ≤ 0`. In the first, R5 then R6 (the first `max` is `max (x + 1) 1`,
whose left side is larger); in the second, R6 then R5; `ring` finishes both. `hpay` is the same
pattern with `callPayoff`/`putPayoff` and `le_total K x`.

### Cost and value of a four-asset portfolio

**R7 · `let g : α → β := fun x => e`** changes the **context**: it adds `g` together with its body
(shown after `:=`), and the goal does not change. Afterwards `g a` can be written anywhere, and it
means `e` with `a` for `x`. `simp` does **not** look inside `g` unless you name it: `simp [g]` (W2).
In the exercise, `θ` is a `let` and `simp` needs `θ` in its list. Placeholders: `(a : ℝ)`,
`(P : ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (2 * a + 1)` | `g : ℝ → ℝ := fun x => 2 * x + 1 ⊢ P (2 * a + 1)` |

**R8 · `Fin.sum_univ_four`** changes the **goal**: `∑ i, f i = f 0 + f 1 + f 2 + f 3` for a sum over
`Fin 4`. `simp` does **not** use it by itself: name it. Placeholders: `(f : Fin 4 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1 + f 2 + f 3)` |

**R9 · `simp [mk]`** changes the **goal**: with the name of a `def` that builds a structure (here the
guide's `corner a b`, a `Shop` whose `tag` is `![2, a, b, 1]`), `simp` unfolds it, reads the field, and
evaluates `![…] 2` to the entry at index 2 (the `Matrix.cons_val…` lemmas, which `simp` knows).
In the exercise the `def` is `parityMarket`: name it in the `simp` call. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((corner a b).tag 2)` | `⊢ P b` |

**W2: the till total of a family of baskets.** In the guide, `till sh w = ∑ x, w x * sh.tag x`.
After `let w : ℝ → Fin 4 → ℝ := fun t => ![t, -t, 2 * t, t]` (R7), the goal restated with `show` is

```lean-goal
⊢ till (corner a b) (w t) = t * (3 - a + 2 * b)
```

(`show` only restates the goal with `w t`; the exercise's `hcost` is stated with `θ s` from the
start). Then `simp [w, till, corner, Fin.sum_univ_four]` (R7, R8, R9) turns it into

```lean-goal
⊢ t * 2 + -(t * a) + 2 * t * b + t = t * (3 - a + 2 * b)
```

and `ring` closes it. Without `w` in the list, `simp [till, corner, Fin.sum_univ_four]` cannot see
the basket's entries:

```lean-goal
⊢ w t 0 * 2 + w t 1 * a + w t 2 * b + w t 3 = t * (3 - a + 2 * b)
```

Without R8, `simp [till, corner]` stops at the sum:

```lean-goal
⊢ ∑ x, ![t, -t, 2 * t, t] x * ![2, a, b, 1] x = t * (3 - a + 2 * b)
```

Without the shop's name, `simp [till, Fin.sum_univ_four]` cannot read the prices:

```lean-goal
⊢ t * (corner a b).tag 0 + -(t * (corner a b).tag 1) + 2 * t * (corner a b).tag 2 + t * (corner a b).tag 3 = t * (3 - a + 2 * b)
```

**R10 · `field_simp`** changes the **goal**: it clears divisions, here cancelling `a / b * b` to `a`. It
cancels only when `hb : b ≠ 0` is in the context; otherwise it leaves the division (a `(1 + r)⁻¹`) and the
next step fails. Placeholders: `(a b t x : ℝ)`.

| Before | After |
|---|---|
| `hb : b ≠ 0 ⊢ t * (a / b) * b + -(t * x) = 0` | `hb : b ≠ 0 ⊢ t * (a + -x) = 0` |

**R11 · `linear_combination e`** **closes** a goal `lhs = rhs` when `lhs - rhs` and
`e.left - e.right` are equal as polynomials (it checks this with `ring`). `e` is an equation built from
hypotheses: `t * h` multiplies `h` by `t`, and `h₁ + h₂`, `-h` also work. Use it when a hypothesis is
needed **times a variable**: `linarith` cannot multiply by `t`. Placeholders: `(t a b : ℝ)`,
`h : a - b = 1`.

| Before | After |
|---|---|
| `h : a - b = 1 ⊢ t * (a - b - 1) = 0` | no goal |

**W3: a division that cancels, then a hypothesis times `t`.** From `hb : b ≠ 0` and `hfg : f - g = a`,
prove `t * (a / b) * b - t * f + t * g = 0`. `field_simp` (R10) leaves

```lean-goal
⊢ t * (a - f + g) = 0
```

and `linear_combination (-t) * hfg` (R11) closes it: `t * (a - f + g) - 0 = (-t) * ((f - g) - a)`.

### Contradiction: building an arbitrage (as in M277)

**R12 · `by_contra h`** changes the **goal and the context**: to prove `G`, assume `h : ¬G` and prove
`False`. Placeholders: `(G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ¬G ⊢ False` |

**R13 · `rw [not_le] at h`** changes the **context**: `not_le : ¬a ≤ b ↔ b < a`. Only for readability:
`linarith` reads `¬a ≤ b` too. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `h : ¬a ≤ b ⊢ b < a` | `h : b < a ⊢ b < a` |

**R14 · `apply hN x`** changes the **goal**: with `hN : ∀ x, ¬A x`, the goal `False` becomes `A x`.
`hM : NoArbitrage M` has this shape once its `def` is unfolded, and `apply` unfolds it for you.
Placeholders: `{α : Type} (A : α → Prop) (x : α)`.

| Before | After |
|---|---|
| `⊢ False` | `⊢ A x` |

**R15 · `refine ⟨?_, fun ω => ?_, Or.inl ?_⟩`** changes the **goal list**: the three parts of
`A ∧ (∀ ω, B ω) ∧ (C ∨ D)` become three goals, with `ω` in the second goal's context and the left side
`C` of the `∨` in the third. `refine` sees through `IsArbitrage`. Here the portfolio pays 0 in every state,
so the strict part must be the cost (`Or.inl`). Placeholders: `{Ω : Type} (A C D : Prop) (B : Ω → Prop)`.

| Before | After |
|---|---|
| `⊢ A ∧ (∀ (ω : Ω), B ω) ∧ (C ∨ D)` | `⊢ A`, `ω : Ω ⊢ B ω`, `⊢ C` |

**R16 · `linarith [h 1, h 2]`** **closes** a linear goal from the hypotheses plus the instances you list
in brackets. `linarith` never instantiates a `∀` by itself; list each instance, here two of them. In the
exercise the instances are `key 1` and `key (-1)`. Placeholders: `(g : ℝ → ℝ) (h : ∀ k, g k ≤ k)`.

| Before | After |
|---|---|
| `hc : c ≤ g 1 + g 2 ⊢ c ≤ 3` | no goal |

**W4: a family of deals, used at `k = 1` and `k = -1`.** In the guide, `Windfall c v` says a deal costing
`c` today and paying `v` tomorrow is free money. From `hN : ∀ k, ¬Windfall (k * x) 0`, first prove
`0 ≤ k * x` for an arbitrary `k` (in the exercise this is `key`, after `intro s`): R12, R13, then
`apply hN k` (R14) gives

```lean-goal
⊢ Windfall (k * x) 0
```

and `refine ⟨?_, le_refl 0, Or.inl ?_⟩` (R15) leaves two goals that `linarith` closes:

```lean-goal
⊢ k * x ≤ 0
⊢ k * x < 0
```

Then, from `key : ∀ k : ℝ, 0 ≤ k * x`, `linarith [key 1, key (-1)]` (R16) proves `x = 0`: `0 ≤ 1 * x`
and `0 ≤ -1 * x`.

---

## Traps

- **`K / (1 + r)` bonds, not `K`.** The bond pays `1 + r`, so `K` bonds pay `K * (1 + r)`. To receive
  exactly `K` tomorrow, hold `K / (1 + r)` bonds; with `K` bonds the portfolio does not pay 0.
- **`field_simp` needs `hr1 : 1 + r ≠ 0` in the context** (R1, R10). Without it, `field_simp` keeps
  `(1 + r)⁻¹`, and `linear_combination` fails with "ring failed" at
  `-(s * K) + s * K * r * (1 + r)⁻¹ + s * K * (1 + r)⁻¹ = 0`.
- **`linarith [hpay (S ω)]` fails on `hval`**: after `field_simp` the goal is
  `s * (K + -S ω + callPayoff K (S ω) + -putPayoff K (S ω)) = 0`, and `hpay (S ω)` is needed times `s`.
  Use `linear_combination s * hpay (S ω)` (R11).
- **`simp` does not split a sum over `Fin 4` by itself**: name `Fin.sum_univ_four` (R8, W2), and name
  `parityMarket` too, or the prices stay as `(parityMarket r K S S0 C P).price 0` (W2).
- **Name `θ` in the `simp` list** (R7). Without it, `simp` stops at
  `θ s 0 + θ s 1 * S0 + θ s 2 * C + θ s 3 * P = s * (C - P - S0 + K / (1 + r))`.
- **`rw [hval]` closes the value goal by itself**: it leaves `0 ≤ 0`, which `rw` closes with `rfl`.
  A `linarith` after it fails with "No goals to be solved".
- **Both signs.** One portfolio only shows `C - P ≤ S0 - K / (1 + r)` or the reverse. Stating `key` for
  every `s` and using it at `s = 1` and `s = -1` gives both with one proof (R16, W4).
- **No `Or.inr` here**: the portfolio pays 0 in every state, so the arbitrage must come from a negative
  cost (`Or.inl`, R15).
- **`P` in the guide is not the put price.** In the guide `P` is the rest of the goal; in the exercise
  `P` is the put's price.
- `hpay` needs E154's order: `rw` rewrites the first `max` it can, so in the case `x ≤ K` start with
  `max_eq_right` (R6, then R5). `ring` before removing both `max` fails.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `1 + r ≠ 0` from `-1 < r` | `linarith` | R1 |
| goal `∀ s ω, …` | `intro s ω` | R2 |
| see a payoff's `max` | `unfold callPayoff putPayoff` | R3 |
| split on which of `K`, `x` is larger | `rcases le_total K x with h \| h` | R4 |
| remove `max a b` | `rw [max_eq_left (by linarith)]` / `rw [max_eq_right (by linarith)]` | R5, R6 |
| name a family of portfolios | `let θ : ℝ → Fin 4 → ℝ := fun s => ![…]` | R7 |
| sum over `Fin 4` | `Fin.sum_univ_four` (inside `simp [...]`) | R8 |
| cost/value in the parity market | `simp [θ, cost, parityMarket, Fin.sum_univ_four]`, then `ring` | R7, R8, R9, W2 |
| cancel `x / (1 + r) * (1 + r)` | `field_simp`, with `hr1 : 1 + r ≠ 0` in context | R10 |
| use `h` times `s` | `linear_combination s * h` | R11, W3 |
| proof by contradiction | `by_contra h`, `rw [not_le] at h` | R12, R13 |
| `False` from `hM : NoArbitrage M` | `apply hM θ` | R14 |
| build an arbitrage, cost `< 0` side | `refine ⟨?_, fun ω => ?_, Or.inl ?_⟩` | R15 |
| use a `∀` at two values | `linarith [key 1, key (-1)]` | R16, W4 |
| see the state | infoview | |
