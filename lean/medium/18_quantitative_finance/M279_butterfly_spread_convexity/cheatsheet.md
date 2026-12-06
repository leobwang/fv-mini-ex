# M279 · Call prices are convex in the strike: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033),
[E154](../../../easy/E154_call_put_payoff_identity/problem.lean) (the call payoff `max (S - K) 0`,
`le_max_left`), [M277](../M277_no_arbitrage_dominance/problem.lean): building an arbitrage by
contradiction, on the one-period market of topic 18 from
[E156](../../../easy/E156_spot_an_arbitrage/problem.lean) (`Market`, `cost`, `value`, `IsArbitrage`,
`NoArbitrage`), and [M278](../M278_put_call_parity/problem.lean): portfolios written as `![…]` and
`simp [cost, <market>, Fin.sum_univ_four]` for their cost and value (here with `Fin.sum_univ_three`;
R8–R10 recall it). **New here:** bounding a `max` from above (`max_le`), multiplying an inequality by
a nonnegative weight (`mul_le_mul_of_nonneg_left`, `mul_nonneg`), and convexity in the strike.

Finance glossary:

- **Call with strike `K`:** the right, not the obligation, to buy the stock tomorrow at price `K`. If
  the stock ends at `s`, it pays `callPayoff K s = max (s - K) 0`.
- **Convex in the strike:** for strikes `K₁`, `K₃`, a weight `0 ≤ t ≤ 1` and the in-between strike
  `K₂ = t * K₁ + (1 - t) * K₃`, the value at `K₂` is at most the weighted average `t * (value at K₁) +
  (1 - t) * (value at K₃)`. Part 1 proves it for the payoff, part 2 for the price.
- **Butterfly spread:** buy `t` calls at `K₁` and `1 - t` calls at `K₃`, sell one call at `K₂`. Its
  payoff is never negative, so with no arbitrage its cost is never negative either.
- **Which strike is which.** Part 1 writes the strikes `K₁`, `K₂`, `K₃` (middle `K₂`). Part 2 stores
  them in a vector `K : Fin 3 → ℝ`, counted from 0: `K 0`, `K 1`, `K 2` are `K₁`, `K₂`, `K₃` (middle
  `K 1`). So the butterfly is `![t, -1, 1 - t]`: `t` of call 0, minus one call 1, `1 - t` of call 2.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`/`have`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `G` is any goal the step leaves alone.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[LinearOrder α]`
  is a requirement on `α` (a *type class*): here, that any two elements are comparable, which holds for `ℝ`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `callPayoff K s` | the call with strike `K` pays `max (s - K) 0` when the stock ends at `s` |
| `S` | in `callMarket S K C`, the stock: `S ω` is its price tomorrow in state `ω` (the docstring of `callPayoff K S` uses `S` for one end price, the `s` here) |
| `max a b` | the larger of `a` and `b` |
| `K₁ K₂ K₃`, `t` | three strikes and a weight; `hK : K₂ = t * K₁ + (1 - t) * K₃` puts `K₂` between them |
| `callMarket S K C` | three calls on the stock `S`; call `i` has strike `K i` and price `C i` today |
| `K 0`, `C 1` | entries of the vectors `K C : Fin 3 → ℝ`; `Fin 3 = {0, 1, 2}` |
| `![t, -1, 1 - t]` | the vector with entries `t`, `-1`, `1 - t`: the butterfly portfolio (R9) |
| `cost M θ`, `value M θ ω` | `∑ i, θ i * M.price i` and `∑ i, θ i * M.payoff i ω` |
| `(callMarket S K C).price` | the field `price` of that market, which is `C` (R10) |
| `∑ x, f x` | the sum of `f x` over every `x : Fin 3` (R8) |
| `a + -b` | what `simp` leaves for `a - b`; `ring` closes `a + -b = a - b` |
| `¬A` | `A → False` |

---

## Part 1 · `call_payoff_convex`

Statement: if `0 ≤ t ≤ 1` and `K₂ = t * K₁ + (1 - t) * K₃`, then
`callPayoff K₂ s ≤ t * callPayoff K₁ s + (1 - t) * callPayoff K₃ s`, whatever the order of the strikes.
The idea: the right side is at least `t * (s - K₁) + (1 - t) * (s - K₃) = s - K₂`, and at least `0`. The
left side is the larger of those two numbers.

### Unfolding a definition

**R1 · `unfold f`** changes the **goal**: the name `f` applied to its arguments is replaced by its body.
Placeholders: `guaranteed` (a guide-only `def`, `guaranteed L x = max x L`), `(L x : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (guaranteed L x)` | `⊢ P (max x L)` |

### Bounds on a `max`

**R2 · `le_max_left`** changes the **context**. The lemma is `le_max_left a b : a ≤ max a b`; write
`have h : a ≤ max a b := le_max_left a b` (or `le_max_left _ _`, letting Lean fill `a` and `b` from the
type you wrote). Placeholders: `{α : Type} [LinearOrder α] (a b : α)`.

| Before | After |
|---|---|
| `⊢ G` | `h : a ≤ max a b ⊢ G` |

**R3 · `le_max_right`** changes the **context**, the same way: `le_max_right a b : b ≤ max a b`.
Placeholders: `{α : Type} [LinearOrder α] (a b : α)`.

| Before | After |
|---|---|
| `⊢ G` | `h : b ≤ max a b ⊢ G` |

**R4 · `apply max_le`** changes the **goal list**. The lemma is `max_le : a ≤ c → b ≤ c → max a b ≤ c`: a
`max` is below `c` when both its arguments are. `apply` leaves its two hypotheses as goals.
Placeholders: `{α : Type} [LinearOrder α] (a b c : α)`.

| Before | After |
|---|---|
| `⊢ max a b ≤ c` | `⊢ a ≤ c`, `⊢ b ≤ c` |

### Multiplying an inequality by a nonnegative number

**R5 · `mul_le_mul_of_nonneg_left`** changes the **context**. The lemma is
`mul_le_mul_of_nonneg_left : b ≤ c → 0 ≤ a → a * b ≤ a * c`. From `h : b ≤ c` and `ha : 0 ≤ a`,
`have k := mul_le_mul_of_nonneg_left h ha` adds the product inequality. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `h : b ≤ c, ha : 0 ≤ a ⊢ G` | `k : a * b ≤ a * c ⊢ G` |

**R6 · `mul_nonneg`** changes the **context**. The lemma is `mul_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a * b`.
Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `ha : 0 ≤ a, hb : 0 ≤ b ⊢ G` | `k : 0 ≤ a * b ⊢ G` |

**R7 · `linarith`** **closes** a goal `<`, `≤` or `=` that follows linearly from the hypotheses. It first
multiplies out products such as `t * (a - b)` into `t * a - t * b`, then treats each product of two
unknowns (`t * a`, `t * max (s - K₁) 0`) as one more unknown. So it uses `hK : K₂ = t * K₁ + (1 - t) * K₃`
as it is, with no `rw [hK]`. It never multiplies two hypotheses: that is what R5 and R6 do.
Placeholders: `(t a b c : ℝ)`.

| Before | After |
|---|---|
| `h : t * (a - b) ≤ c, hb : t * b = 1 ⊢ t * a ≤ c + 1` | no goal |

**W1: the entries together.** In the guide, for `hw : 0 ≤ w`, `max (w * a) 0 ≤ w * max a 0`: R2 and R3
give `h1 : a ≤ max a 0` and `h2 : 0 ≤ max a 0`, R4 splits the goal, then R5 and R6 close the two goals:

```lean-goal
⊢ w * a ≤ w * max a 0
⊢ 0 ≤ w * max a 0
```

**W2:** after `unfold guaranteed` (R1), `⟨le_max_left x L, le_max_right x L⟩` proves

```lean-goal
⊢ x ≤ max x L ∧ L ≤ max x L
```

A library shortcut, after you know the route above: once `h1`–`h4` are in the context, `nlinarith` closes
both goals of R4 by itself, because it tries the products of pairs of hypotheses (R5, R6) for you.

---

## Part 2 · `call_price_convex`

Statement: in the market `callMarket S K C` of three calls on one stock, with no arbitrage, if
`K 1 = t * K 0 + (1 - t) * K 2` with `0 ≤ t ≤ 1`, then `C 1 ≤ t * C 0 + (1 - t) * C 2`. The idea: otherwise
the butterfly `![t, -1, 1 - t]` costs less than nothing today, and by part 1 it never pays a negative amount
tomorrow.

### Sums over three assets (as in M278, with `Fin 3`)

**R8 · `Fin.sum_univ_three`** changes the **goal**. The lemma is `∑ i, f i = f 0 + f 1 + f 2` for
`f : Fin 3 → ℝ`: a sum over three assets is written out. `simp` does **not** use it by itself: name it.
Placeholders: `(f : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1 + f 2)` |

**R9 · `simp`** changes the **goal**: it evaluates an entry of a literal vector, `![a, b, c] 1 = b` (and
likewise at `0` and `2`), by itself. `![a, b, c] : Fin 3 → α` is the vector with entries `a`, `b`, `c`.
Placeholders: `{α : Type} (a b c : α)`.

| Before | After |
|---|---|
| `⊢ P (![a, b, c] 1)` | `⊢ P b` |

**R10 · `simp [d]`** changes the **goal**: a field of a structure built by the `def` `d` becomes the value
that `d` gives it. In the guide, `(listOf p).unit` becomes `p`; in the exercise, `simp [callMarket]` turns
`(callMarket S K C).price` into `C` and `(callMarket S K C).payoff i ω` into `callPayoff (K i) (S ω)`.
Placeholders: `listOf` (a guide-only `def` building a `PriceList`), `(p : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (listOf p).unit` | `⊢ P p` |

**W3: a bill for three items.** In the guide, `invoice L w = ∑ i, w i * L.unit i`.
`simp [invoice, listOf, Fin.sum_univ_three]` unfolds `invoice` (R1), evaluates the field (R10), writes the
sum out (R8) and evaluates the vector entries (R9). It leaves `a + -b` where you wrote `a - b`; `ring`
closes it:

```lean-goal
⊢ 2 * p 0 + -p 1 = 2 * p 0 - p 1
```

**W4: without R8.** `simp [invoice, listOf]` cannot write the sum out, so the vector entries stay inside it:

```lean-goal
⊢ ∑ x, ![2, -1, 3] x * p x = 2 * p 0 - p 1 + 3 * p 2
```

### Facts for every state

**R11 · `intro x`** changes the **goal and the context**: a goal `∀ x, Q x` loses its `∀`, and `x` joins
the context. Use it to start `hval`, which holds for every state. Placeholders: `{α : Type} (Q : α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (x : α), Q x` | `x : α ⊢ Q x` |

### Contradiction: building an arbitrage (as in M277)

**R12 · `by_contra h`** changes the **goal and the context**: to prove `G`, assume `h : ¬G` and prove
`False`. Placeholders: `(G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ¬G ⊢ False` |

**R13 · `rw [not_le] at h`** changes the **context**: `not_le : ¬a ≤ b ↔ b < a`. The step is for
readability only: `linarith` also accepts `¬a ≤ b`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `h : ¬a ≤ b ⊢ b < a` | `h : b < a ⊢ b < a` |

**R14 · `apply hN x`** changes the **goal**: with `hN : ∀ x, ¬A x`, the goal `False` becomes `A x`.
`hM : NoArbitrage (callMarket S K C)` has this shape once its `def` is unfolded, and `apply` unfolds it for
you. Placeholders: `{α : Type} (A : α → Prop) (x : α)`.

| Before | After |
|---|---|
| `⊢ False` | `⊢ A x` |

**R15 · `refine ⟨?_, fun ω => ?_, Or.inl ?_⟩`** changes the **goal list**: the three parts of
`A ∧ (∀ ω, B ω) ∧ (C ∨ D)` become three goals. `fun ω => ?_` puts `ω` into the second goal's context, and
`Or.inl ?_` chooses the left side `C` of the `∨`. `refine` sees through the `def` `IsArbitrage`. Here the
contradiction gives a strict inequality, so the cost is `< 0` and `Or.inl` works.
Placeholders: `{Ω : Type} (A C D : Prop) (B : Ω → Prop)`.

| Before | After |
|---|---|
| `⊢ A ∧ (∀ (ω : Ω), B ω) ∧ (C ∨ D)` | `⊢ A`, `ω : Ω ⊢ B ω`, `⊢ C` |

**R16 · `linarith [h x]`** **closes** a linear goal, with the instance `h x` of a `∀` hypothesis added.
A theorem applied to its arguments works the same way: in the value goal, pass part 1 at the state `ω`,
`call_payoff_convex` applied to its explicit arguments in the order of its statement (end price, the
three strikes, the weight, then the three hypotheses).
Placeholders: `{α : Type} (f g : α → ℝ) (c : ℝ) (h : ∀ x, f x ≤ g x) (x : α)`.

| Before | After |
|---|---|
| `⊢ f x < c` | no goal |

---

## Traps

- `linarith` cannot multiply `h1 : s - K₁ ≤ max (s - K₁) 0` by `t`. Without the products from R5 and R6 it
  fails on both goals of R4.
- R5 needs the weight's sign: `0 ≤ 1 - t` is not a hypothesis, so prove `ht : 0 ≤ 1 - t` by `linarith` from
  `ht1` first.
- `rw [max_eq_left …]` would need to know the sign of `s - K₂`, which you don't. `apply max_le` (R4) needs no
  case split on the strikes or on `s`.
- `simp [cost, callMarket]` without `Fin.sum_univ_three` stops at
  `∑ x, ![t, -1, 1 - t] x * C x = …` (W4). With it, `simp` stops at `t * C 0 + -C 1 = t * C 0 - C 1`:
  finish with `ring`.
- `hval` is about every state: state it with `∀ ω`, start its proof with `intro ω` (R11), and use it as
  `rw [hval]` in the value goal.
- `linarith` does not use part 1 by itself: pass it at the state, `linarith [call_payoff_convex (S ω) …]`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a definition | `unfold f` | R1 |
| `a ≤ max a b`, `b ≤ max a b` | `le_max_left _ _`, `le_max_right _ _` | R2, R3 |
| goal `max a b ≤ c` | `apply max_le` | R4 |
| multiply `h : b ≤ c` by `0 ≤ a` | `have k := mul_le_mul_of_nonneg_left h ha` | R5 |
| `0 ≤ a * b` | `have k := mul_nonneg ha hb` | R6 |
| linear (in)equality | `linarith`, `linarith [thm args]` | R7, R16 |
| write out `∑ i, f i` over `Fin 3` | `Fin.sum_univ_three` | R8 |
| cost/value of `![t, -1, 1 - t]` | `simp [cost, callMarket, Fin.sum_univ_three]`, then `ring` | R8–R10, W3 |
| goal `∀ ω, …` | `intro ω` | R11 |
| proof by contradiction | `by_contra h`, `rw [not_le] at h` | R12, R13 |
| `False` from `hM : NoArbitrage M` | `apply hM θ` | R14 |
| build an arbitrage, cost `< 0` side | `refine ⟨?_, fun ω => ?_, Or.inl ?_⟩` | R15 |
| see the state | infoview | |
