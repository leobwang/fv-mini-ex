# H210 · Glosten-Milgrom: the spread widens with informed trading, and prices learn from order flow: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033: `have`, `rw`, `constructor`, `induction`), `ring` (E034),
`linarith` (E035), and M355 (the ask side of this model; its entries `unfold`, `nlinarith`,
`le_div_iff₀`, `div_le_iff₀`, `mul_nonneg`, `sub_nonneg` come back here). **New here:** clearing
denominators by cross-multiplying (`div_eq_div_iff`, `div_sub_div`, `div_lt_div_iff₀`) and with
`field_simp`, and cancelling what `field_simp` leaves (`add_sub_cancel_left`, `div_eq_iff`); `StrictMonoOn` on an interval `Set.Icc`; using a strict monotonicity fact to argue by
contradiction; integer powers `a ^ (n : ℤ)` (`zpow`); case analysis on a `Bool`; a `List.foldl` of real
numbers proved by induction with a varying start value. The trading notions (all over `ℝ`):

- **market maker** (MM): posts an **ask** (the price at which it sells one unit) and a **bid** (the price
  at which it buys one unit), and must trade with whoever comes. It does not know the asset's value.
- **value** `V`: `VH` with prior probability `θ`, `VL` otherwise, with `VL < VH`. **Prior mean**
  `EV = θ * VH + (1 - θ) * VL`. Part 5 needs `VL ≤ VH`, Parts 7 and 8 need `VL < VH` (for `VH = VL` the
  spread is `0` for every `μ`).
- **informed trader** (fraction `μ`): knows `V`; buys when `V = VH`, sells when `V = VL`.
  **Uninformed (noise) trader** (fraction `1 - μ`): buys or sells with probability 1/2 whatever `V` is.
- **joint probabilities** `pBuyH θ μ = P(V = VH and a buy)`, `pBuyL`, `pSellH`, `pSellL` likewise.
- **competitive quotes**: `ask = E[V | buy]`, `bid = E[V | sell]` (Bayes' rule). Any ask above
  `E[V | buy]` is undercut by a competitor; any ask below it loses money on average.
- **spread** `ask - bid`: the round-trip cost an uninformed trader pays. **Adverse selection**: it is
  positive only because some traders know more than the MM. Part 4 gives its closed form, Part 7
  shows it grows with `μ`, Part 8 that it vanishes exactly when `μ = 0`.
- **belief** `p = P(V = VH)` as the MM sees it. A buy is evidence for `VH`, so it moves `p` up to
  `postBuy μ p = P(V = VH | buy) = pBuyH p μ / (pBuyH p μ + pBuyL p μ)` (Bayes' rule, the same joint
  probabilities as the quotes); a sell moves it down to `postSell μ p`.
- **mark** at belief `p`: `EV VH VL p`, the MM's estimate of `V`. Its next quotes are `ask VH VL p μ`,
  `bid VH VL p μ`. Part 11: the ask is the mark after one more buy, the bid the mark after one more
  sell, so the quotes after any trade history are the marks at the updated belief: prices learn from
  order flow.
- **odds** `p / (1 - p)`. **Net order flow** `netFlow ts` = #buys − #sells in the trade list `ts`.
  Part 10: the odds after `ts` depend on `ts` only through `netFlow ts`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`/`have`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`, wherever
  it sits in a larger goal. `G : Prop` is a goal the entry does not care about; `hg : … → G` only finishes
  the example.
- Placeholders are written as Lean binders. All numbers are real, `(a b c d : ℝ)`, unless an entry says
  otherwise (`m n : ℤ` are integer exponents, `b : Bool` a trade direction).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `θ`, `μ` | the prior probability of `VH`, and the fraction of informed traders |
| `pBuyH θ μ`, `pSellL θ μ`, … | joint probabilities; left folded, Lean treats them as unknown numbers |
| `ask VH VL θ μ`, `bid VH VL θ μ`, `spread VH VL θ μ` | the competitive quotes and their difference |
| `x / d` | real division; `x / 0 = 0` in Lean, so every step that clears `/ d` needs `d ≠ 0` or `0 < d` |
| `Set.Icc 0 1` | the closed interval `[0, 1]`; `a ∈ Set.Icc 0 1` means `0 ≤ a ∧ a ≤ 1` (R17) |
| `StrictMonoOn f s` | `∀ a ∈ s, ∀ b ∈ s, a < b → f a < f b` (R16) |
| `(fun μ => spread VH VL θ μ) μ` | that function applied to `μ`, not yet simplified to `spread VH VL θ μ` (R20) |
| `update μ θ b`, `postBuy μ θ`, `postSell μ θ` | the belief after one trade `b` (`true` = buy), starting from belief `θ` |
| `EV VH VL (postBuy μ θ)` | the mark at the belief after a buy (Part 11) |
| `pSellH θ μ + pSellL θ μ - pSellH θ μ` | what `field_simp` leaves for `1 - a / (a + b)` with `a`, `b` folded; it is `pSellL θ μ` (R35) |
| `belief μ θ ts`, `List.foldl (update μ) θ ts` | the belief after the trades `ts`, oldest first (the second is what the first unfolds to) |
| `sgn b`, `netFlow ts` | `+1`/`-1` for a buy/sell, and their sum over `ts` (integers, `ℤ`) |
| `a ^ n` with `n : ℤ` | an integer power (`zpow`); `a ^ (-1)` is `a⁻¹`. Lean prints the exponent without its type |
| `a⁻¹` | the inverse `1 / a` |
| `if false = true then x else y` | an `if` on a `Bool` that `simp only` has not evaluated yet (R27) |
| `case false`, `case true` | the two goals after `cases b` (R26) |
| `case nil`, `case cons` | the goals for `[]` and for `b :: bs` after `induction` (R32) |
| `ih : ∀ (θ : ℝ), 0 < θ → θ < 1 → …` | the induction hypothesis, for EVERY prior, with its hypotheses (R32) |

---

## Part 1 · `denom_pos` (milestone 1)

Statement: for `0 < θ < 1` and `0 ≤ μ ≤ 1`, the three denominators of the problem are positive:
`θ(1 + μ) + (1 - θ)(1 - μ)` (twice the buy probability), `θ(1 - μ) + (1 - θ)(1 + μ)` (twice the sell
probability), and `1 - μ²(2θ - 1)²`, which `ring` shows is the product of the first two.

**R1 · `nlinarith`** **closes** an (in)equality that needs products of hypotheses. It multiplies pairs of
hypotheses (and goal terms) and then runs `linarith`. It only multiplies facts that are in the context, so
prove the factors first (`have h1 : …`, `have h2 : …`) and then call it for their product. Placeholders:
`(a b : ℝ)`.

| Before | After |
|---|---|
| `ha : 0 < a, hb : 0 < b ⊢ 0 < a * b + a` | no goals |

---

## Part 2 · `ask_eq` (milestone 2)

Statement: `ask` with the `/ 2` of `pBuyH`, `pBuyL` cancelled, as one fraction:
`(VH * (θ * (1 + μ)) + VL * ((1 - θ) * (1 - μ))) / (θ * (1 + μ) + (1 - θ) * (1 - μ))`.

**R3 · `obtain ⟨h1, -, -⟩ := h`** changes the **context**: it takes the conjunction `h` apart and keeps only
the parts you name; `-` drops a part. Use it on milestone 1 applied to its arguments:
`obtain ⟨h1, -, -⟩ := denom_pos θ μ hθ0 hθ1 hμ0 hμ1`. Placeholders: `(A B C G : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ∧ C ⊢ G` | `h1 : A ⊢ G` |

**R4 · `unfold d`** changes the **goal**: the name `d` becomes its body. `unfold d₁ d₂` unfolds several;
each must occur in the goal. Unfold `ask` alone first, and `pBuyH`, `pBuyL` only after cross-multiplying.
Placeholders: `share x y = x / (x + y)` (the guide's object), `(x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (share x y)` | `⊢ P (x / (x + y))` |

**R5 · `rw [div_eq_div_iff hb hd]`** changes the **goal**: an equation of two fractions becomes the
cross-multiplied equation. The lemma is `b ≠ 0 → d ≠ 0 → (a / b = c / d ↔ a * d = c * b)`. Placeholders:
`(a b c d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0)`.

| Before | After |
|---|---|
| `⊢ a / b = c / d` | `⊢ a * d = c * b` |

**R6 · `ha.ne'`** turns `ha : 0 < a` into `a ≠ 0`, the form R5, R7 and `zpow_add₀` ask for. It is the lemma
`LT.lt.ne'` written as a field of `ha`; use it inline, `div_eq_div_iff hS.ne' h1.ne'`. Placeholders:
`(a : ℝ) (ha : 0 < a)`.

| Before | After `have h := ha.ne'` |
|---|---|
| `ha : 0 < a ⊢ G` | `h : a ≠ 0 ⊢ G` |

In `ask_eq`, `unfold ask; rw [div_eq_div_iff hS.ne' h1.ne']` leaves
`(VH * pBuyH θ μ + VL * pBuyL θ μ) * (θ * (1 + μ) + (1 - θ) * (1 - μ)) = (VH * (θ * (1 + μ)) + VL * ((1 - θ) *
(1 - μ))) * (pBuyH θ μ + pBuyL θ μ)`; `unfold pBuyH pBuyL` and `ring` finish.

**W1** (`share`): R4, then R5 with R6, then `ring`:

```lean-goal
⊢ share x y = 3 * x / (3 * x + 3 * y)
⊢ x / (x + y) = 3 * x / (3 * x + 3 * y)
⊢ x * (3 * x + 3 * y) = 3 * x * (x + y)
```

---

## Part 3 · `bid_eq` (milestone 3)

Statement: the same for the bid, with `1 - μ` and `1 + μ` swapped. Same entries as Part 2 (R3, R4, R1,
R5, R6), with the second part of milestone 1.

---

## Part 4 · `spread_closed_form`

Statement: `spread = (VH - VL) * (4θ(1 - θ)μ) / (1 - μ²(2θ - 1)²)`. After milestones 2 and 3 the spread is
one fraction minus another; make it one fraction, then cross-multiply with the right side.

**R7 · `rw [div_sub_div _ _ hb hd]`** changes the **goal**: a difference of two fractions becomes one
fraction over the product of the denominators. The lemma is
`div_sub_div (a c) : b ≠ 0 → d ≠ 0 → a / b - c / d = (a * d - b * c) / (b * d)`; the `_ _` let `rw`
find `a` and `c`. Placeholders: `(a b c d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0)`.

| Before | After |
|---|---|
| `⊢ P (a / b - c / d)` | `⊢ P ((a * d - b * c) / (b * d))` |

**R2 · `mul_pos`** is `0 < a → 0 < b → 0 < a * b`. Here it gives `0 < D₁ * D₂` for the denominator R7
produced, inline: `div_eq_div_iff (mul_pos h1 h2).ne' h3.ne'`. Placeholders: `(a b : ℝ)`.

| Before | After `have h := mul_pos ha hb` |
|---|---|
| `ha : 0 < a, hb : 0 < b ⊢ G` | `h : 0 < a * b ⊢ G` |

**W2**: R7, then R5 with R2 and R6, then `ring`:

```lean-goal
⊢ 1 / a - 1 / b = (b - a) / (a * b)
⊢ (1 * b - a * 1) / (a * b) = (b - a) / (a * b)
⊢ (1 * b - a * 1) * (a * b) = (b - a) * (a * b)
```

---

## Part 5 · `bid_le_EV_le_ask`

Statement: for `VL ≤ VH`, `bid ≤ EV ≤ ask`: a buy is good news, a sell bad news. Both gaps are
`2 * (VH - VL) * θ(1 - θ)μ` over a positive denominator. After the denominator is moved across `≤`, the
inequality is linear in the product `key`, which you build by hand.

**R8 · `rw [div_le_iff₀ hc]`** changes the **goal**: `b / c ≤ a` becomes `b ≤ a * c`. The lemma is
`0 < c → (b / c ≤ a ↔ b ≤ a * c)`. Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ b / c ≤ a` | `⊢ b ≤ a * c` |

**R13 · `rw [le_div_iff₀ hc]`**: `a ≤ b / c` becomes `a * c ≤ b`; the lemma is
`0 < c → (a ≤ b / c ↔ a * c ≤ b)`.

| Before | After |
|---|---|
| `⊢ a ≤ b / c` | `⊢ a * c ≤ b` |

**R9 · `mul_nonneg`** is `0 ≤ a → 0 ≤ b → 0 ≤ a * b`. **R10 · `sub_nonneg.2`** turns `b ≤ a` into
`0 ≤ a - b`. **R11 · `hab.le`** turns `a < b` into `a ≤ b`. Each adds a fact to the **context**; nest them
into one term for `key : 0 ≤ (VH - VL) * (θ * ((1 - θ) * μ))`, one `mul_nonneg` per `*`.

| Entry | Before | After |
|---|---|---|
| R9 `have h := mul_nonneg ha hb` | `ha : 0 ≤ a, hb : 0 ≤ b ⊢ G` | `h : 0 ≤ a * b ⊢ G` |
| R10 `have h := sub_nonneg.2 hab` | `hab : a ≤ b ⊢ G` | `h : 0 ≤ b - a ⊢ G` |
| R11 `have h := hab.le` | `hab : a < b ⊢ G` | `h : a ≤ b ⊢ G` |

**R12 · `linarith`** **closes** a goal that is linear once every product is multiplied out: a product of
unknowns such as `a * x` counts as one atom, so `h : 0 ≤ a * (x - y)` is read as `0 ≤ a * x - a * y`. It also
reads `(fun t => g t) x` as `g x`. Placeholders: `(a x y : ℝ) (g : ℝ → ℝ)`.

| Before | After |
|---|---|
| `h : 0 ≤ a * (x - y), hg : (fun t => 2 * g t) x < 0 ⊢ a * y + 2 * g x ≤ a * x` | no goals |

In the `bid` half, after `rw [bid_eq …, div_le_iff₀ h2]; unfold EV` the goal is
`VH * (θ * (1 - μ)) + VL * ((1 - θ) * (1 + μ)) ≤ (θ * VH + (1 - θ) * VL) * (θ * (1 - μ) + (1 - θ) * (1 + μ))`;
the right side minus the left is `2 * key`, so `linarith` closes it.

---

## Part 6 · `cross_mono` (milestone 4)

Statement: for `0 ≤ μ < μ'` and any `c`, `μ(1 - c²μ'²) < μ'(1 - c²μ²)`. The difference is
`(μ' - μ)(1 + c²μμ')`, positive because `c²μμ' ≥ 0`. `nlinarith` (R1) finishes once that product is in
the context.

**R14 · `sq_nonneg c`** is `0 ≤ c ^ 2`. **R15 · `h1.trans h2`** chains `a ≤ b` and `b ≤ c` into `a ≤ c`
(the lemma `le_trans`); `hμ0.trans hlt.le` gives `0 ≤ μ'`.

| Entry | Before | After |
|---|---|---|
| R14 `have h := sq_nonneg c` | `⊢ G` | `h : 0 ≤ c ^ 2 ⊢ G` |
| R15 `have h := h1.trans h2` | `h1 : a ≤ b, h2 : b ≤ c ⊢ G` | `h : a ≤ c ⊢ G` |

---

## Part 7 · `spread_strictMonoOn`

Statement: for `VL < VH`, `μ ↦ spread VH VL θ μ` is strictly increasing on `[0, 1]`: more informed
trading, wider spread. By Part 4 both spreads are `K * μ / (1 - c²μ²)` with `K = (VH - VL) * 4θ(1 - θ) > 0`
and `c = 2θ - 1`; cross-multiplied, that is milestone 4 times `K`.

**R16 · `intro a ha b hb hab`** on `⊢ StrictMonoOn f s` changes the **goal and the context**: `StrictMonoOn f s`
means `∀ a ∈ s, ∀ b ∈ s, a < b → f a < f b`, and `intro` sees through the name. Placeholders:
`(f : ℝ → ℝ) (s : Set ℝ)`.

| Before | After |
|---|---|
| `⊢ StrictMonoOn f s` | `a : ℝ, ha : a ∈ s, b : ℝ, hb : b ∈ s, hab : a < b ⊢ f a < f b` |

**R17 · `obtain ⟨h0, h1⟩ := ha`** with `ha : a ∈ Set.Icc l u` changes the **context**: membership in the
closed interval is the pair `l ≤ a`, `a ≤ u`. Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `ha : a ∈ Set.Icc 0 1 ⊢ G` | `h0 : 0 ≤ a, h1 : a ≤ 1 ⊢ G` |

**R18 · `positivity`** **closes** `0 < e` from the shape of `e`. For a factor `b - a` it looks for a hypothesis
`a < b` in the context, and for an atom `x` for `0 < x`. In the exercise it proves `hK` because `hV : VL < VH`
and `hθ1 : θ < 1` are there; without them it fails. Placeholders: `(a b x : ℝ)`.

| Before | After |
|---|---|
| `hab : a < b, hx : 0 < x ⊢ 0 < (b - a) * (4 * x)` | no goals |

**R19 · `mul_lt_mul_of_pos_left`** is `b < c → 0 < a → a * b < a * c`. Placeholders: `(a b c : ℝ)`.

| Before | After `have h := mul_lt_mul_of_pos_left hbc ha` |
|---|---|
| `hbc : b < c, ha : 0 < a ⊢ G` | `h : a * b < a * c ⊢ G` |

**R20 · `simp only`** (no lemmas) changes the **goal**: it applies each `fun` to its argument
(*beta reduction*). Needed before `rw`, which does not see `spread VH VL θ μ` inside
`(fun μ => spread VH VL θ μ) μ`. Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ (fun t => 2 * t) x < (fun t => 2 * t) y` | `⊢ 2 * x < 2 * y` |

**R21 · `rw [div_lt_div_iff₀ hb hd]`** changes the **goal**: `a / b < c / d` becomes `a * d < c * b`. The lemma
is `0 < b → 0 < d → (a / b < c / d ↔ a * d < c * b)`. Placeholders: `(a b c d : ℝ) (hb : 0 < b) (hd : 0 < d)`.

| Before | After |
|---|---|
| `⊢ a / b < c / d` | `⊢ a * d < c * b` |

After R20, the two `rw [spread_closed_form …]` and R21, the goal is
`(VH - VL) * (4 * θ * (1 - θ) * μ) * (1 - μ' ^ 2 * (2 * θ - 1) ^ 2) < (VH - VL) * (4 * θ * (1 - θ) * μ') * (1 - μ ^ 2 * (2 * θ - 1) ^ 2)`,
which is `hc` with its factors regrouped: `linarith` (R12).

**W3**: `x ↦ x / (1 + x)` is strictly increasing on `[0, 1]`: R16, R17, R20, R21, then R12:

```lean-goal
⊢ (fun x => x / (1 + x)) a < (fun x => x / (1 + x)) b
⊢ a / (1 + a) < b / (1 + b)
⊢ a * (1 + b) < b * (1 + a)
```

---

## Part 8 · `spread_eq_zero_iff`

Statement: for `VL < VH` and `μ ∈ [0, 1]`, `spread = 0 ↔ μ = 0`: without informed traders there is no
spread, and with any there is one. `←` is Part 4 at `μ = 0`. `→` by contradiction: `μ > 0` would give
`spread 0 < spread μ` by Part 7, and `spread 0 = 0`.

**R22 · `le_rfl`, `zero_le_one`** are `a ≤ a` and `0 ≤ 1`. Together, `⟨le_rfl, zero_le_one⟩` is a proof of
`0 ∈ Set.Icc 0 1` (membership is a pair, R17). Use them as the hypotheses of Part 4 at `μ := 0`:
`spread_closed_form VH VL θ 0 hθ0 hθ1 le_rfl zero_le_one`. Then `simp` closes
`(VH - VL) * (4 * θ * (1 - θ) * 0) / … = 0`.

**R23 · `by_contra hne`** changes the **goal and the context**: the goal becomes `False`, and its negation is
assumed. Placeholders: `(x : ℝ)`.

| Before | After |
|---|---|
| `⊢ x = 0` | `hne : ¬x = 0 ⊢ False` |

**R24 · `lt_of_le_of_ne`** is `a ≤ b → a ≠ b → a < b`. `hne : ¬μ = 0` says `μ ≠ 0`; `Ne.symm hne` turns it
into `0 ≠ μ`, the order the lemma needs. Placeholders: `(x : ℝ)`.

| Before | After `have h := lt_of_le_of_ne h0 (Ne.symm hne)` |
|---|---|
| `h0 : 0 ≤ x, hne : ¬x = 0 ⊢ G` | `h : 0 < x ⊢ G` |

**R25 · `hf ha hb hab`** with `hf : StrictMonoOn f s` is a proof of `f a < f b`: a `StrictMonoOn` fact is a
function of the two memberships and `a < b`. The memberships are pairs (R22, R17). Applied to Part 7, the
result prints as `(fun μ => spread VH VL θ μ) 0 < (fun μ => spread VH VL θ μ) μ`; `linarith` reads through the
`fun`s (R12). Placeholders: `(f : ℝ → ℝ) (x : ℝ)`.

| Before | After `have h := hf ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hpos` |
|---|---|
| `hf : StrictMonoOn f (Set.Icc 0 1), hx0 : 0 ≤ x, hx1 : x ≤ 1, hpos : 0 < x ⊢ G` | `h : f 0 < f x ⊢ G` |

**W4**: strict monotonicity and `f 0 = 0` force `f x = 0 → x = 0` on `[0, 1]`: R23, R24, R25, then R12:

```lean-goal
⊢ x = 0
⊢ False
```

---

## Part 9 · `odds_step` (milestone 5)

Statement: for `0 < θ < 1` and `0 ≤ μ < 1`, one trade `b` keeps the belief in `(0, 1)` and multiplies its
odds by `((1 + μ) / (1 - μ)) ^ sgn b`: by `(1 + μ)/(1 - μ)` after a buy, by its inverse after a sell.
With `μ < 1` all four joint probabilities are positive: `have hSH : 0 < pSellH θ μ := mul_pos hθ0 (by
linarith)` (R2 sees through the name). Keep `pSellH`, `pSellL` folded until the very end: the odds of
`a / (a + b)` is `a / b`, and the `/ 2` inside them only gets in the way.

**R26 · `cases b`** on `b : Bool` changes the **goal list**: one goal with `b := false`, then one with
`b := true`, in that order. Placeholders: `(P : Bool → Prop)`.

| Before | After |
|---|---|
| `b : Bool ⊢ P b` | `⊢ P false`, `⊢ P true` |

**R27 · `simp only [d, Bool.false_eq_true, ↓reduceIte]`** changes the **goal**: it unfolds `d` and evaluates
an `if` whose condition is a literal. In the `false` case the condition prints as `false = true`;
`Bool.false_eq_true` rewrites it to `False`, then `↓reduceIte` picks the `else` branch. In the `true` case
`↓reduceIte` alone does it. Placeholders: `fill v b = if b then 2 * v else v / 2` (the guide's object).

| Before | After |
|---|---|
| `⊢ P (fill v false)` | `⊢ P (v / 2)` |

In the exercise, `simp only [update, sgn, Bool.false_eq_true, ↓reduceIte]` in `case false` turns
`update μ θ false` into `postSell μ θ` and `sgn false` into `-1`.

**R28 · `rw [zpow_neg_one]`**, **`rw [zpow_one]`** change the **goal**: `a ^ (-1 : ℤ) = a⁻¹` and
`a ^ (1 : ℤ) = a`. The exponent `sgn b` is an integer, so these are `zpow` lemmas (`pow_one` is for `ℕ`
exponents and does not match). Placeholders: `(a : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a ^ (-1))` | `⊢ P a⁻¹` |
| `⊢ P (a ^ 1)` | `⊢ P a` |

**R29 · `div_pos`** is `0 < a → 0 < b → 0 < a / b`, used as a term: `exact div_pos hSH (by linarith)`.

**R30 · `rw [div_lt_one hb]`** changes the **goal**: `a / b < 1` becomes `a < b`. The lemma is
`0 < b → (a / b < 1 ↔ a < b)`. Placeholders: `(a b : ℝ) (hb : 0 < b)`.

| Before | After |
|---|---|
| `⊢ a / b < 1` | `⊢ a < b` |

**R31 · `field_simp`** changes the **goal**: it multiplies out every `/`, as R5 and R7 do by hand, but only
for the factors it can see are nonzero. It looks for `≠ 0` facts in the context in the literal form it
needs (`1 - x ≠ 0`, `y ≠ 0`), so add them first with `have`. Here it handles the nested fraction
`(N / D) / (1 - N / D)` of the odds in one step; `ring` finishes. Placeholders:
`(x y : ℝ) (hx : 1 - x ≠ 0) (hy : y ≠ 0)`.

| Before | After |
|---|---|
| `hx : 1 - x ≠ 0, hy : y ≠ 0 ⊢ x / (1 - x) = 2 / y` | `⊢ x * y = (1 - x) * 2` |

**W5** (`share`): `≠ 0` facts first, `unfold share`, then R31 leaves a ring identity:

```lean-goal
⊢ x / (x + y) * (1 / x + 1 / y) = 1 / y
⊢ y + x = x + y
```

**R35 · `rw [add_sub_cancel_left]`** changes the **goal**: `a + b - a` becomes `b`. With `pSellH`,
`pSellL` folded, `field_simp` writes `1 - a / (a + b)` as `(a + b - a) / (a + b)` and leaves `a + b - a`
as it is. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a + b - a)` | `⊢ P b` |

**R36 · `rw [div_eq_iff hc]`** changes the **goal**: `a / c = b` becomes `a = b * c`. The lemma is
`c ≠ 0 → (a / c = b ↔ a = b * c)`. Placeholders: `(a b c : ℝ) (hc : c ≠ 0)`.

| Before | After |
|---|---|
| `⊢ a / c = b` | `⊢ a = b * c` |

In `case false`, after `unfold odds postSell` and the split, the odds goal goes through `field_simp` to
`pSellH θ μ * (1 - θ) * (1 + μ) / (pSellH θ μ + pSellL θ μ - pSellH θ μ) = θ * (1 - μ)`; then
`rw [add_sub_cancel_left, div_eq_iff hSL.ne']` leaves `pSellH θ μ * (1 - θ) * (1 + μ) = θ * (1 - μ) *
pSellL θ μ`, and `unfold pSellH pSellL; ring` finish.

**W8** (`share`): the odds of a share, `share x y / (1 - share x y) = x / y`: R4, R31, then R35, R36 and
`ring`:

```lean-goal
⊢ share x y / (1 - share x y) = x / y
⊢ x / (x + y) / (1 - x / (x + y)) = x / y
⊢ y / (x + y - x) = 1
⊢ y = 1 * y
```

**W6** (`fill`): one tank step as an integer power of 2, `fill v b = v * 2 ^ (if b then 1 else -1)`: R26, then
R27 and R28 in each case, then `ring`.

---

## Part 10 · `odds_belief`

Statement: for `0 < θ < 1` and `0 ≤ μ < 1`, after any trade list `ts` the odds of the belief are
`θ / (1 - θ) * ((1 + μ) / (1 - μ)) ^ netFlow ts`. Two lists with the same net flow give the same belief.

**R32 · `induction l generalizing x with | nil => ?_ | cons b bs ih => ?_`** changes the **goal list and the
context**. `belief μ θ (b :: bs)` continues from the NEW prior `update μ θ b`, so the induction hypothesis
must hold for every prior: `generalizing θ`. The hypotheses about `θ` (`hθ0`, `hθ1`) come along, and `ih`
asks for them again. Placeholders: `{α : Type} (Q : ℝ → Prop) (P : ℝ → List α → Prop) (l : List α) (x : ℝ)`.

| Before | After |
|---|---|
| `l : List α, x : ℝ, hx : Q x ⊢ P x l` | `x : ℝ, hx : Q x ⊢ P x []`, `ih : ∀ (x : ℝ), Q x → P x bs, x : ℝ, hx : Q x ⊢ P x (b :: bs)` |

**R33 · `simp only [d, List.foldl_cons] at h ⊢`** changes a **hypothesis and the goal**: it unfolds `d` and
takes one step of the fold, `List.foldl_cons : List.foldl f s (b :: l) = List.foldl f (f s b) l`, in both
places, so the two still match for `rw [h]`. In the exercise add `netFlow` to the list: it turns
`netFlow (b :: bs)` into `sgn b + netFlow bs`. Placeholders: `fillAll v bs = bs.foldl fill v` (the guide's
object), `(v w : ℝ) (b : Bool) (bs : List Bool)`.

| Before | After |
|---|---|
| `h : fillAll (fill v b) bs = w ⊢ fillAll v (b :: bs) = w` | `h : List.foldl fill (fill v b) bs = w ⊢ List.foldl fill (fill v b) bs = w` |

**R34 · `rw [zpow_add₀ ha]`** changes the **goal**: `a ^ (m + n) = a ^ m * a ^ n` for integer exponents, given
`ha : a ≠ 0` (for `a = 0`, `0 ^ (-1) * 0 ^ 1 ≠ 0 ^ 0`). Placeholders: `(a : ℝ) (ha : a ≠ 0) (m n : ℤ)`.

| Before | After |
|---|---|
| `⊢ P (a ^ (m + n))` | `⊢ P (a ^ m * a ^ n)` |

In the cons case, after R33 the goal is
`odds (List.foldl (update μ) (update μ θ b) bs) = odds θ * ((1 + μ) / (1 - μ)) ^ (sgn b + netFlow bs)`;
`rw [h2, hodds, zpow_add₀ hr]` and `ring` finish.

**W7** (`fillAll`): `fillAll v bs = v * 2 ^ net bs` by R32, R33, R34, then W6's case split. The cons goal
before R33 is

```lean-goal
⊢ fillAll v (b :: bs) = v * 2 ^ net (b :: bs)
```

---

## Part 11 · `quotes_are_posterior_marks`

Statement: for `0 < θ < 1` and `0 ≤ μ ≤ 1`, `ask VH VL θ μ = EV VH VL (postBuy μ θ)` and
`bid VH VL θ μ = EV VH VL (postSell μ θ)`. The ask is the mark the MM would hold after a buy, the bid the
mark after a sell. `θ` is any current belief, so with `θ := belief μ θ₀ ts` this gives the quotes after
the history `ts`; with Part 10, they depend on `ts` only through `netFlow ts`.

No new entries. Prove `hB : 0 < pBuyH θ μ + pBuyL θ μ` as in milestone 2 (R4, R1); only the sum is
positive, since `pBuyL θ 1 = 0`. Then `unfold ask EV postBuy` (R4), `field_simp` (R31), which finds `hB`
in the context, and `ring`. After `field_simp` the ask half is
`VH * pBuyH θ μ + VL * pBuyL θ μ = VH * pBuyH θ μ + VL * (pBuyH θ μ + pBuyL θ μ - pBuyH θ μ)`.

**W9** (`share`): a weighted average is the mark at the share, `(a * x + b * y) / (x + y) = share x y * a +
(1 - share x y) * b`, given `h : 0 < x + y`: R4, R31, then `ring`:

```lean-goal
⊢ (a * x + b * y) / (x + y) = share x y * a + (1 - share x y) * b
⊢ (a * x + b * y) / (x + y) = x / (x + y) * a + (1 - x / (x + y)) * b
⊢ a * x + b * y = a * x + b * (x + y - x)
```

---

## Traps

- **The proof starts with `by`.** Each theorem ends in `:=` and the hole `sorry` is on the next line.
  Replace `sorry` with `by` followed by the tactics. Without `by`, Lean reads the first tactic as a term:
  "Unknown identifier `induction`" (or `have`, `obtain`, `unfold`, …).
- **A FAIL with no Lean error in sight: run `./check -v lean H210`.** On a failure `./check lean H210` prints
  only the last 25 lines, which are the checker's own probe output (`#print axioms`, elaborated
  definitions); Lean's errors come before them. `-v` shows the whole output.
- **`field_simp` then `ring` fails in Part 4.** After `rw [ask_eq …, bid_eq …]`, `field_simp` leaves terms such
  as `(1 - θ * μ * 2 + μ)⁻¹` that `ring` cannot cancel: `field_simp` does not see that every denominator is
  nonzero, even with `h1`, `h2`, `h3` in the context. Cross-multiply by hand: R7, then R5. (After the two
  `rw [ask_eq …, bid_eq …]`, `grind` also closes this goal; the hand route is the one shown because
  cross-multiplying (R5, R21) recurs in Parts 2, 3 and 7.)
- **`field_simp` in Part 9 needs `1 - θ ≠ 0` and `1 - μ ≠ 0` in the context.** Without `hθ'`, the inverse
  `(1 - θ)⁻¹` of `odds θ` survives and the final `ring` is left with
  `θ * (1 / 2) + θ * μ ^ 2 * (-1 / 2) = θ * μ ^ 2 * (1 - θ)⁻¹ * (-1 / 2) + …`.
- **Unfold `pSellH`, `pSellL` only at the end of Part 9.** `unfold odds postSell pSellH pSellL` makes the
  goal disagree with `hSH`, `hSL`: the `(by linarith)` side goals report "linarith failed", and
  `rw [add_sub_cancel_left]` finds no `a + b - a` in what `field_simp` leaves.
- **Part 11 needs `hB` in the context, and `pBuyH`, `pBuyL` folded.** Without `hB`, `field_simp` keeps
  `(pBuyH θ μ + pBuyL θ μ)⁻¹` and `ring` fails. With `unfold … pBuyH pBuyL`, the `/ 2` returns and
  `ring` is left with `(1 + θ * μ * 2 - μ)⁻¹` terms.
- **`nlinarith` proves `0 < 1 - μ ^ 2 * (2 * θ - 1) ^ 2` only with `h1`, `h2` in the context.** From the bounds
  on `θ` and `μ` alone it reports "linarith failed".
- **`positivity` proves `hK` only with `hV : VL < VH` in the context** (and `hθ1 : θ < 1`). It reads them for
  the factors `VH - VL` and `1 - θ`; without one it reports "failed to prove positivity".
- **`rw [spread_closed_form …]` right after `intro` fails** with "Did not find an occurrence of the pattern
  spread VH VL θ μ": the goal is `(fun μ => spread VH VL θ μ) μ < …`. Run `simp only` first (R20).
- **`nlinarith` alone fails on `bid ≤ EV`** after the denominator is moved over: the gap is a product of four
  factors and `nlinarith` only multiplies pairs. Build `key` (R9–R11), then `linarith`.
- **`induction ts with` (no `generalizing θ`) fails** at `ih (update μ θ b) …`: "Function expected at ih", because
  `ih` is then only about the original `θ`.
- **`cases b` gives `false` first.** In that case `simp only [update, sgn, ↓reduceIte]` leaves
  `if false = true then postBuy μ θ else postSell μ θ` untouched; add `Bool.false_eq_true` (R27).
- **`rw [pow_one]` fails** on `((1 + μ) / (1 - μ)) ^ 1`: the exponent is an integer (`ℤ`). Use `zpow_one`,
  `zpow_neg_one` (R28).
- **`unfold` fails when a name is absent.** After `cases b` and R27, `update` and `sgn` are gone; unfold only
  `odds` and the posterior that is left.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| start a tactic proof | replace `sorry` with `by` and the tactics | |
| a positive denominator | `have h1 : 0 < … := by nlinarith` | R1 |
| part of a milestone `A ∧ B ∧ C` | `obtain ⟨h1, -, -⟩ := denom_pos θ μ hθ0 hθ1 hμ0 hμ1` | R3 |
| unfold a definition | `unfold ask` | R4 |
| `a / b = c / d` → `a * d = c * b` | `rw [div_eq_div_iff hb.ne' hd.ne']` | R5, R6 |
| `0 < a` → `a ≠ 0` | `ha.ne'` | R6 |
| `a / b - c / d` → one fraction | `rw [div_sub_div _ _ hb.ne' hd.ne']` | R7 |
| positive product | `mul_pos ha hb` | R2 |
| `b / c ≤ a` / `a ≤ b / c` | `rw [div_le_iff₀ hc]` / `rw [le_div_iff₀ hc]` | R8, R13 |
| nonnegative product by hand | `mul_nonneg (sub_nonneg.2 h) (mul_nonneg ha.le hb)` | R9–R11 |
| linear after expanding products | `linarith` | R12 |
| `0 ≤ c ^ 2`, chain `≤` | `sq_nonneg c`, `h1.trans h2` | R14, R15 |
| prove `StrictMonoOn f s` | `intro a ha b hb hab` | R16 |
| take `a ∈ Set.Icc 0 1` apart | `obtain ⟨h0, h1⟩ := ha` | R17 |
| `0 < (b - a) * …` from `a < b` | `positivity` | R18 |
| multiply `b < c` by `0 < a` | `mul_lt_mul_of_pos_left hbc ha` | R19 |
| apply the `fun`s in the goal | `simp only` | R20 |
| `a / b < c / d` → `a * d < c * b` | `rw [div_lt_div_iff₀ hb hd]` | R21 |
| `0 ∈ Set.Icc 0 1` | `⟨le_rfl, zero_le_one⟩` | R22 |
| argue by contradiction | `by_contra hne` | R23 |
| `0 ≤ x`, `¬x = 0` → `0 < x` | `lt_of_le_of_ne h0 (Ne.symm hne)` | R24 |
| use `hf : StrictMonoOn f s` | `hf ha hb hab` | R25 |
| split a `Bool` | `cases b` | R26 |
| evaluate `if false`/`if true` | `simp only [d, Bool.false_eq_true, ↓reduceIte]` | R27 |
| `a ^ (-1)`, `a ^ 1` (integer exponent) | `rw [zpow_neg_one]`, `rw [zpow_one]` | R28 |
| `0 < a / b`; `a / b < 1` | `div_pos ha hb`; `rw [div_lt_one hb]` | R29, R30 |
| clear nested fractions | `have : 1 - θ ≠ 0 := by linarith` …, then `field_simp`, `ring` | R31 |
| `a + b - a` → `b` | `rw [add_sub_cancel_left]` | R35 |
| `a / c = b` → `a = b * c` | `rw [div_eq_iff hc.ne']` | R36 |
| ask = mark after a buy | `unfold ask EV postBuy`, `field_simp` (with `hB`), `ring` | R4, R31 |
| induction with a varying start | `induction ts generalizing θ with \| nil => ?_ \| cons b bs ih => ?_` | R32 |
| one fold step in `h` and the goal | `simp only [belief, List.foldl_cons, netFlow] at h2` and the goal | R33 |
| `a ^ (m + n)` → `a ^ m * a ^ n` | `rw [zpow_add₀ ha]` | R34 |
| see the state | infoview | |
