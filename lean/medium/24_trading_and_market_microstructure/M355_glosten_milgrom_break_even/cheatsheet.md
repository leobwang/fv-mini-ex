# M355 · Glosten-Milgrom: the competitive ask breaks even: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033: `have`, `rw`, `constructor`), plus `ring` (E034) and
`linarith` (E035). **New here:** definitions over `ℝ` that divide (`noncomputable def`); clearing a
denominator with `field_simp` once it is known to be positive; `nlinarith`; `linear_combination`;
moving a positive denominator across `≤` (`le_div_iff₀`, `div_le_iff₀`); building a nonnegative
product by hand (`mul_nonneg`, `sub_nonneg`). The trading notions (all over `ℝ`):

- **market maker** (MM): posts a price at which it sells (the **ask**) and must fill whoever comes.
  It does not know the asset's value.
- **value** `V`: what the asset is really worth, `VH` (high) with prior probability `θ` and `VL` (low)
  otherwise. **Prior mean** `EV = θ * VH + (1 - θ) * VL`: the value's expectation before any order.
- **informed trader** (fraction `μ` of traders): knows `V`, buys exactly when `V = VH`.
  **Uninformed (noise) trader** (fraction `1 - μ`): buys with probability 1/2 whatever `V` is.
- **joint buy probabilities** `pBuyH θ μ = P(V = VH and a buy)`, `pBuyL θ μ = P(V = VL and a buy)`.
  Their sum is the probability of a buy.
- **competitive ask** `ask = E[V | buy] = (VH * pBuyH + VL * pBuyL) / (pBuyH + pBuyL)` (Bayes' rule).
  With many competing market makers, any ask above it is undercut and any ask below it loses money.
- **MM profit on a buy** `ask - V`: cash `ask` in, an asset worth `V` out. **Break even**: its
  expectation over the buys, `pBuyH * (ask - VH) + pBuyL * (ask - VL)`, is `0`.
- **adverse selection**: the MM loses `VH - ask` to every informed buyer and gains `ask - EV` on
  average from every uninformed one; `uninformed_pay_informed` says the two cancel. The gap
  `ask - EV ≥ 0` is the half-spread this information asymmetry forces on the ask side.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `G : Prop` is a goal the entry does not care about.
- Placeholders are written as Lean binders. All numbers here are real: `(a b : ℝ)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `θ`, `μ` | the prior probability of `VH`, and the fraction of informed traders |
| `pBuyH θ μ`, `pBuyL θ μ` | `P(V = VH and a buy)`, `P(V = VL and a buy)`; left folded, Lean treats them as unknown numbers |
| `ask VH VL θ μ` | the competitive ask `E[V \| buy]` |
| `EV VH VL θ` | the prior mean of the value |
| `x / d` | real division; `x / 0 = 0` in Lean, which is why every step that clears `/ d` needs `0 < d` (`field_simp` leaves `/ d` in place otherwise) |
| `(1 - μ) / 2` | the probability that a trader is uninformed AND buys |
| `case left`, `case right` | the two goals after `constructor` on `A ∧ B` |
| `case ha`, `case hb` | the two goals after `apply mul_nonneg` (R13), named after the lemma's hypotheses |

---

## Part 1 · `ask_breaks_even`

Statement: for `0 < θ < 1` and `0 ≤ μ ≤ 1`, the market maker's expected profit on a buy is zero,
`pBuyH θ μ * (ask - VH) + pBuyL θ μ * (ask - VL) = 0`. Once the denominator `pBuyH + pBuyL` of `ask`
is multiplied out, this is a ring identity.

### Unfolding definitions

**R1 · `unfold d`** changes the **goal**: the defined name `d` is replaced by its body. `unfold d₁ d₂`
does several; each must occur in the goal, or `unfold` fails. In the exercise, unfold `ask` alone when
you want to clear its denominator (keep `pBuyH`, `pBuyL` folded so the algebra stays small), and
unfold `pBuyH pBuyL` to prove the denominator positive (then R2). Placeholders: `(x y : ℝ)`, with
`share x y := x / (x + y)`.

| Before | After |
|---|---|
| `⊢ P (share x y)` | `⊢ P (x / (x + y))` |

### The denominator is positive

**R2 · `nlinarith`** **closes** an equality or inequality that follows linearly from the hypotheses
and products of pairs of them. In the exercise, after `unfold pBuyH pBuyL` the goal is
`0 < θ * (μ + (1 - μ) / 2) + (1 - θ) * ((1 - μ) / 2)`, and `nlinarith` finds it from the bounds on `θ`
and `μ`. `positivity` fails there: each summand can be `0` on its own (at `μ = 1` the second one
is), so it proves only `0 ≤`. Placeholders:
`(x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy1 : y ≤ 1)`.

| Before | After |
|---|---|
| `hx0 : 0 ≤ x, hx1 : x ≤ 1, hy1 : y ≤ 1 ⊢ x * y ≤ 1` | no goal |

### Clearing the denominator

**R3 · `field_simp`** changes the **goal**: every `/ d` is multiplied out, which needs a fact
`0 < d` (or `d ≠ 0`) in the context. What is left is usually a ring identity for `ring`. In the
exercise, prove `hD : 0 < pBuyH θ μ + pBuyL θ μ` first. Placeholders: `(a x d : ℝ) (hd : 0 < d)`.

| Before | After |
|---|---|
| `hd : 0 < d ⊢ a * (x / d - a) + x = a * x / d + x - a ^ 2` | `⊢ a * (x - a * d) + x * d = x * (a + d) - a ^ 2 * d` |

**W1: a fraction times its denominator.** `(1 - share x y) * (x + y) = y` with `h : 0 < x + y`.
R1, then R3, then `ring`:

```lean-goal
⊢ (1 - share x y) * (x + y) = y
⊢ (1 - x / (x + y)) * (x + y) = y
⊢ x + y - x = y
```

---

## Part 2 · `uninformed_pay_informed`

Statement: under the same constraints, `(1 - μ) / 2 * (ask - EV) = μ * θ * (VH - ask)`: what the
uninformed buyers overpay is what the informed buyers gain. It follows from Part 1 without any new
division, because Part 1's left side is exactly `μ * θ * (ask - VH) + (1 - μ) / 2 * (ask - EV)` once
`pBuyH`, `pBuyL` and `EV` are unfolded (`ask` can stay folded: it is just a number here).

### Using Part 1

**R4 · `have h := thm a b hab`** changes the **context**: it adds an earlier theorem's statement at
the arguments you give. A theorem is a function: pass its explicit variables first, then its
hypotheses, in the order of its statement. In the exercise,
`have h1 := ask_breaks_even VH VL θ μ hθ0 hθ1 hμ0 hμ1` gives the break-even equation as `h1`. The
guide's theorem is `avg_le (a b : ℝ) (hab : a ≤ b) : avg a b ≤ b`. Placeholders:
`(x y : ℝ) (hxy : x ≤ y) (G : Prop)`.

| Before | After |
|---|---|
| `hxy : x ≤ y ⊢ G` | `h : avg x y ≤ y ⊢ G` |

**R5 · `simp only [d] at h ⊢`** changes **a hypothesis and the goal**: `d` is unfolded wherever it
occurs. Unlike `unfold d at h ⊢`, it does not fail when `d` is missing from one of the places. In the
exercise, `h1` has `pBuyH`, `pBuyL` and the goal has `EV`: `simp only [pBuyH, pBuyL, EV] at h1 ⊢`.
Placeholders: `(a b : ℝ) (G : Prop)`, with `avg a b := (a + b) / 2`.

| Before | After |
|---|---|
| `h : P (avg a b) ⊢ G` | `h : P ((a + b) / 2) ⊢ G` |

### Rearranging

**R6 · `linear_combination h`** **closes** a goal `L = R` when `L - R` equals `h`'s left side minus its
right side, as checked by `ring`. `linear_combination c * h` uses a multiple of `h`. It does not unfold
definitions, so unfold them in `h` and in the goal first (R5). Placeholders:
`(a b m : ℝ) (h : a + b = 2 * m)`.

| Before | After |
|---|---|
| `h : a + b = 2 * m ⊢ b - m = m - a` | no goal |

**W3: unfold in a hypothesis, then rearrange.** `h : avg a b = m`, prove `b = 2 * m - a`. R5 (the goal
has no `avg`, and `simp only` does not mind), then `linear_combination 2 * h` (R6):

| Before | After |
|---|---|
| `h : avg a b = m ⊢ b = 2 * m - a` | `h : (a + b) / 2 = m ⊢ b = 2 * m - a` |

---

## Part 3 · `ask_bounds`

Statement: if also `VL ≤ VH`, then `EV ≤ ask ∧ ask ≤ VH`. A buy is good news about the value, so the
ask is at least the prior mean; and it is never above the best possible value. Clearing the
denominator, `ask - EV` has numerator `θ * (1 - θ) * μ * (VH - VL)` and `VH - ask` has numerator
`pBuyL θ μ * (VH - VL)`; both are products of nonnegative factors.

### Inequalities with a positive denominator

**R7 · `rw [le_div_iff₀ hc]`** changes the **goal**: the division on the right of `≤` is gone. The lemma
is `0 < c → (a ≤ b / c ↔ a * c ≤ b)`. Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ a ≤ b / c` | `⊢ a * c ≤ b` |

**R8 · `rw [div_le_iff₀ hc]`** changes the **goal**: the division on the left of `≤` is gone. The lemma
is `0 < c → (b / c ≤ a ↔ b ≤ a * c)`. Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ b / c ≤ a` | `⊢ b ≤ a * c` |

**W2: a fraction is at most 1.** `share x y ≤ 1` with `hy : 0 ≤ y`, `h : 0 < x + y`. R1, then R8, then
`linarith`:

```lean-goal
⊢ share x y ≤ 1
⊢ x / (x + y) ≤ 1
⊢ x ≤ 1 * (x + y)
```

### Building a nonnegative product

**R9 · `have h := mul_nonneg ha hb`** changes the **context**: it adds `0 ≤ a * b`. The lemma is
`0 ≤ a → 0 ≤ b → 0 ≤ a * b`; nest it for more factors, `mul_nonneg (mul_nonneg h₁ h₂) h₃`.
Placeholders: `(a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)`.

| Before | After |
|---|---|
| `ha : 0 ≤ a, hb : 0 ≤ b ⊢ False` | `h : 0 ≤ a * b ⊢ False` |

**R10 · `have h := sub_nonneg.2 hab`** changes the **context**. The lemma is
`sub_nonneg : 0 ≤ a - b ↔ b ≤ a`, and `.2` uses it right to left: from `hab : a ≤ b` it gives
`0 ≤ b - a`. Placeholders: `(a b : ℝ) (hab : a ≤ b)`.

| Before | After |
|---|---|
| `hab : a ≤ b ⊢ False` | `h : 0 ≤ b - a ⊢ False` |

**R11 · `have h := hab.le`** changes the **context**: a strict inequality is weakened. `hab.le` is the
lemma `LT.lt.le` applied to `hab`. In the exercise, `sub_nonneg.2 hθ1.le : 0 ≤ 1 - θ`.
Placeholders: `(a b : ℝ) (hab : a < b)`.

| Before | After |
|---|---|
| `hab : a < b ⊢ False` | `h : a ≤ b ⊢ False` |

**R12 · `linarith` with products** **closes** a goal that is linear once every product is multiplied
out. A product of unknowns such as `a * x` is then one atom, so `h : 0 ≤ a * (x - y)` counts as
`0 ≤ a * x - a * y`. In the exercise, the goal minus `key` is exactly such a rearrangement.
Placeholders: `(a x y : ℝ)`.

| Before | After |
|---|---|
| `h : 0 ≤ a * (x - y) ⊢ a * y ≤ a * x` | no goal |

**R13 · `apply mul_nonneg`** changes the **goal list**: `0 ≤ a * b` becomes two goals, `0 ≤ a` and
`0 ≤ b`. Follow it with `<;> linarith` when both are linear. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 ≤ a * b` | `⊢ 0 ≤ a`, `⊢ 0 ≤ b` |

**W4: a mixture lies above its lower end.** `ha : 0 ≤ a`, `hxy : y ≤ x`; prove
`y ≤ a * x + (1 - a) * y`. R9 with R10 adds the product fact, and R12 finishes:

| Before | After |
|---|---|
| `ha : 0 ≤ a, hxy : y ≤ x ⊢ y ≤ a * x + (1 - a) * y` | `key : 0 ≤ a * (x - y) ⊢ y ≤ a * x + (1 - a) * y` |

---

## Traps

- **The proof starts with `by`.** Each theorem ends in `:=` and the hole `sorry` is on the next line.
  Replace `sorry` with `by` followed by the tactics. Without `by`, Lean reads the first tactic as a
  term: "Unknown identifier `induction`" (or `have`, `unfold`, …).
- **A FAIL with no Lean error in sight: run `./check -v lean M355`.** On a failure `./check lean M355`
  prints only the last 25 lines, which are the checker's own probe output (`#print axioms`, elaborated
  definitions); Lean's errors come before them. `-v` shows the whole output.
- **`field_simp` without `hD` does not clear the denominator.** Real division by `0` is `0`, so it leaves
  `… / (pBuyH θ μ + pBuyL θ μ)` in place and `ring` then fails. Prove `hD` first, in each of the two
  theorems that divide (`ask_breaks_even`, `ask_bounds`).
- **`positivity` cannot prove `hD`.** It reports "failed to prove strict positivity, but it would be
  possible to prove nonnegativity": no summand of `θ * (μ + (1 - μ) / 2) + (1 - θ) * ((1 - μ) / 2)`
  is strictly positive by its shape. Use `nlinarith` (R2).
- **`unfold ask pBuyH pBuyL` before `field_simp` fails.** `hD` speaks of the folded sum
  `pBuyH θ μ + pBuyL θ μ`, so `field_simp` no longer recognises the unfolded denominator and leaves
  the division by `θ * (μ * 2 + (1 - μ)) + (1 - μ) * (1 - θ)` in place. Unfold only `ask` (R1) and
  keep `pBuyH`, `pBuyL` folded.
- **`unfold pBuyH pBuyL EV at h1 ⊢` fails**: the goal has no `pBuyH`. Use `simp only […] at h1 ⊢` (R5).
- **Part 2 by clearing the denominator again: unfold `pBuyH`, `pBuyL` after `field_simp`.**
  `hD`, `unfold ask EV`, `field_simp`, `ring` leaves `ring` unsolved, because `pBuyH θ μ` and
  `pBuyL θ μ` are still folded and `ring` treats them as unrelated unknowns. Adding
  `unfold pBuyH pBuyL` before `ring` closes it. The shorter intended route needs no division at all:
  take the break-even equation from the first theorem (R4), unfold (R5), `linear_combination h1` (R6).
- **`linear_combination h1` with the definitions still folded fails** with "ring failed": `ring` treats
  `pBuyH θ μ` and `EV VH VL θ` as unrelated unknowns.
- **`nlinarith` alone fails on `EV ≤ ask`** after the denominator is cleared: the gap is a product of
  four factors and `nlinarith` only multiplies pairs. Supply the product yourself (R9–R11), then
  `linarith` (R12).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| start a tactic proof | replace `sorry` with `by` and the tactics | |
| unfold a definition in the goal | `unfold ask` | R1 |
| the buy probability is positive | `unfold pBuyH pBuyL`, then `nlinarith` | R1, R2 |
| clear `/ d` given `0 < d` | `field_simp`, then `ring` | R3 |
| use the previous theorem | `have h1 := ask_breaks_even VH VL θ μ hθ0 hθ1 hμ0 hμ1` | R4 |
| unfold in a hypothesis and the goal | simp only [pBuyH, pBuyL, EV] at h1 ⊢ | R5 |
| goal = hypothesis rearranged | `linear_combination h1` | R6 |
| split `A ∧ B` | `constructor` | |
| `a ≤ b / c` → `a * c ≤ b` | `rw [le_div_iff₀ hD]` | R7 |
| `b / c ≤ a` → `b ≤ a * c` | `rw [div_le_iff₀ hD]` | R8 |
| a product is `≥ 0` | `mul_nonneg h₁ h₂` | R9 |
| `a ≤ b` → `0 ≤ b - a` | `sub_nonneg.2 hab` | R10 |
| `a < b` → `a ≤ b` | `hab.le` | R11 |
| finish a linear goal with products as atoms | `linarith` | R12 |
| `0 ≤ a * b` → two goals | `apply mul_nonneg <;> linarith` | R13 |
| a FAIL with no Lean error shown | `./check -v lean M355` | |
| see the state | infoview | |
