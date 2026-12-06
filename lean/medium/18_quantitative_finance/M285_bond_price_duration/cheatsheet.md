# M285 · Bond price, yield and Macaulay duration: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), and
[M277](../M277_no_arbitrage_dominance/problem.lean): `unfold`, `intro`, `obtain ⟨…⟩ := h`,
`refine ⟨…, ?_⟩` and `linarith`. If you did the easy tour, `gcongr`, `field_simp` and `HasDerivAt`
were first met in [E044](../../../easy/E044_gcongr/problem.lean),
[E045](../../../easy/E045_field_simp/problem.lean) and
[E105](../../../easy/E105_derivatives_with_hasderivat/problem.lean); they are taught again here
from scratch. **New here:** Mathlib's derivatives (`HasDerivAt`, built from the
constant, identity, sum, power and quotient rules), sums over `Finset.range`, strictly decreasing
functions on an interval (`StrictAntiOn`, `Set.Ioi`), and the tactics `gcongr`, `field_simp`, `omega`.

Finance words used here:

- **Bond, cash flow.** A bond is a promise to pay fixed amounts on fixed dates. The amount paid at time
  `t` (in whole periods) is its cash flow `c t`: coupons, and at the end the face value.
- **Yield, discounting.** The yield `y` is the one interest rate per period at which the bond's
  discounted cash flows add up to its price. Money paid at time `t` is worth `c t / (1 + y) ^ t` today.
- **Price as a function of yield.** `bondPrice T c y = ∑ t ∈ Finset.range (T + 1), c t / (1 + y) ^ t`.
  Traders quote bonds by yield; the map yield ↦ price is what part (a) differentiates and part (b)
  shows is decreasing.
- **Macaulay duration.** `D = (∑ₜ t · c t / (1 + y) ^ t) / P`: for nonnegative cash flows, the
  average payment time, each time weighted by the share of the price paid then (with mixed-sign
  flows the weights can be negative, so `D` is no longer an average and can leave `[0, T]`). A zero-coupon bond paying only at `T` has `D = T`.
- **Modified duration** is `D / (1 + y)`. Part (a) says `P'(y) = -(D / (1 + y)) · P`: a small rise
  `Δy` in yield changes the price by about `-(D / (1 + y)) · P · Δy`. That is why risk desks quote
  duration.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`have`/`apply`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- In an entry that adds a fact `h` to the context, `G` is any goal; the example's `k` only uses `h`.
- Placeholders are written as Lean binders: `(f : ℝ → ℝ)` is a real function, `(f' x : ℝ)` real
  numbers, `(s : Finset ℕ)` a finite set of natural numbers.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `HasDerivAt f f' x` | the function `f : ℝ → ℝ` has derivative `f'` at the point `x` |
| `bondPrice T c` | the price as a function of the yield, `ℝ → ℝ` (the `y` is left out) |
| `fun x => c t / (1 + x) ^ t` | the function `x ↦ c t / (1 + x)ᵗ` |
| `Finset.range (T + 1)` | the set `{0, 1, …, T}` (R20) |
| `∑ t ∈ Finset.range (T + 1), f t` | `f 0 + f 1 + … + f T` |
| `↑t` | the natural number `t` cast into `ℝ` |
| `t - 1` with `t : ℕ` | natural subtraction: `0 - 1 = 0` (R4, W2) |
| `-duration T c y * bondPrice T c y` | `(-duration T c y) * bondPrice T c y`: the `-` binds tighter than `*` (R12) |
| `Set.Ioi (-1)` | the open interval `(-1, ∞)` (R17) |
| `StrictAntiOn f s` | `f` strictly decreases on `s`: `a < b` in `s` gives `f b < f a` (R16) |
| `case zero`, `case succ` | the goals for `t = 0` and `t = n + 1` after `rcases` (R8) |
| `case hle`, `case hlt` | the "every term `≤`" and "some term `<`" goals of `Finset.sum_lt_sum` (R18) |

---

## Part 1 · `bondPrice_hasDerivAt`

Statement: for `-1 < y` and a nonzero price, the price function has derivative
`-duration T c y * bondPrice T c y / (1 + y)` at `y`. Since `duration · price` is the numerator
`∑ t · c t / (1 + y)ᵗ`, this is the term-by-term derivative `∑ -t · c t / (1 + y)ᵗ⁺¹`.
The plan: differentiate one term (R1–R10), add the terms up (R11), then rewrite (R12–R15).

### Building a derivative fact from pieces

You never prove `HasDerivAt` from the limit definition. You build it: start from facts about `x` and
constants, and apply rules with dot notation, `hf.rule …`, innermost piece first. Each rule gives a
`HasDerivAt` fact whose derivative is written in the raw form the rule produces.

**R1 · `have h := hasDerivAt_const x a`** changes the **context**: a constant function has derivative
`0`. Placeholders: `(x a : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : HasDerivAt (fun x => a) 0 x ⊢ G` |

**R2 · `have h := hasDerivAt_id' x`** changes the **context**: `fun x => x` has derivative `1`. Use the
primed version: `hasDerivAt_id` (no prime) states it for the function `id`, which then shows up as
`id x` in later goals. Placeholders: `(x : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : HasDerivAt (fun x => x) 1 x ⊢ G` |

**R3 · `have h := hf.const_add a`** changes the **context**: adding a constant does not change the
derivative. Placeholders: `(f : ℝ → ℝ) (f' x a : ℝ) (hf : HasDerivAt f f' x)`.

| Before | After |
|---|---|
| `⊢ G` | `h : HasDerivAt (fun x => a + f x) f' x ⊢ G` |

**R4 · `have h := hf.fun_pow n`** changes the **context**: the power rule (with the chain rule built in),
`d/dx f(x)ⁿ = n · f(x)ⁿ⁻¹ · f'`. The exponent `n - 1` is subtraction in `ℕ`, so at `n = 0` it is `0`,
not `-1` (W2). Placeholders: `(f : ℝ → ℝ) (f' x : ℝ) (n : ℕ) (hf : HasDerivAt f f' x)`. The version
without `fun_` states it for the function `f ^ n`, which `simp` does not turn back into a `fun`.

| Before | After |
|---|---|
| `⊢ G` | `h : HasDerivAt (fun i => f i ^ n) (↑n * f x ^ (n - 1) * f') x ⊢ G` |

**R5 · `have h := hf.fun_div hg hgx`** changes the **context**: the quotient rule,
`(f / g)' = (f' · g - f · g') / g²`, given `hgx : g x ≠ 0`. Placeholders: `(f g : ℝ → ℝ) (f' g' x : ℝ)`,
`(hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x)`.

| Before | After |
|---|---|
| `⊢ G` | `h : HasDerivAt (fun y => f y / g y) ((f' * g x - f x * g') / g x ^ 2) x ⊢ G` |

**R6 · `pow_ne_zero n h`** is the term `a ^ n ≠ 0`, from `h : a ≠ 0`. Pass it straight to R5 as `hgx`.
Placeholders: `(a : ℝ) (n : ℕ) (h : a ≠ 0)`.

**R7 · `apply h.congr_deriv`** changes the **goal**: with `h : HasDerivAt f f' x`, the goal
`HasDerivAt f g' x` becomes `f' = g'`. The rules of R1–R5 produce the derivative in their raw form;
this trades it for the form the statement wants. The two functions must agree up to unfolding a
definition: `bondPrice T c` and `fun y => ∑ …` do (W1 shows it with `rebate`).
Placeholders: `(f : ℝ → ℝ) (f' g' x : ℝ)`.

| Before | After |
|---|---|
| `h : HasDerivAt f f' x ⊢ HasDerivAt f g' x` | `h : HasDerivAt f f' x ⊢ f' = g'` |

**W1: a derivative from pieces.** In the guide, `rebate x = 3 / (2 + x) ^ 2`. Build `h` from R2 → R3 → R4
for the denominator, R1 for the numerator, R5 with R6 for the quotient. The context then has
`h : HasDerivAt (fun y => 3 / (2 + y) ^ 2) ((0 * (2 + x) ^ 2 - 3 * (↑2 * (2 + x) ^ (2 - 1) * 1)) / ((2 + x) ^ 2) ^ 2) x`,
and the goal is still

```lean-goal
⊢ HasDerivAt rebate (-6 / (2 + x) ^ 3) x
```

`apply h.congr_deriv` (R7) leaves the algebra, and `field_simp` (R10) clears the denominators;
`ring` finishes, because the exponent `2 - 1` is a numeral it can compute:

```lean-goal
⊢ (0 * (2 + x) ^ 2 - 3 * (↑2 * (2 + x) ^ (2 - 1) * 1)) / ((2 + x) ^ 2) ^ 2 = -6 / (2 + x) ^ 3
⊢ 0 * (2 + x) ^ 2 - 3 * ↑2 * (2 + x) ^ (2 - 1) = -((2 + x) * 6)
```

### Natural-number exponents

**R8 · `rcases n with _ | m`** changes the **goal list**: a goal about `n : ℕ` becomes one goal for
`n = 0` (`case zero`) and one for `n = m + 1` (`case succ`). Use it when `n - 1` appears: in the
`succ` goal it is `m + 1 - 1`, which `simp` turns into `m`. Placeholders: `(P : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `n : ℕ ⊢ P n` | `⊢ P 0`, `m : ℕ ⊢ P (m + 1)` |

**R9 · `pow_succ`** changes the **goal**: `a ^ (m + 1) = a ^ m * a`. Give it to `simp` as
`simp [pow_succ]`, so both sides show the same `a ^ m`. Placeholders: `(a : ℝ) (m : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (a ^ (m + 1))` | `⊢ P (a ^ m * a)` |

**R10 · `field_simp`** changes the **goal**: it multiplies out every denominator it knows is nonzero, and
it looks for `≠ 0` facts in the context (`h1 : 1 + y ≠ 0` here). It often closes the goal; if not,
`ring` usually does. Placeholders: `(a b c : ℝ) (hb : b ≠ 0)`.

| Before | After |
|---|---|
| `⊢ a / b = c` | `⊢ a = b * c` |

**W2: natural subtraction in an exponent.** `↑n * z ^ (n - 1) * z = ↑n * z ^ n` is true for every `n`
(at `n = 0` both sides are `0`), but `ring` fails and `simp` makes no progress: `n - 1` is not "`n`
minus one". Split first (R8):

```lean-goal
⊢ ↑0 * z ^ (0 - 1) * z = ↑0 * z ^ 0
⊢ ↑(m + 1) * z ^ (m + 1 - 1) * z = ↑(m + 1) * z ^ (m + 1)
```

`simp` closes the first. `simp [pow_succ]` (R9) turns the second into

```lean-goal
⊢ (↑m + 1) * z ^ m * z = (↑m + 1) * (z ^ m * z)
```

and `ring` closes it. In the exercise, `field_simp` plays `ring`'s part.

### Sums

**R11 · `have h := HasDerivAt.fun_sum hA`** changes the **context**: the sum rule. From
`hA : ∀ i ∈ s, HasDerivAt (A i) (A' i) x`, the sum `fun y => ∑ i ∈ s, A i y` has derivative
`∑ i ∈ s, A' i`. Lean works out `A` from `hA`, so `A i` may be a `fun` you wrote. Placeholders:
`(s : Finset ℕ) (A : ℕ → ℝ → ℝ) (A' : ℕ → ℝ) (x : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : HasDerivAt (fun y => ∑ i ∈ s, A i y) (∑ i ∈ s, A' i) x ⊢ G` |

**R12 · `neg_mul`** changes the **goal**: `-a * b = -(a * b)`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (-a * b)` | `⊢ P (-(a * b))` |

**R13 · `div_mul_cancel₀ a hb`** changes the **goal**: `a / b * b = a`, given `hb : b ≠ 0`. In the
exercise `b` is the price, and `hP` is the hypothesis. Write `div_mul_cancel₀ _ hP` and let Lean find
`a`. Placeholders: `(a b : ℝ) (hb : b ≠ 0)`.

| Before | After |
|---|---|
| `⊢ P (a / b * b)` | `⊢ P a` |

**R14 · `rw [← Finset.sum_div]`** changes the **goal**. The lemma is
`(∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a`; with `←` it pulls a common `/ a` out of a sum.
Placeholders: `(s : Finset ℕ) (f : ℕ → ℝ) (a : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i ∈ s, f i / a)` | `⊢ P ((∑ i ∈ s, f i) / a)` |

**R15 · `Finset.sum_neg_distrib`** changes the **goal**: `∑ i ∈ s, -f i = -∑ i ∈ s, f i`. The
name of the bound variable does not matter (`i` or `x`). Placeholders: `(s : Finset ℕ) (f : ℕ → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i ∈ s, -f i)` | `⊢ P (-∑ x ∈ s, f x)` |

**W3: pulling `/ a` and `-` out of a sum.** `rw [← Finset.sum_div]` (R14), then
`rw [Finset.sum_neg_distrib]` (R15), which closes the goal by `rfl`:

```lean-goal
⊢ ∑ i ∈ s, -w i / a = (-∑ i ∈ s, w i) / a
⊢ (∑ i ∈ s, -w i) / a = (-∑ i ∈ s, w i) / a
```

---

## Part 2 · `bondPrice_strictAntiOn`

Statement: if every cash flow is `≥ 0` and one paid at a time `1 ≤ t ≤ T` is `> 0`, then the price
strictly falls as the yield rises on `(-1, ∞)`. No derivative is needed. For `a < b`, every term
`c t / (1 + b)ᵗ` is at most `c t / (1 + a)ᵗ`, and the positive one at `t ≥ 1` is strictly smaller.
(A flow at `t = 0` does not depend on the yield, so it cannot give the strict part.)

**R16 · `intro a ha b hb hab`** changes the **goal and the context**: `StrictAntiOn f s` is a `def`
meaning `∀ a ∈ s, ∀ b ∈ s, a < b → f b < f a`, and `intro` sees through it.
Placeholders: `(f : ℝ → ℝ) (s : Set ℝ)`.

| Before | After |
|---|---|
| `⊢ StrictAntiOn f s` | `a : ℝ, ha : a ∈ s, b : ℝ, hb : b ∈ s, hab : a < b ⊢ f b < f a` |

**R17 · `rw [Set.mem_Ioi] at ha`** changes the **context**: `Set.mem_Ioi : a ∈ Set.Ioi b ↔ b < a`.
Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `ha : a ∈ Set.Ioi b ⊢ G` | `ha : b < a ⊢ G` |

**R18 · `apply Finset.sum_lt_sum`** changes the **goal list**: to show `∑ f < ∑ g` over the same set,
show every term `f i ≤ g i`, and some term `f i < g i`.
Placeholders: `(s : Finset ℕ) (f g : ℕ → ℝ)`.

| Before | After |
|---|---|
| `⊢ ∑ i ∈ s, f i < ∑ i ∈ s, g i` | `⊢ ∀ i ∈ s, f i ≤ g i`, `⊢ ∃ i ∈ s, f i < g i` |

**R19 · `gcongr`** changes the **goal** or closes it: for an inequality whose two sides have the same
shape (`c / b ^ n` against `c / a ^ n`), it reduces to inequalities between the parts that differ,
using monotonicity: dividing by a bigger positive number gives less, a bigger base gives a bigger
power. It closes a part when a hypothesis matches it **literally** (`hab : a ≤ b`, `ha : 0 < a`,
`1 ≤ n` for a strict power) or `positivity` proves it, and leaves the rest as goals. A `∀`
hypothesis such as `hc : ∀ j, 0 ≤ c j` does not match, so `0 ≤ c i` is left for you.
Placeholders: `(n i : ℕ) (a b : ℝ) (c : ℕ → ℝ)`.

| Before | After |
|---|---|
| `ha : 0 < a, hab : a ≤ b ⊢ c i / b ^ n ≤ c i / a ^ n` | `⊢ 0 ≤ c i` |

With `hc : 0 < c`, `hab : a < b`, `ha : 0 < a` and `hn : 1 ≤ n` in the context, `gcongr` closes
`c / b ^ n < c / a ^ n` outright. By hand, the same steps are `div_le_div_of_nonneg_left` with
`pow_le_pow_left₀`, and `div_lt_div_of_pos_left` with `pow_lt_pow_left₀`.

**W4: strictly decreasing on `(0, ∞)`.** In the guide, `toll x = 2 / x + 1 / x ^ 3`. R16, R17,
`unfold toll`, then `gcongr` (R19) closes the goal, since `ha : 0 < a` and `hab : a < b` are in the
context:

```lean-goal
⊢ StrictAntiOn toll (Set.Ioi 0)
⊢ toll b < toll a
⊢ 2 / b + 1 / b ^ 3 < 2 / a + 1 / a ^ 3
```

### Indices of a `Finset.range` sum

**R20 · `rw [Finset.mem_range]`** changes the **goal**: `i ∈ Finset.range n ↔ i < n`.
Placeholders: `(i n : ℕ)`.

| Before | After |
|---|---|
| `⊢ i ∈ Finset.range n` | `⊢ i < n` |

**R21 · `omega`** **closes** a goal of linear arithmetic over `ℕ` or `ℤ` (`+`, `-`, `≤`, `<`, numerals)
from the hypotheses. It does not work over `ℝ`; use `linarith` there. Placeholders: `(i T : ℕ)`.

| Before | After |
|---|---|
| `h : i ≤ T ⊢ i < T + 1` | no goal |

---

## Traps

- `t - 1` in the power rule is natural subtraction. `(1 + y) ^ (t - 1) * (1 + y) = (1 + y) ^ t` is false
  at `t = 0`, so `field_simp` stops short without `rcases t with _ | n` (W2). At `t = 0` the factor `↑0`
  makes both sides `0`, and `simp` closes it.
- Use the `fun_` rules (`fun_pow`, `fun_div`) and `hasDerivAt_id'` with a prime. The other versions
  state the fact for `f ^ n`, `f / g` or `id`, and the leftover `id x` or `(f ^ n) x` makes the later
  algebra messier.
- `-duration T c y * bondPrice T c y` is `(-duration T c y) * bondPrice T c y`. `div_mul_cancel₀`
  needs `… / P * P`, so rewrite with `neg_mul` (R12) first.
- `apply h.congr_deriv` only trades the derivative. If the functions differ (other than by unfolding a
  definition), it fails: build `h` for exactly `fun x => c t / (1 + x) ^ t`.
- `gcongr` needs `0 < 1 + a` as a hypothesis. From `ha : -1 < a` alone it leaves `0 < (1 + a) ^ t`
  and `0 ≤ 1 + a` as goals. Add `have ha' : 0 < 1 + a := by linarith` first.
- `Set.Ioi (-1)` membership is not `-1 < a` on the nose for `linarith`; rewrite it with
  `Set.mem_Ioi` (R17).
- The strict cash flow must sit at a time `t₀` with `1 ≤ t₀ ≤ T`: `1 ≤ t₀` makes its power strictly
  increasing, `t₀ ≤ T` puts it in the sum (`omega`, R21).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| derivative of a constant / of `x` | `hasDerivAt_const x a` / `hasDerivAt_id' x` | R1, R2 |
| derivative of `a + f x` / `f x ^ n` | `hf.const_add a` / `hf.fun_pow n` | R3, R4 |
| quotient rule | `hf.fun_div hg hgx` | R5 |
| `a ^ n ≠ 0` from `a ≠ 0` | `pow_ne_zero n h` | R6 |
| trade a derivative for an equal one | `apply h.congr_deriv` | R7 |
| split `n = 0` / `n = m + 1` | `rcases n with _ \| m` | R8 |
| `a ^ (m + 1)` → `a ^ m * a` | `simp [pow_succ]` | R9 |
| clear denominators | `field_simp` (with `≠ 0` facts in context) | R10 |
| derivative of a finite sum | `HasDerivAt.fun_sum hA` | R11 |
| `-a * b` → `-(a * b)` | `rw [neg_mul]` | R12 |
| `a / b * b` → `a` | `rw [div_mul_cancel₀ _ hb]` | R13 |
| pull `/ a` out of a sum | `rw [← Finset.sum_div]` | R14 |
| pull `-` out of a sum | `rw [Finset.sum_neg_distrib]` | R15 |
| prove `StrictAntiOn f s` | `intro a ha b hb hab` | R16 |
| `a ∈ Set.Ioi b` → `b < a` | `rw [Set.mem_Ioi] at ha` | R17 |
| `∑ f < ∑ g` termwise | `apply Finset.sum_lt_sum` | R18 |
| monotone inequality, same shape both sides | `gcongr` | R19 |
| `i ∈ Finset.range n` → `i < n` | `rw [Finset.mem_range]` | R20 |
| linear arithmetic over `ℕ` | `omega` | R21 |
| see the state | infoview | |
