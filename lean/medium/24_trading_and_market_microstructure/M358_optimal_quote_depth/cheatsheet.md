# M358 · Optimal quote depth under exponential fill intensity: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033: `have`, `rw`, `exact`, `intro`, `apply`), plus `ring`
(E034) and `linarith` (E035). **New here:** Mathlib's real exponential `Real.exp` and its tangent-line
bounds; multiplying and dividing inequalities by a positive factor; turning `0 < c` into `c ≠ 0` and
`0 ≤ c`; using a `≠` hypothesis. The trading notions (all over `ℝ`):

- **mid**: the reference price halfway between the best bid and the best ask. It does not move in
  this problem.
- **quote depth** `δ`: how far the market maker's (MM's) quote sits from the mid. The ask is at
  `mid + δ`, the bid at `mid - δ`. A deeper quote earns more per fill but fills less often.
- **fill**: a market order (an order to trade now at the best price) hits the MM's quote.
- **fill intensity** `A * Real.exp (-(k * δ))`: the expected number of fills per unit time at
  depth `δ`. `A` is the intensity at depth `0`, and `k` how fast it decays per price unit. This
  exponential shape is the standard order-flow model of Avellaneda-Stoikov.
- **revenue per fill** `δ`: selling at `mid + δ` something worth `mid` earns `δ` (the bid side is
  the mirror image).
- **expected revenue rate** `rev A k δ = A * Real.exp (-(k * δ)) * δ`: intensity times revenue per
  fill.
- **optimal depth** `δ* = 1 / k`: the depth that maximises `rev`, with value `A * Real.exp (-1) / k`.
  It is the risk-neutral limit (no inventory penalty) of the Avellaneda-Stoikov optimal spread.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`have`/`exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `G : Prop` is a goal the entry does not care about.
- Placeholders are written as Lean binders: `(a b c : ℝ)` are any real numbers, `(hc : 0 < c)` a
  hypothesis about them.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Real.exp x` | $e^x$, the real exponential |
| `Real.exp (-(k * δ))` | $e^{-k\delta}$; the brackets show the minus applies to the whole product |
| `rev A k δ` | the expected revenue rate at depth `δ` (the spec's definition) |
| `1 / k` | real division; `1 / 0 = 0` in Lean, which is why cancelling needs `k ≠ 0` |
| `c ≠ 0` | `c = 0 → False` (R18) |
| `hc.ne'`, `hc.le` | from `hc : 0 < c`: the facts `c ≠ 0` and `0 ≤ c` (R2, R3) |
| `(L x).1` | the first conjunct of the theorem `L` at `x` (R21) |
| `∀ (x : ℝ), B x` | for every real `x`; Lean prints the binder type in brackets |

---

## Part 1 · `depth_optimal`

Statement: if `0 ≤ A` and `0 < k`, then `rev A k (1 / k) = A * Real.exp (-1) / k`, and
`rev A k δ ≤ rev A k (1 / k)` for every real `δ`. In words: the expected revenue rate is largest
at depth `1 / k`, where it is `A / (e k)`. The proof is one inequality: the tangent line
$x + 1 \le e^x$ at $x = k\delta - 1$ gives $k\delta \le e^{k\delta - 1}$, so
$k\delta\, e^{-k\delta} \le e^{-1}$; multiply by `A` and divide by `k`.

### Unfolding, side facts, the value at a point

**R1 · `unfold d`** changes the **goal**: each application of the definition `d` is replaced by its
body, with the arguments put in. Placeholders: `(a b : ℝ)`, with `twice x := x + x`.

| Before | After |
|---|---|
| `⊢ P (twice a) (twice b)` | `⊢ P (a + a) (b + b)` |

**R2 · `hc.ne'`** changes the **context** (with `have h := hc.ne'`): from `hc : 0 < c` it gives
`c ≠ 0` (the lemma `LT.lt.ne'`). Most cancellation lemmas ask for `c ≠ 0`; the spec gives `0 < c`.
Usually you write it straight into a lemma call: `mul_one_div_cancel hc.ne'`. Placeholders:
`(c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ G` | `h : c ≠ 0 ⊢ G` |

**R3 · `hc.le`** changes the **context**: from `hc : 0 < c` it gives `0 ≤ c` (the lemma `LT.lt.le`).
Placeholders: `(c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ G` | `h : 0 ≤ c ⊢ G` |

**R4 · `rw [mul_one_div_cancel hc.ne']`** changes the **goal**. The lemma is
`c ≠ 0 → c * (1 / c) = 1`; `hc.ne'` (R2) supplies `c ≠ 0`. Placeholders: `(c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ P (c * (1 / c))` | `⊢ P 1` |

**R5 · `refine ⟨h, fun x => ?_⟩`** changes the **goal and the context**: the first conjunct is proved
by `h` now; `fun x => ?_` introduces a fresh `x` for the `∀` and leaves its body as the goal.
Placeholders: `(A : Prop) (B : ℝ → Prop) (ha : A)`.

| Before | After `refine ⟨ha, fun x => ?_⟩` |
|---|---|
| `⊢ A ∧ ∀ (x : ℝ), B x` | `x : ℝ ⊢ B x` |

### The exponential

**R6 · `have h := Real.add_one_le_exp x`** changes the **context**. The lemma is
`∀ x, x + 1 ≤ Real.exp x`: the tangent line at `0` lies below `exp`. You choose `x`. At `x = u - 1`
it gives `u - 1 + 1 ≤ Real.exp (u - 1)`, and `linarith` reads `u - 1 + 1` as `u`. Placeholders:
`(u : ℝ)`.

| Before | After `have h := Real.add_one_le_exp (u - 1)` |
|---|---|
| `⊢ G` | `h : u - 1 + 1 ≤ Real.exp (u - 1) ⊢ G` |

**R7 · `have h := Real.add_one_lt_exp hx`** changes the **context**. The lemma is
`x ≠ 0 → x + 1 < Real.exp x`: strict everywhere except at `0`. Its `x` is implicit and is read off
`hx`. Placeholders: `(x : ℝ) (hx : x ≠ 0)`.

| Before | After |
|---|---|
| `hx : x ≠ 0 ⊢ G` | `h : x + 1 < Real.exp x ⊢ G` |

**R8 · `rw [← Real.exp_add]`** changes the **goal**. The lemma is
`Real.exp (x + y) = Real.exp x * Real.exp y`; right to left it merges a product of two
exponentials into one. Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (Real.exp x * Real.exp y)` | `⊢ P (Real.exp (x + y))` |

**R9 · `ring_nf`** **closes** an equation whose two sides become equal once every ring expression is
normalised, including the arguments of `Real.exp`. So `Real.exp (u - 1 + -u) = Real.exp (-1)` closes:
both arguments normalise to `-1`. (`ring` treats `Real.exp (…)` as an unknown, so its own check fails
here; it then falls back to `ring_nf`, which closes the goal, and prints "Try this: ring_nf" with
"The `ring` tactic failed to close the goal". Write `ring_nf` directly.) Placeholders:
`(u : ℝ)`.

| Before | After |
|---|---|
| `⊢ Real.exp (u - 1 + -u) = Real.exp (-1)` | no goal |

**R10 · `Real.exp_pos x`** is the fact `0 < Real.exp x`; as `have h := Real.exp_pos x` it changes the
**context**. `(Real.exp_pos _).le` is `0 ≤ Real.exp _` (R3), with the `_` filled in from where it is
used. Placeholders: `(x : ℝ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : 0 < Real.exp x ⊢ G` |

**W1: a shifted tangent-line bound.** Prove `2 * t ≤ Real.exp (2 * t - 1)`. R6 at `2 * t - 1`:

| Before | After |
|---|---|
| `⊢ 2 * t ≤ Real.exp (2 * t - 1)` | `h : 2 * t - 1 + 1 ≤ Real.exp (2 * t - 1) ⊢ 2 * t ≤ Real.exp (2 * t - 1)` |

and `linarith` closes it.

**W2: two exponentials into one.** R8, then R9:

```lean-goal
⊢ Real.exp (t + 2) * Real.exp (-t) = Real.exp 2
⊢ Real.exp (t + 2 + -t) = Real.exp 2
```

### Multiplying and dividing inequalities

**R11 · `exact mul_le_mul_of_nonneg_right hbc ha`** **closes** the goal. The lemma is
`b ≤ c → 0 ≤ a → b * a ≤ c * a`. The goal must already have the shape `b * a ≤ c * a`: in the
exercise, `rw [← h2]` first turns `Real.exp (-1)` into a product with the right last factor.
Placeholders: `(a b c : ℝ) (hbc : b ≤ c) (ha : 0 ≤ a)`.

| Before | After |
|---|---|
| `ha : 0 ≤ a, hbc : b ≤ c ⊢ b * a ≤ c * a` | no goal |

**R12 · `exact mul_lt_mul_of_pos_right hbc ha`** **closes** the goal. The lemma is
`b < c → 0 < a → b * a < c * a`. Placeholders: `(a b c : ℝ) (hbc : b < c) (ha : 0 < a)`.

| Before | After |
|---|---|
| `ha : 0 < a, hbc : b < c ⊢ b * a < c * a` | no goal |

**R13 · `have h := mul_le_mul_of_nonneg_left hbc ha`** changes the **context**. The lemma is
`b ≤ c → 0 ≤ a → a * b ≤ a * c`. With `ha : 0 ≤ a` passed in, `a` is known and no type ascription is
needed. Placeholders: `(a b c : ℝ) (hbc : b ≤ c) (ha : 0 ≤ a)`.

| Before | After |
|---|---|
| `⊢ G` | `h : a * b ≤ a * c ⊢ G` |

**R14 · `have h := mul_lt_mul_of_pos_left hbc ha`** changes the **context**. The lemma is
`b < c → 0 < a → a * b < a * c`. Placeholders: `(a b c : ℝ) (hbc : b < c) (ha : 0 < a)`.

| Before | After |
|---|---|
| `⊢ G` | `h : a * b < a * c ⊢ G` |

**R15 · `rw [le_div_iff₀ hc]`** changes the **goal**: the division is gone. The lemma is
`0 < c → (a ≤ b / c ↔ a * c ≤ b)`. Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ a ≤ b / c` | `⊢ a * c ≤ b` |

**R16 · `rw [lt_div_iff₀ hc]`** changes the **goal**: the same for `<`. The lemma is
`0 < c → (a < b / c ↔ a * c < b)`. Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ a < b / c` | `⊢ a * c < b` |

**R17 · `linarith` with products** **closes** a goal that follows linearly from the hypotheses, where
each product of unknowns counts as one atom whatever the order of its factors: `a * (b * c * d)` and
`a * d * c * b` are the same atom. A division inside a product is not reordered: `a * (b / c)` and
`a * b / c` are different atoms to it (Traps). Placeholders: `(a b c d e : ℝ)`.

| Before | After |
|---|---|
| `h : a * (b * c * d) ≤ a * e ⊢ a * d * c * b ≤ a * e` | no goal |

**W3: multiply by `B ≥ 0` and clear a division.** `hu : u * 3 ≤ 5`, `hB : 0 ≤ B`; prove
`B * u ≤ B * 5 / 3`. R13, then R15 with `(by norm_num : (0 : ℝ) < 3)`:

| Before | After |
|---|---|
| `⊢ B * u ≤ B * 5 / 3` | `h : B * (u * 3) ≤ B * 5 ⊢ B * u ≤ B * 5 / 3` |
| `h : B * (u * 3) ≤ B * 5 ⊢ B * u ≤ B * 5 / 3` | `h : B * (u * 3) ≤ B * 5 ⊢ B * u * 3 ≤ B * 5` |

and `linarith` (R17) closes it. `depth_optimal` ends the same way.

---

## Part 2 · `depth_unique`

Statement: if `0 < A`, `0 < k` and `δ ≠ 1 / k`, then `rev A k δ < rev A k (1 / k)`: `1 / k` is the
only maximiser. The chain of Part 1 works with every `≤` strict, once `Real.add_one_lt_exp` (R7) gets
its hypothesis `k * δ - 1 ≠ 0`. That is what `δ ≠ 1 / k` says, after a small proof (R18–R20).

### Using `x ≠ y`, and an earlier theorem

**R18 · `intro h` on a goal `x ≠ y`** changes the **goal and the context**: `x ≠ y` is
`x = y → False`, so `intro` assumes `x = y` and the goal becomes `False`. Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ x ≠ y` | `h : x = y ⊢ False` |

**R19 · `apply hne` with `hne : x ≠ y`** changes the **goal**: to prove `False` it is enough to prove
`x = y`. Placeholders: `(x y : ℝ) (hne : x ≠ y)`.

| Before | After |
|---|---|
| `hne : x ≠ y ⊢ False` | `hne : x ≠ y ⊢ x = y` |

**R20 · `rw [eq_div_iff hc.ne']`** changes the **goal**: the division is gone. The lemma is
`c ≠ 0 → (a = b / c ↔ a * c = b)`; `hc.ne'` (R2) supplies `c ≠ 0`. Placeholders:
`(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ a = b / c` | `⊢ a * c = b` |

**R21 · `rw [(L x).1]` with your own theorem `L : ∀ x, F x = V x ∧ Q x`** changes the **goal**:
`(L x).1` is the first conjunct, an equation, and `rw` uses it. In the exercise,
`(depth_optimal A k hA.le hk).1` is the value of `rev A k (1 / k)`; `hA.le` (R3) turns the
hypothesis `0 < A` into the `0 ≤ A` that `depth_optimal` asks for. Placeholders:
`(F V : ℝ → ℝ) (Q : ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (F 2)` | `⊢ P (V 2)` |

**W4: from `t ≠ 2 / 3` to `3 * t - 2 ≠ 0`.** R18, R19, then R20 with
`(by norm_num : (3 : ℝ) ≠ 0)`:

```lean-goal
⊢ 3 * t - 2 ≠ 0
⊢ False
⊢ t = 2 / 3
⊢ t * 3 = 2
```

and `linarith` closes the last goal from `h : 3 * t - 2 = 0`.

---

## Traps

- **The proof starts with `by`.** Each theorem ends in `:=` and the hole `sorry` is on the next line.
  Replace `sorry` with `by` followed by the tactics. Without `by`, Lean reads the first tactic as a
  term: "Unknown identifier `unfold`" (or `have`, `refine`, …).
- **A FAIL with no Lean error in sight: run `./check -v lean M358`.** On a failure `./check lean M358`
  prints only the last 25 lines, which are the checker's own probe output (`#print axioms`,
  elaborated definitions); Lean's errors come before them. `-v` shows the whole output.
- **No automation does this one.** `simp`, `grind`, `nlinarith` (even with the hints
  `Real.add_one_le_exp (k * δ - 1)` and `Real.exp_pos (-(k * δ))`), `positivity` and `aesop` all fail:
  the step that matters is choosing the point `k * δ - 1` and multiplying by `Real.exp (-(k * δ))`.
- **`linarith` and division inside a product.** After `have h4 := mul_le_mul_of_nonneg_left …` with
  `h4 : A * (δ * Real.exp (-(k * δ))) ≤ A * (Real.exp (-1) / k)`, the goal
  `A * Real.exp (-(k * δ)) * δ ≤ A * Real.exp (-1) / k` does NOT follow by `linarith`:
  `A * (c / k)` and `A * c / k` are different atoms to it. Clear the division from the goal first
  (R15) and keep `h4` free of `/` (R17).
- **`ring` does not see inside `Real.exp`.** On `Real.exp (u - 1 + -u) = Real.exp (-1)` its own check
  fails; it falls back to `ring_nf` (which does close this goal) and prints "Try this: ring_nf" with
  "The `ring` tactic failed to close the goal". The message is not an error. Write `ring_nf` (R9).
- **`Real.add_one_lt_exp` takes the hypothesis, not the point.** Write `Real.add_one_lt_exp hne` with
  `hne : k * δ - 1 ≠ 0`; `Real.add_one_lt_exp (k * δ - 1)` gives "Type mismatch … is expected to have
  type ?m ≠ 0". `Real.add_one_le_exp`
  is the other way round: it takes the point.
- **`mul_one_div_cancel` and `eq_div_iff` want `k ≠ 0`, `le_div_iff₀` wants `0 < k`.** The spec gives
  `hk : 0 < k`; pass `hk.ne'` (R2) or `hk` as the lemma asks.
- **`depth_optimal` asks for `0 ≤ A`, `depth_unique` has `0 < A`.** Pass `hA.le` (R3).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| start a tactic proof | replace `sorry` with `by` and the tactics | |
| unfold `rev` | `unfold rev` | R1 |
| `0 < k` → `k ≠ 0` / `0 ≤ k` | `hk.ne'` / `hk.le` | R2, R3 |
| `k * (1 / k)` → `1` | `rw [mul_one_div_cancel hk.ne']` | R4 |
| prove `A ∧ ∀ δ, B δ` with `A` known | `refine ⟨hA, fun δ => ?_⟩` | R5 |
| `x + 1 ≤ exp x` at your point | `have h := Real.add_one_le_exp (x)` | R6 |
| `x + 1 < exp x` when `x ≠ 0` | `have h := Real.add_one_lt_exp hx` | R7 |
| `exp x * exp y` → `exp (x + y)` | `rw [← Real.exp_add]` | R8 |
| equal exponents after algebra | `ring_nf` | R9 |
| `0 < exp x` / `0 ≤ exp x` | `Real.exp_pos x` / `(Real.exp_pos _).le` | R10 |
| multiply `b ≤ c` on the right by `a ≥ 0` | `mul_le_mul_of_nonneg_right hbc ha` | R11 |
| multiply `b < c` on the right by `a > 0` | `mul_lt_mul_of_pos_right hbc ha` | R12 |
| multiply on the left | `mul_le_mul_of_nonneg_left` / `mul_lt_mul_of_pos_left` | R13, R14 |
| `a ≤ b / c` → `a * c ≤ b` | `rw [le_div_iff₀ hc]` | R15 |
| `a < b / c` → `a * c < b` | `rw [lt_div_iff₀ hc]` | R16 |
| finish a linear goal with products as atoms | `linarith` | R17 |
| prove `x ≠ y` | `intro h` | R18 |
| goal `False`, have `hne : x ≠ y` | `apply hne` | R19 |
| `a = b / c` → `a * c = b` | `rw [eq_div_iff hc.ne']` | R20 |
| use the first conjunct of an earlier theorem | `rw [(depth_optimal A k hA.le hk).1]` | R21 |
| see the state | infoview | |
