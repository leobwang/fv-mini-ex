# M268 · Stochastic rounding is unbiased: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), `constructor` and `ring` (TACTIC_STATES). Integrals as
expectations `∫ z, f z ∂μ` come from E096, `nlinarith` with a square hint from E068 (here R6), `fun_prop`
from E075 (there for continuity, here for measurability, R8), and `unfold` from E151 (R1).
**New here:** Mathlib's two-point law `ProbabilityTheory.bernoulliMeasure` (printed `Ber(x, y, p)`) and its
integral formula; probabilities as elements of `unitInterval`; the floor `⌊x⌋` and fractional part
`Int.fract x`; pushforward laws `Measure.map` and the change of variables `integral_map`.

Why it matters: low-precision training (bf16/int8 weights, gradient accumulation) rounds with
*stochastic rounding*. Rounding `x` up with probability equal to its fractional part makes the rounded
value correct on average (mean `x`, Part 2), with a variance of at most `1/4` grid step² (Part 3), and on any
grid of step `s` the mean is still `x` (Part 4). That is why many small updates are not lost to rounding.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `simp only` or `exact`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the proof
state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ℝ → Prop`, or `P : Measure ℝ → Prop` for a law). The step changes
  only the part inside `P (…)`, wherever it sits in a larger goal.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `(μ : Measure ℝ)` is any measure (law) on ℝ; `(p : unitInterval)`
  is a probability, a real number packed with a proof that it lies in `[0, 1]`.
- The guide's `lerpCoin a b t ht` (gives `b` with probability `t`, else `a`) plays the role of `SR x`
  (which gives `⌊x⌋ + 1` with probability `Int.fract x`, else `⌊x⌋`). `(lerpCoin a b t ht).map (fun z => 3 * z)`
  plays the role of `SRs s x`, with `3` in place of `s`. `F` with `hF : ∀ y, F y = y` plays the role of
  `sr_unbiased` in R10.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Measure ℝ` | a measure on ℝ; here always a probability law of a random real number |
| `Ber(x, y, p)` | `bernoulliMeasure x y p`: the value `x` with probability `p`, the value `y` with probability `1 - p` |
| `unitInterval`, `↑unitInterval` | the set `[0, 1]` of reals, and the type of its elements (probabilities) |
| `⟨t, ht⟩` | the probability `t`, packed with the proof `ht : t ∈ unitInterval` |
| `⟨Int.fract x, ⋯⟩` | the same, with the proof hidden as `⋯` |
| `↑p`, `↑⟨t, ht⟩` | the probability seen as a real number again |
| `∫ (z : ℝ), f z ∂μ` | the expectation of `f z` when `z` is drawn from `μ` |
| `p • v` | scalar times value; for real numbers it is just `p * v` (R4) |
| `⌊x⌋`, `↑⌊x⌋` | the floor of `x`, an integer (`ℤ`), and that integer cast back to ℝ |
| `Int.fract x` | the fractional part `x - ⌊x⌋`, in `[0, 1)` |
| `IsProbabilityMeasure μ` | `μ` has total mass `1` |
| `Measure.map φ μ` | the pushforward: the law of `φ z` when `z` is drawn from `μ`. You type `μ.map φ` |
| `∫ (x : ℝ), s * x ∂SR (x / s)` | after R7 Lean may reuse a name for the integration variable: the inner `x` is bound by `∫`, the `x` in `SR (x / s)` is your `x` |

---

## Part 1 · `sr_is_probability`

Statement: `SR x` has total mass `1`, so it is a law.

**R1 · `unfold lerpCoin`** changes the **goal**: the defined name is replaced by its body. Here the body is
a `bernoulliMeasure`, which Lean prints with the notation `Ber(…)`. `unfold SR` and `unfold SRs` work the
same way. Placeholders: `(a b t : ℝ) (ht : t ∈ unitInterval)`.

| Before | After |
|---|---|
| `⊢ P (lerpCoin a b t ht)` | `⊢ P Ber(b, a, ⟨t, ht⟩)` |

**R2 · `infer_instance`** **closes** a goal that is a registered *instance*: a fact Mathlib proved once and
told Lean to find automatically. "Every `bernoulliMeasure` is a probability measure" is one. The search
looks at the goal as written and does not unfold your definitions, so on `IsProbabilityMeasure (SR x)` it
fails with "failed to synthesize": use R1 first. Placeholders: `(x y : ℝ) (p : unitInterval)`.

| Before | After |
|---|---|
| `⊢ IsProbabilityMeasure Ber(x, y, p)` | no goals |

---

## Part 2 · `sr_unbiased`

Statement: `∫ z, z ∂(SR x) = x`: on average, stochastic rounding returns `x` itself.

**R3 · `rw [integral_bernoulliMeasure]`** changes the **goal**. The lemma is
`integral_bernoulliMeasure x y p f : ∫ z, f z ∂Ber(x, y, p) = ↑p • f x + (1 - ↑p) • f y`: the expectation
over a two-point law is the weighted sum of the two values. It works for any integrand `f`: `z` in Part 2,
`(z - x) ^ 2` in Part 3. Placeholders: `(x y : ℝ) (p : unitInterval) (f : ℝ → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∫ (z : ℝ), f z ∂Ber(x, y, p))` | `⊢ P (↑p • f x + (1 - ↑p) • f y)` |

**R4 · `simp only [smul_eq_mul]`** changes the **goal**. The lemma is `smul_eq_mul : a • b = a * b`. While
rewriting, `simp only` also reduces `↑⟨t, ht⟩`, a number packed with its proof and unpacked again, to the
number `t`. Placeholders: `(t c d : ℝ) (ht : t ∈ unitInterval)`.

| Before | After |
|---|---|
| `⊢ P (↑⟨t, ht⟩ • c + (1 - ↑⟨t, ht⟩) • d)` | `⊢ P (t * c + (1 - t) * d)` |

**R5 · `rw [Int.fract]`** changes the **goal**: `Int.fract y` is defined as `y - ⌊y⌋`, and `rw` with the
definition's name replaces every `Int.fract y` by its body. Then `ring` can see that `Int.fract y` and
`⌊y⌋` are related. Placeholders: `(y : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (Int.fract y)` | `⊢ P (y - ↑⌊y⌋)` |

**W1: the mean of the random interpolation `lerpCoin a b t ht` is `a + t * (b - a)`** (R1, R3, R4, then
`ring`):

```lean-goal
⊢ ∫ (z : ℝ), z ∂lerpCoin a b t ht = a + t * (b - a)
⊢ ∫ (z : ℝ), z ∂Ber(b, a, ⟨t, ht⟩) = a + t * (b - a)
⊢ ↑⟨t, ht⟩ • b + (1 - ↑⟨t, ht⟩) • a = a + t * (b - a)
⊢ t * b + (1 - t) * a = a + t * (b - a)
```

**W3: floor plus fractional part** (R5, then `ring`):

```lean-goal
⊢ ↑⌊y⌋ + Int.fract y = y
⊢ ↑⌊y⌋ + (y - ↑⌊y⌋) = y
```

In `sr_unbiased` the two values are `⌊x⌋ + 1` and `⌊x⌋` and the probability is `Int.fract x`, so after R4
you need R5 before `ring`.

---

## Part 3 · `sr_variance`

Statement: `∫ z, (z - x) ^ 2 ∂(SR x) = Int.fract x * (1 - Int.fract x)` and that number is at most `1 / 4`.
Since the mean is `x` (Part 2), the left side is the variance. Split with `constructor` (TACTIC_STATES). The
first goal goes exactly like Part 2, with the integrand `(z - x) ^ 2` (W2).

**W2: the same chain with the integrand `(z - a) ^ 2`** (R1, R3, R4, then `ring`). The last state before `ring`:

```lean-goal
⊢ t * (b - a) ^ 2 + (1 - t) * (a - a) ^ 2 = t * (b - a) ^ 2
```

**R6 · `nlinarith [sq_nonneg e]`** **closes** a polynomial inequality. `nlinarith` adds and multiplies
hypotheses; `sq_nonneg e : 0 ≤ e ^ 2` hands it the square that the inequality really is. Below,
`t * (2 - t) ≤ 1` is `0 ≤ (t - 1) ^ 2` expanded. Plain `nlinarith`, without the hint, fails on the `≤ 1 / 4`
goal of Part 3. Placeholders: `(t : ℝ)`.

| Before | After |
|---|---|
| `⊢ t * (2 - t) ≤ 1` | no goals |

---

## Part 4 · `srs_unbiased`

Statement: for a grid step `s > 0`, `∫ z, z ∂(SRs s x) = x`, where `SRs s x` is the law of `s * z` with `z`
drawn from `SR (x / s)`: scale to grid units, round stochastically, scale back. Use `sr_unbiased`:
the mean of `s * z` is `s` times the mean of `z`, which is `x / s`.

**R7 · `rw [integral_map hφ hf]`** changes the **goal**. The lemma is
`integral_map : AEMeasurable φ μ → AEStronglyMeasurable f (Measure.map φ μ) → ∫ y, f y ∂(Measure.map φ μ) = ∫ z, f (φ z) ∂μ`:
averaging `f` over the law of `φ z` is averaging `f (φ z)` over the law of `z`. Pass the two measurability
facts as `(by fun_prop)` (R8). Lean picks a fresh name for the new integration variable, which may be a name
already in use (`x` here, `a` after R9). Placeholders: `(μ : Measure ℝ) (c : ℝ) (f : ℝ → ℝ) (hf : Measurable f)`.

| Before | After |
|---|---|
| `⊢ P (∫ (y : ℝ), f y ∂Measure.map (fun z => c * z) μ)` | `⊢ P (∫ (x : ℝ), f (c * x) ∂μ)` |

**R8 · `fun_prop`** **closes** a measurability goal for a function built from variables, constants, `+` and
`*`. "AE" means "almost everywhere": the property may fail on a set of probability zero. Placeholders:
`(μ ν : Measure ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ AEMeasurable (fun z => c * z) μ` | no goals |
| `⊢ AEStronglyMeasurable (fun y => y) ν` | no goals |

**R9 · `rw [integral_const_mul]`** changes the **goal**. The lemma is
`integral_const_mul r f : ∫ a, r * f a ∂μ = r * ∫ a, f a ∂μ`: a constant factor comes out of an expectation.
Placeholders: `(μ : Measure ℝ) (r : ℝ) (f : ℝ → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∫ (z : ℝ), r * f z ∂μ)` | `⊢ P (r * ∫ (a : ℝ), f a ∂μ)` |

**R10 · `rw [hF a]`** changes the **goal**. `hF : ∀ y, F y = y` holds for every `y`; giving the argument `a`
picks the instance to rewrite with. A theorem such as `sr_unbiased` rewrites the same way (`rw [sr_unbiased]`
finds the argument by itself when only one integral is left). Placeholders: `(F : ℝ → ℝ) (a c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (c * F a)` | `⊢ P (c * a)` |

**R11 · `exact mul_div_cancel₀ a hb.ne'`** **closes** `b * (a / b) = a`. The lemma is
`mul_div_cancel₀ a : b ≠ 0 → b * (a / b) = a`, and `.ne'` turns `hb : 0 < b` into `b ≠ 0`. Lean defines
`a / 0 = 0`, so the equation is false for `b = 0` and the hypothesis is needed. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `hb : 0 < b ⊢ b * (a / b) = a` | no goals |

**W4: scaling the coin by 3 scales its mean by 3** (R7 with R8 twice, R9, then R10 with W1's
`lerpCoin_mean`, which closes the goal):

```lean-goal
⊢ ∫ (z : ℝ), z ∂Measure.map (fun z => 3 * z) (lerpCoin a b t ht) = 3 * (a + t * (b - a))
⊢ ∫ (x : ℝ), 3 * x ∂lerpCoin a b t ht = 3 * (a + t * (b - a))
⊢ 3 * ∫ (a : ℝ), a ∂lerpCoin a b t ht = 3 * (a + t * (b - a))
```

The last line reuses `a` as the integration variable: `∫ (a : ℝ), a ∂…` is the mean, and the `a` in
`lerpCoin a b t ht` is still the coin's lower value.

---

## Traps

- `infer_instance` on `IsProbabilityMeasure (SR x)` fails with "failed to synthesize": instance search does
  not unfold `SR`. `unfold SR` first (R1, R2).
- `rw [Int.fract]` right after R3 fails with "Failed to rewrite using equation theorems for `Int.fract`".
  The probability `⟨Int.fract x, ⋯⟩` carries a proof `⋯` about `Int.fract x`, so `rw` cannot change the
  number without breaking the proof. Run `simp only [smul_eq_mul]` (R4) first; it unpacks the number.
- `ring` treats `Int.fract x` and `↑⌊x⌋` as unrelated unknowns, so it fails until R5 has written
  `Int.fract x` as `x - ↑⌊x⌋`.
- `nlinarith` alone fails on `Int.fract x * (1 - Int.fract x) ≤ 1 / 4`. Give it the square:
  `nlinarith [sq_nonneg (Int.fract x - 1 / 2)]` (R6).
- After R7 the goal can read `∫ (x : ℝ), s * x ∂SR (x / s)`: the bound `x` is a new variable, not your `x`.
  `rw [integral_const_mul]` and `rw [sr_unbiased]` do the right thing anyway.
- `s * (x / s) = x` needs `s ≠ 0` (Lean's `x / 0 = 0`): pass `hs.ne'` (R11). `ring` cannot use `hs`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| expose `SR` / `SRs` | `unfold SR` / `unfold SRs` | R1 |
| `IsProbabilityMeasure Ber(…)` | `infer_instance` | R2 |
| `∫ z, f z ∂Ber(x, y, p)` → weighted sum | `rw [integral_bernoulliMeasure]` | R3 |
| `•` → `*`, `↑⟨t, ht⟩` → `t` | `simp only [smul_eq_mul]` | R4 |
| `Int.fract y` → `y - ↑⌊y⌋` | `rw [Int.fract]` | R5 |
| split `A ∧ B` | `constructor` | TACTIC_STATES |
| ring identity | `ring` | TACTIC_STATES |
| `t * (1 - t) ≤ 1 / 4` | `nlinarith [sq_nonneg (t - 1 / 2)]` | R6 |
| `∫ y, f y ∂(Measure.map φ μ)` → `∫ z, f (φ z) ∂μ` | `rw [integral_map (by fun_prop) (by fun_prop)]` | R7, R8 |
| measurability side goal | `fun_prop` | R8 |
| constant out of `∫` | `rw [integral_const_mul]` | R9 |
| use an earlier theorem | `rw [sr_unbiased]` | R10 |
| `b * (a / b) = a` from `hb : 0 < b` | `exact mul_div_cancel₀ a hb.ne'` | R11 |
