# M273 · LayerNorm: shift and scale invariance, zero mean, unit variance: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `funext` (E022) and `have` (E021).
`field_simp` (R4) and `positivity` (R16) come from E045 and E037 and are explained again here. E151
introduced `unfold` and `Finset.sum_div`; M263 showed the leftover `(fun i => …) j` that `unfold`
leaves and how `simp` counts a constant sum. This problem reuses them. **New here:** the mean and variance of a vector as Finset
sums, LayerNorm `layerNorm eps x i = (x i - mean x) / √(var x + eps)`, and the lemmas that move a shift
or a common factor through a sum (`Finset.sum_add_distrib`, `Finset.mul_sum`, `Finset.sum_sub_distrib`)
and through a square root (`Real.sqrt_mul`, `Real.sqrt_sq`, `Real.sq_sqrt`).

Why it matters: a transformer applies LayerNorm to every token vector. Parts 1 and 2 say its output
does not depend on the offset of the input, nor (at `eps = 0`) on its scale. Parts 3 and 4 say the
output is standardised: mean 0, and variance 1 when `eps = 0` and the input is not constant. With
`eps > 0` the output is `a * (x i - mean x) / √(a ^ 2 * var x + eps)`, which in general changes with
`a` (it does not when `a = 1` or `x` is constant); that is why Part 2 fixes `eps = 0`. A transformer's
LayerNorm then applies a learned gain `γ` and bias `β` entrywise, `γ i * layerNorm eps x i + β i`;
they are left out here, and Parts 1 and 2 still hold with them, since they act on the output.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `simp only` or `exact`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the proof
state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- "no goals" means the tactic closed the goal.
- Placeholders are written as Lean binders. `Fin (m + 1)` with vectors `y f : Fin (m + 1) → ℝ` stands
  for the exercise's `Fin (n + 1)` and `x`; a sum `∑ j` runs over all of its indices.
- The guide's `half y = (∑ j, y j) / 2` (half the total) plays the role of `mean` and `var`: a number
  computed from a vector, which you `unfold` (R1) and fold back (R20). The guide's
  `dev y = fun i => y i - half y` plays the role of `layerNorm`: a vector computed from a vector, whose
  body mentions the other definition (R6).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin (n + 1) → ℝ` | a real vector with indices `0, …, n`: at least one entry, so `n + 1 ≠ 0` |
| `∑ i, x i` | the sum of `x i` over every index `i`; after a rewrite Lean may rename it `∑ x_1, x x_1` |
| `↑n + 1` | the natural number `n` cast to ℝ, plus one: the number of entries |
| `mean fun i => x i + c` | `mean` of the shifted vector; Lean drops the brackets around a final `fun` argument |
| `(fun i => x i + c) i` | `x i + c`, not yet simplified; `simp only` applies it (R5, R9) |
| `√t` | `Real.sqrt t`, a real number; Lean defines `√t = 0` for `t < 0` |
| `√t ^ 2` | `(√t) ^ 2`, which is `t` only when `0 ≤ t` (R18) |
| `a / b / c` | `(a / b) / c`; `/` groups to the left |
| `a / b` | real division; Lean defines `a / 0 = 0`, so `div_self` asks for `a ≠ 0` (R21) |

---

## Part 1 · `layerNorm_add_const`

Statement: for every `eps` and `c`, `layerNorm eps (fun i => x i + c) = layerNorm eps x`. Adding the
same number to every entry moves the mean by `c` and leaves every `x i - mean x`, and so the variance,
unchanged. Prove those two facts about `mean` and `var` first (`have`), then compare one index.

**R1 · `unfold half`** changes the **goal**: the defined name is replaced by its body. The argument
`fun j => f j + c` is put in for `y` and stays unapplied: `(fun j => f j + c) j` means `f j + c`.
Placeholders: `{m : ℕ} (f : Fin (m + 1) → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (half fun j => f j + c)` | `⊢ P ((∑ j, (fun j => f j + c) j) / 2)` |

**R2 · `rw [Finset.sum_add_distrib]`** changes the **goal**. The lemma is
`∑ i ∈ s, (f i + g i) = ∑ i ∈ s, f i + ∑ i ∈ s, g i`. It matches the unapplied `(fun j => f j + c) j`
as it stands. Placeholders: `{m : ℕ} (f : Fin (m + 1) → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ j, (fun j => f j + c) j)` | `⊢ P (∑ x, f x + ∑ x, c)` |

**R3 · `simp`** changes the **goal**: a sum of a constant becomes count times constant
(`Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`, then `•` → `*` and the cast). The count
comes first. Placeholders: `{m : ℕ} (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ _j, c)` | `⊢ P ((↑m + 1) * c)` |

**R4 · `field_simp`** changes or **closes** the **goal**: it multiplies out every denominator it can
show is nonzero (it proves `↑m + 1 ≠ 0` by itself), then tidies both sides. When they agree it closes
the goal (W1); otherwise it leaves an equation without fractions, which `ring` finishes.
Placeholders: `{m : ℕ} (S : ℝ)`.

| Before | After |
|---|---|
| `⊢ S - (↑m + 1) * (S / (↑m + 1)) = 0` | `⊢ S * (1 - 1) = 0` |

**R5 · `simp only [add_sub_add_right_eq_sub]`** changes the **goal**. The lemma is
`a + c - (b + c) = a - b`. `simp only` applies the leftover `(fun j => …) i` first, so the shifted
entry is matched, and it works under `∑` too. If both sides become equal it closes the goal.
Placeholders: `{m : ℕ} (f : Fin (m + 1) → ℝ) (b c : ℝ) (i : Fin (m + 1))`.

| Before | After |
|---|---|
| `⊢ P ((fun j => f j + c) i - (b + c))` | `⊢ P (f i - b)` |

**R6 · `unfold dev`** changes the **goal**: a vector-valued name is replaced by its body at index `i`.
The other definition inside the body (`half`) stays folded, so a fact `hm : half … = …` can rewrite it
next. Placeholders: `{m : ℕ} (f : Fin (m + 1) → ℝ) (c : ℝ) (i : Fin (m + 1))`.

| Before | After |
|---|---|
| `⊢ P (dev (fun j => f j + c) i)` | `⊢ P ((fun j => f j + c) i - half fun j => f j + c)` |

**W1: a shift by 2 moves `half` by `m + 1`** (R1, R2, R3, then R4 closes the goal):

```lean-goal
⊢ (half fun j => y j + 2) = half y + (↑m + 1)
⊢ (∑ j, (fun j => y j + 2) j) / 2 = (∑ j, y j) / 2 + (↑m + 1)
⊢ (∑ x, y x + ∑ x, 2) / 2 = (∑ j, y j) / 2 + (↑m + 1)
⊢ (∑ x, y x + (↑m + 1) * 2) / 2 = (∑ x, y x) / 2 + (↑m + 1)
```

---

## Part 2 · `layerNorm_mul_pos`

Statement: for `a > 0`, `layerNorm 0 (fun i => a * x i) = layerNorm 0 x`. Scaling multiplies the mean
by `a` and the variance by `a ^ 2`; then `√(a ^ 2 * var x) = a * √(var x)` because `a ≥ 0`, and `a`
cancels. As in Part 1, prove the `mean` and `var` facts first.

**R7 · `rw [← Finset.mul_sum]`** changes the **goal**. The lemma is
`Finset.mul_sum : a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i`, used right to left: a common factor comes out
of the sum. It matches `(fun j => a * f j) i` as it stands. Placeholders:
`{m : ℕ} (f : Fin (m + 1) → ℝ) (a : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, (fun j => a * f j) i)` | `⊢ P (a * ∑ i, f i)` |

**R8 · `rw [mul_div_assoc]`** changes the **goal**: `a * b / c = a * (b / c)`. When the two sides
become the same, `rw` closes the goal by itself. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a * b / c)` | `⊢ P (a * (b / c))` |

**R9 · `simp only [← mul_sub, mul_pow]`** changes the **goal**. `mul_sub : a * (b - c) = a * b - a * c`,
used right to left, factors `a` out of a difference; `mul_pow : (a * b) ^ n = a ^ n * b ^ n` splits the
square. `simp only` works under `∑`, where `rw [← mul_sub]` fails ("Did not find an occurrence of the
pattern"). Placeholders: `{m : ℕ} (f : Fin (m + 1) → ℝ) (a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, ((fun j => a * f j) i - a * b) ^ 2)` | `⊢ P (∑ x, a ^ 2 * (f x - b) ^ 2)` |

**R10 · `rw [Real.sqrt_mul hx]`** changes the **goal**. The lemma is `0 ≤ x → ∀ y, √(x * y) = √x * √y`;
only the left factor needs `0 ≤`. For `x = a ^ 2`, pass `(sq_nonneg a)`. Placeholders:
`(x y : ℝ) (hx : 0 ≤ x)`.

| Before | After |
|---|---|
| `⊢ P √(x * y)` | `⊢ P (√x * √y)` |

**R11 · `rw [Real.sqrt_sq ha]`** changes the **goal**. The lemma is `0 ≤ a → √(a ^ 2) = a`. From
`ha : 0 < a`, write `ha.le` for `0 ≤ a`. Placeholders: `(a : ℝ) (ha : 0 ≤ a)`.

| Before | After |
|---|---|
| `⊢ P √(a ^ 2)` | `⊢ P a` |

**R12 · `rw [mul_div_mul_left b c ha]`** changes the **goal**. The lemma is
`a ≠ 0 → a * b / (a * c) = b / c`. From `ha : 0 < a`, write `ha.ne'` for `a ≠ 0`, and
`mul_div_mul_left _ _ ha.ne'` lets Lean find `b` and `c`. Placeholders: `(a b c : ℝ) (ha : a ≠ 0)`.

| Before | After |
|---|---|
| `⊢ P (a * b / (a * c))` | `⊢ P (b / c)` |

**W2: a scale by 3 scales `half` by 3** (R1, R7, then R8, which closes the goal):

```lean-goal
⊢ (half fun j => 3 * y j) = 3 * half y
⊢ (∑ j, (fun j => 3 * y j) j) / 2 = 3 * ((∑ j, y j) / 2)
⊢ (3 * ∑ i, y i) / 2 = 3 * ((∑ j, y j) / 2)
```

**W3: a factor 2 cancels through a square root** (R10, R11 with `(by norm_num)`, R9, then R12, which
closes the goal):

```lean-goal
⊢ (2 * u - 2 * v) / √(2 ^ 2 * s) = (u - v) / √s
⊢ (2 * u - 2 * v) / (√(2 ^ 2) * √s) = (u - v) / √s
⊢ (2 * u - 2 * v) / (2 * √s) = (u - v) / √s
⊢ 2 * (u - v) / (2 * √s) = (u - v) / √s
```

---

## Part 3 · `mean_layerNorm`

Statement: `mean (layerNorm eps x) = 0` for every `eps`. Every output entry is `(x i - mean x) / s`
with the same `s = √(var x + eps)`, and the centred entries `x i - mean x` sum to `0`. Prove that sum
fact first.

**R13 · `rw [Finset.sum_sub_distrib]`** changes the **goal**. The lemma is
`∑ i ∈ s, (f i - g i) = ∑ i ∈ s, f i - ∑ i ∈ s, g i`. Then R3 counts the constant sum `∑ x, c`.
Placeholders: `{m : ℕ} (f : Fin (m + 1) → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, (f i - c))` | `⊢ P (∑ x, f x - ∑ x, c)` |

**R14 · `rw [← Finset.sum_div]`** changes the **goal**. The lemma is
`(∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a`, used right to left: a common divisor comes out of the sum.
Placeholders: `{m : ℕ} (f : Fin (m + 1) → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i / c)` | `⊢ P ((∑ i, f i) / c)` |

**R15 · `rw [zero_div, zero_div]`** changes the **goal**: `zero_div a : 0 / a = 0`. In `0 / 3 / 2`,
that is `(0 / 3) / 2`, only `0 / 3` matches at first. One `rw [zero_div]` turns it into `0`, giving
`0 / 2`, but a `rw` never looks again at what its own rewrite produced, so a second `zero_div` is
needed. (A `rw` also fixes `a` at its first match and rewrites only copies of that: that is why
`rw [add_zero]` leaves a second, different `+ 0` in Part 2.) Placeholders: none beyond `P`.

| Before | After |
|---|---|
| `⊢ P (0 / 3 / 2)` | `⊢ P 0` |

**W4: a zero sum divided twice** (R14, then `rw [hs]` and R15; `rw` closes `0 = 0`):

```lean-goal
⊢ (∑ j, f j / 2) / 3 = 0
⊢ (∑ i, f i) / 2 / 3 = 0
```

---

## Part 4 · `var_layerNorm`

Statement: if `var x ≠ 0`, then `var (layerNorm 0 x) = 1`. Use Part 3: the output's mean is `0`, so
its variance is the mean of `((x i - mean x) / √(var x)) ^ 2`, which is `var x / var x`. Two facts
come first: `0 ≤ var x` (so `√(var x) ^ 2 = var x`) and `mean_layerNorm x 0`.

**R16 · `positivity`** **closes** `0 ≤ e` when `e` is built from nonnegative pieces: squares, sums of
nonnegatives, `↑m + 1`. It does not unfold definitions: on `0 ≤ var x` it fails ("failed to prove
nonnegativity") until you `unfold var`. Placeholders: `{m : ℕ} (f : Fin (m + 1) → ℝ) (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 ≤ (∑ j, (f j - c) ^ 2) / (↑m + 1)` | no goals |

**R17 · `simp only [sub_zero, add_zero, div_pow]`** changes the **goal**: `a - 0 = a`, `a + 0 = a` and
`(a / b) ^ n = a ^ n / b ^ n`, under `∑` too. Placeholders: `{m : ℕ} (f : Fin (m + 1) → ℝ) (c s : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ j, ((f j - c) / √(s + 0) - 0) ^ 2)` | `⊢ P (∑ x, (f x - c) ^ 2 / √s ^ 2)` |

**R18 · `rw [Real.sq_sqrt hs]`** changes the **goal**. The lemma is `0 ≤ a → √a ^ 2 = a`. Lean's
`√s` is `0` for negative `s`, so `hs` is needed. Placeholders: `(s : ℝ) (hs : 0 ≤ s)`.

| Before | After |
|---|---|
| `⊢ P (√s ^ 2)` | `⊢ P s` |

**R19 · `rw [div_right_comm]`** changes the **goal**: `a / b / c = a / c / b`, swapping the two
divisors. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a / b / c)` | `⊢ P (a / c / b)` |

**R20 · `rw [← half]`** changes the **goal**: a copy of a definition's body is folded back into its
name. `rw [half]` would use the equation `half y = (∑ j, y j) / 2` left to right; `←` uses it right to
left. In the exercise, `rw [← var]` turns `(∑ i, (x i - mean x) ^ 2) / (↑n + 1)` back into `var x`.
Placeholders: `{m : ℕ} (y : Fin (m + 1) → ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((∑ j, y j) / 2)` | `⊢ P (half y)` |

**R21 · `rw [div_self h]`** changes the **goal**: `div_self : a ≠ 0 → a / a = 1`. `rw` needs `a / a`
written out: in Part 4, `(∑ i, (x i - mean x) ^ 2) / (↑n + 1) / var x` unfolds to `var x / var x` but
is not found ("Did not find an occurrence of the pattern"), so fold first (R20). If the goal becomes
`1 = 1`, `rw` closes it. Placeholders: `(a : ℝ) (h : a ≠ 0)`.

| Before | After |
|---|---|
| `⊢ P (a / a)` | `⊢ P 1` |

**W5: divide by `√s`, where `s` is half a sum of squares, then take half the sum of squares again**
(R17, R18, R14, R19, R20, then R21; `rw` closes `1 = 1`):

```lean-goal
⊢ (∑ j, (f j / √((half fun j => f j ^ 2) + 0) - 0) ^ 2) / 2 = 1
⊢ (∑ x, f x ^ 2 / √(half fun j => f j ^ 2) ^ 2) / 2 = 1
⊢ (∑ x, f x ^ 2 / half fun j => f j ^ 2) / 2 = 1
⊢ ((∑ i, f i ^ 2) / half fun j => f j ^ 2) / 2 = 1
⊢ ((∑ i, f i ^ 2) / 2 / half fun j => f j ^ 2) = 1
⊢ ((half fun i => f i ^ 2) / half fun j => f j ^ 2) = 1
```

---

## Traps

- Scale invariance holds only at `eps = 0`. With `eps > 0` the root is `√(a ^ 2 * var x + eps)`, which
  is not `a * √(var x + eps)`, so the spec fixes `eps = 0` in Part 2 and Part 4.
- `rw [← mul_sub]` cannot rewrite under the binder `∑ i` ("Did not find an occurrence of the pattern
  `?a * ?b - ?a * ?c`"). Use `simp only [← mul_sub, mul_pow]` (R9).
- `rw [add_zero]` removes only the first `+ 0` it matches. After `rw [hm, hv]` in Part 2 there are two
  different ones, `a ^ 2 * var x + 0` and `var x + 0`; the second is left, and the proof ends at
  `(x i - mean x) / √(var x) = (x i - mean x) / √(var x + 0)`, which `rw` cannot close. Use
  `simp only [add_zero]`, or `rw [add_zero, add_zero]` (R15).
- In Part 3, `field_simp` does not close the sum fact: it stops at `(∑ x_1, x x_1) * (1 - 1) = 0`.
  Finish with `ring` (R4).
- `unfold mean` on `mean (layerNorm eps x)` unfolds only the outer `mean`; the inner one is hidden
  inside `layerNorm`. Unfold `layerNorm` afterwards (R6), and the inner `mean x` is still folded.
- `positivity` does not unfold `var`: `unfold var` first (R16).
- `Real.sqrt_sq`, `Real.sq_sqrt`, `mul_div_mul_left` and `div_self` need `0 ≤`, `0 ≤`, `≠ 0` and
  `≠ 0` facts, because Lean's `√t = 0` for `t < 0` and `a / 0 = 0` make them false otherwise. From
  `ha : 0 < a`, `ha.le` and `ha.ne'` give the first and the second kind.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| function equality → one index | `funext i` | TACTIC_STATES |
| expose a definition | `unfold mean` / `unfold var` / `unfold layerNorm` | R1, R6 |
| `∑ (f i + g i)` → `∑ f i + ∑ g i` | `rw [Finset.sum_add_distrib]` | R2 |
| `∑ (f i - g i)` → `∑ f i - ∑ g i` | `rw [Finset.sum_sub_distrib]` | R13 |
| `∑ _j : Fin (m + 1), c` → `(↑m + 1) * c` | `simp` | R3 |
| clear `/ (↑m + 1)` | `field_simp`, then `ring` if a goal is left | R4 |
| `a + c - (b + c)` → `a - b` | `simp only [add_sub_add_right_eq_sub]` | R5 |
| `∑ i, a * f i` → `a * ∑ i, f i` | `rw [← Finset.mul_sum]` | R7 |
| `a * b / c` → `a * (b / c)` | `rw [mul_div_assoc]` | R8 |
| `a * u - a * v` → `a * (u - v)`, under `∑` | `simp only [← mul_sub, mul_pow]` | R9 |
| drop every `+ 0` | `simp only [add_zero]` (`rw [add_zero]` drops only the first) | R15, R17 |
| `√(a ^ 2 * v)` → `a * √v` | `rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]` | R10, R11 |
| `a * b / (a * c)` → `b / c` | `rw [mul_div_mul_left _ _ ha.ne']` | R12 |
| `∑ i, f i / c` → `(∑ i, f i) / c` | `rw [← Finset.sum_div]` | R14 |
| `0 / a` → `0`, twice | `rw [zero_div, zero_div]` | R15 |
| `0 ≤ var x` | `unfold var`, then `positivity` | R1, R16 |
| drop `- 0`, `+ 0`; split `(a / b) ^ 2` | `simp only [sub_zero, add_zero, div_pow]` | R17 |
| `√s ^ 2` → `s` | `rw [Real.sq_sqrt hs]` | R18 |
| `a / b / c` → `a / c / b` | `rw [div_right_comm]` | R19 |
| fold a body back into its name | `rw [← var]` | R20 |
| `a / a` → `1` | `rw [div_self h]` | R21 |
| use an earlier theorem | `have hm := mean_layerNorm x 0` | TACTIC_STATES |
