# M286 · The Kelly criterion for a two-outcome bet: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033) and
[M098](../../06_probability_and_statistics/M098_maximum_likelihood_for_a_coin/problem.lean): Gibbs'
inequality for a coin, by bounding two weighted logs with `log x ≤ x - 1`. This exercise uses the
same idea; what is new is the betting model, the Kelly formula, and the no-edge case.

**New here:** `Real.log` and its bounds `log x ≤ x - 1` (strict when `x ≠ 1`), `field_simp` for
clearing denominators, `positivity`, proving a `≠`, reusing an earlier theorem of the same file, and
`linarith` versus `nlinarith`. Finance notions:

- **Proportional betting.** Each round the bettor stakes the fraction `f` of current wealth, with
  `0 ≤ f < 1`. Wealth is multiplied by `1 + b * f` on a win and by `1 - f` on a loss, so it is
  never wiped out.
- **Net odds `b`.** A stake of 1 returns `1 + b` on a win (the stake plus the profit `b`) and 0 on
  a loss. The win probability is `p`, with `0 < p < 1`.
- **Log growth.** After `n` independent rounds wealth is the start value times `n` random factors.
  Its log is a sum, so by the law of large numbers `log(wealth) / n` tends to the expected log of
  one factor, `growth p b f`. Maximising `growth` maximises the long-run growth rate. (The exercise
  takes `growth` as the objective; the limit is not proved here.)
- **Edge.** The expected net gain per unit staked is `p * b - (1 - p)`. The bet has an edge when it
  is positive: `1 - p < p * b`.
- **Kelly fraction.** `f* = p - (1 - p) / b`: "edge divided by odds". At `f*` both wealth factors
  are simple: `1 + b * f* = p * (1 + b)` and `1 - f* = (1 - p) * (1 + b) / b`.
- **No edge, no bet.** If `p * b ≤ 1 - p`, every stake has `growth ≤ 0 = growth p b 0`.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`.
- `G : Prop` is any goal, and a hypothesis `k : … → G` is only there to finish the example: the
  entry is about what enters the context.
- Placeholders are written as Lean binders: `(x y : ℝ)` are any real numbers.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `growth p b f` | the expected log growth `p * Real.log (1 + b * f) + (1 - p) * Real.log (1 - f)` |
| `kellyFrac p b` | the Kelly fraction `f* = p - (1 - p) / b` |
| `Real.log x` | the natural log. Mathlib defines it for every real (`Real.log 0 = 0`), so its lemmas ask for `0 < x` |
| `a ≠ b` | `a = b → False` (R8) |
| `⊢ False` | the goal after `intro h` on a `≠`: derive a contradiction |
| `hx.ne`, `hx.ne'` | from `hx : 0 < x`: the facts `0 ≠ x` and `x ≠ 0` (R10) |
| `(1 - p)⁻¹` | `1 / (1 - p)`. When `field_simp` lacks the `≠ 0` fact it leaves `… / (1 - p)` in the goal, and the `ring` that follows fails with `(1 - p)⁻¹` in its message (W2) |
| `case left`, `case right` | the two halves after `constructor` on `A ∧ B` |

---

## Part 1 · `kelly_frac_mem`

Statement: with an edge, `0 < kellyFrac p b ∧ kellyFrac p b < 1`: the Kelly fraction is a real stake,
between nothing and everything.

**R1 · `rw [div_lt_iff₀ hc]`** changes the **goal**. The lemma is
`div_lt_iff₀ : 0 < c → (a / c < b ↔ a < b * c)`: a positive divisor moves to the other side as a
factor. Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ a / c < b` | `⊢ a < b * c` |

**R2 · `div_pos`** changes the **context** (with `have`). The lemma is
`div_pos : 0 < a → 0 < b → 0 < a / b`. Placeholders: `(a c : ℝ) (ha : 0 < a) (hc : 0 < c)`. Write the
type in the `have`: `have h : 0 < a / c := div_pos ha hc`.

| Before | After |
|---|---|
| `⊢ 0 < a / c` | `h : 0 < a / c ⊢ 0 < a / c` |

**R3 · `unfold d`** changes the **goal**: the defined name `d` is replaced by its body. Here `d` is the
guide's `stretch a c := a + (1 - a) / c`. Placeholders: `(a c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (stretch a c)` | `⊢ P (a + (1 - a) / c)` |

**R4 · `linarith`** **closes** a goal that follows from the hypotheses by adding them up with
nonnegative constant factors. It reads `<`, `≤`, `=` and `¬`, and treats `c / 2` as `(1/2) * c`.
Placeholders: `(x y c : ℝ)`.

| Closes |
|---|
| `h1 : x < y, h2 : c / 2 ≤ x ⊢ c / 2 < y` |

---

## Part 2 · `kelly_optimal`

Statement: with an edge, every stake `f ∈ [0, 1)` other than `f*` grows strictly slower:
`growth p b f < growth p b (kellyFrac p b)`. The proof is Gibbs' inequality, with
`A = 1 + b * f`, `B = 1 - f` and `A*`, `B*` the same at `f*`:

$$\text{growth}(f) - \text{growth}(f^*) = p \log\tfrac{A}{A^*} + (1-p)\log\tfrac{B}{B^*}
\le p\left(\tfrac{A}{A^*} - 1\right) + (1-p)\left(\tfrac{B}{B^*} - 1\right) = 0,$$

and the last step is exactly `A + b * B = 1 + b` once `A* = p (1 + b)` and `B* = (1 - p)(1 + b) / b`.
The inequality is strict because `B / B* ≠ 1` when `f ≠ f*`.

### Using an earlier theorem

**R5 · `obtain ⟨h1, h2⟩ := thm args`** changes the **context**. A theorem proved earlier in the file
can be used like a hypothesis: give it its arguments, and `obtain` splits its `∧` conclusion into two
named facts. For one half only, write `(thm args).1` (or `.2`). Placeholders: the guide's
`both_pos (x : ℝ) (hx : 1 < x) : 0 < x - 1 ∧ 0 < x`.

| Before | After |
|---|---|
| `⊢ G` | `h1 : 0 < x - 1, h2 : 0 < x ⊢ G` |

### Clearing denominators, positivity

**R6 · `field_simp`** changes the **goal**: it multiplies out the denominators, using the `≠ 0` and
`0 <` facts it finds in the context, and usually leaves a polynomial identity for `ring`.
Placeholders: `(x c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `⊢ 1 + c * (x - 1 / c) = c * x` | `⊢ 1 + (c * x - 1) = c * x` |

**W1: unfold, clear, `ring`.** With `hc : 0 < c`, R3 then R6 then `ring`:

```lean-goal
⊢ c * stretch a c - a * c = 1 - a
⊢ c * (a + (1 - a) / c) - a * c = 1 - a
⊢ c * a + (1 - a) - c * a = 1 - a
```

This is the shape of the Kelly identities `h1` and `h2`.

**W2: `field_simp` needs every denominator's fact.** With `hc : 0 < c` and `ha1 : a < 1` but no
`0 < 1 - a`, `field_simp` clears `c` and leaves the `1 - a`; after
`have ha : 0 < 1 - a := by linarith`, a second `field_simp` closes the goal:

```lean-goal
⊢ (1 - a) * (y / ((1 - a) * c)) + y = y * (1 + c) / c
⊢ y * ((1 - a) / (1 - a) + c) = y * (1 + c)
```

In the exercise this is why `hq : 0 < 1 - p` comes first: without it `field_simp` leaves
`(1 - p)` in a denominator and `ring` fails.

**R7 · `positivity`** **closes** a goal `0 < e` or `0 ≤ e` when `e` is built with `+`, `*`, `/` from
pieces it knows are positive. For a variable it looks for a hypothesis `0 < v` or `0 ≤ v`; a named
quantity such as `kellyFrac p b` counts as a variable. Placeholders: `(u v : ℝ)`.

| Closes |
|---|
| `hu : 0 ≤ u, hv : 0 < v ⊢ 0 < v + u * v` |

### Proving `≠`

**R8 · `intro h`, then `apply hv`** change the **context and goal**. `a ≠ b` is `a = b → False`, so
`intro h` adds `h : a = b` and leaves `False`. If `hv : v ≠ 0` is in context, `apply hv` turns `False`
into `v = 0`. Placeholders: `(u v : ℝ) (hv : v ≠ 0)`.

| Before | After `intro h` | After `apply hv` |
|---|---|---|
| `⊢ u ≠ 1` | `h : u = 1 ⊢ False` | `h : u = 1 ⊢ v = 0` |

**R9 · `rw [div_eq_one_iff_eq hy] at h`** changes the **context**. The lemma is
`div_eq_one_iff_eq : b ≠ 0 → (a / b = 1 ↔ a = b)`. Placeholders: `(x y : ℝ) (hy : y ≠ 0)`.

| Before | After |
|---|---|
| `h : x / y = 1 ⊢ x = y` | `h : x = y ⊢ x = y` |

**R10 · `.ne` and `.ne'`** change the **context**. From `hx : 0 < x`, `hx.ne : 0 ≠ x` and
`hx.ne' : x ≠ 0`. Lemmas such as R9 and R13 want `x ≠ 0`, so you pass `hB'.ne'`. Placeholders:
`(x : ℝ) (hx : 0 < x)`.

| Before | After `have h1 := hx.ne` and `have h2 := hx.ne'` |
|---|---|
| `⊢ G` | `h1 : 0 ≠ x, h2 : x ≠ 0 ⊢ G` |

### The log bounds

**R11 · `Real.log_le_sub_one_of_pos`** changes the **context** (with `have`). The lemma is
`0 < x → Real.log x ≤ x - 1`: the log lies below its tangent line at 1. Placeholders: `(x : ℝ) (hx : 0 < x)`.

| Before | After `have g := Real.log_le_sub_one_of_pos hx` |
|---|---|
| `⊢ G` | `g : Real.log x ≤ x - 1 ⊢ G` |

**R12 · `Real.log_lt_sub_one_of_pos`** changes the **context**. The lemma is
`0 < x → x ≠ 1 → Real.log x < x - 1`: equality holds only at `x = 1`. Placeholders:
`(x : ℝ) (hx : 0 < x) (hx1 : x ≠ 1)`.

| Before | After `have g := Real.log_lt_sub_one_of_pos hx hx1` |
|---|---|
| `⊢ G` | `g : Real.log x < x - 1 ⊢ G` |

**R13 · `rw [Real.log_div hx hy] at g`** changes the **context**. The lemma is
`Real.log_div : x ≠ 0 → y ≠ 0 → Real.log (x / y) = Real.log x - Real.log y`, and `at g` rewrites the
hypothesis `g` instead of the goal. Placeholders: `(x y c : ℝ) (hx : x ≠ 0) (hy : y ≠ 0)`.

| Before | After |
|---|---|
| `g : Real.log (x / y) ≤ c ⊢ Real.log x - Real.log y ≤ c` | `g : Real.log x - Real.log y ≤ c ⊢ Real.log x - Real.log y ≤ c` |

**W3: a weighted log-ratio bound** (R2, R11, R13, then R14 below), with `hx : 0 < x`, `hy : 0 < y`,
`hw : 0 ≤ w`:

| Step | State |
|---|---|
| `have g := Real.log_le_sub_one_of_pos (div_pos hx hy)` | `g : Real.log (x / y) ≤ x / y - 1 ⊢ w * (Real.log x - Real.log y) ≤ w * (x / y - 1)` |
| `rw [Real.log_div hx.ne' hy.ne'] at g` | `g : Real.log x - Real.log y ≤ x / y - 1 ⊢ w * (Real.log x - Real.log y) ≤ w * (x / y - 1)` |
| `exact mul_le_mul_of_nonneg_left g hw` | closed |

**W4: the strict version needs the ratio `≠ 1`** (R8, R9, R10 for `hne`, then R12, R13), with
`hxy : x ≠ y`:

| Step | State |
|---|---|
| `have hne : x / y ≠ 1 := by intro h; rw [div_eq_one_iff_eq hy.ne'] at h; apply hxy; exact h` | `hne : x / y ≠ 1 ⊢ Real.log x - Real.log y < x / y - 1` |
| `have g := Real.log_lt_sub_one_of_pos (div_pos hx hy) hne` | `g : Real.log (x / y) < x / y - 1 ⊢ Real.log x - Real.log y < x / y - 1` |
| `rw [Real.log_div hx.ne' hy.ne'] at g` | `g : Real.log x - Real.log y < x / y - 1 ⊢ Real.log x - Real.log y < x / y - 1` |

### Weighting and finishing

**R14 · `mul_le_mul_of_nonneg_left`** changes the **context** (with `have`), or is passed to
`linarith`. The lemma is `b ≤ c → 0 ≤ a → a * b ≤ a * c`: multiply a bound by a nonnegative weight.
Placeholders: `(u v a : ℝ) (h : u ≤ v) (ha : 0 ≤ a)`.

| Before | After `have g := mul_le_mul_of_nonneg_left h ha` |
|---|---|
| `⊢ G` | `g : a * u ≤ a * v ⊢ G` |

**R15 · `mul_lt_mul_of_pos_left`** is the strict version: `b < c → 0 < a → a * b < a * c`.
Placeholders: `(u v a : ℝ) (h : u < v) (ha : 0 < a)`.

| Before | After `have g := mul_lt_mul_of_pos_left h ha` |
|---|---|
| `⊢ G` | `g : a * u < a * v ⊢ G` |

**R16 · `linarith [t₁, t₂]`** **closes** the goal using the terms `tᵢ` as extra hypotheses. `linarith`
multiplies out products such as `a * (v - 1)` and treats each product of variables (`a * v`,
`p * Real.log x`) as one unknown. It never multiplies two hypotheses itself, so pass the weighted
bounds (R14, R15). Placeholders: `(u v a : ℝ)`.

| Closes (with `linarith [mul_le_mul_of_nonneg_left h ha]`) |
|---|
| `h : u ≤ v - 1, ha : 0 ≤ a ⊢ a * u + a ≤ a * v` |

**W5: two log bounds whose right-hand sides cancel.** With `hsum : x + 2 * y = 3`, the bounds
`g1 : Real.log x ≤ x - 1` and `g2 : Real.log y ≤ y - 1` (R11) weighted by `1 / 3` and `2 / 3` add up
to `(x + 2 * y - 3) / 3 = 0`. The weights are numbers, so plain `linarith` finds them:

```lean-goal
⊢ Real.log x / 3 + 2 * Real.log y / 3 ≤ 0
```

In the exercise the weights are `p` and `1 - p`, which are not numbers: pass
`mul_le_mul_of_nonneg_left g1 hp0.le` and `mul_lt_mul_of_pos_left g2 hq`, and the identity `e`.

---

## Part 3 · `kelly_growth_pos`

Statement: with an edge, `0 < growth p b (kellyFrac p b)`: Kelly betting makes wealth grow. Not betting
has growth 0, and `kelly_optimal` at `f = 0` (allowed, since `f* ≠ 0`) beats it.

**R17 · apply a theorem at a point** changes the **context** (with `have`). Give the theorem its
arguments in order; a hypothesis argument takes a proof: `le_rfl : 0 ≤ 0`, `one_pos : 0 < 1`, and for
`hf : 0 ≠ kellyFrac p b` the term `hk.ne` (R10). Placeholders:
`(Q : ℝ → Prop) (thm : ∀ x : ℝ, 0 ≤ x → x < 1 → Q x)`.

| Before | After `have h := thm 0 le_rfl one_pos` |
|---|---|
| `⊢ G` | `h : Q 0 ⊢ G` |

**R18 · `simp` at a zero argument** changes the **goal**: `x * 0`, `1 + 0`, `1 - 0` simplify, and
`Real.log 1 = 0` (`Real.log_one`), so a log term at 0 vanishes. In the exercise write
`simp [growth]` so that `simp` unfolds `growth` first. Placeholders: `(c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (c * Real.log (1 + c * 0))` | `⊢ P 0` |

---

## Part 4 · `no_edge_no_bet`

Statement: without an edge (`p * b ≤ 1 - p`), `growth p b f ≤ growth p b 0` for every
`f ∈ [0, 1)`: the best stake is nothing. Bound the logs at the wealth factors themselves,
`log (1 + b f) ≤ b f` and `log (1 - f) ≤ -f`; then `growth ≤ f * (p * b - (1 - p)) ≤ 0`.

**R19 · `nlinarith`** **closes** goals like `linarith` (R4, R16), but first multiplies pairs of
hypotheses (and the negated goal) together and adds the products as extra facts. Use it when the
argument needs a product of two facts: here `f ≥ 0` times `p * b ≤ 1 - p`, plus `p` times `g1` and
`1 - p` times `g2`. With `g1`, `g2` in the context, bare `nlinarith` finds all three. Placeholders:
`(x a c : ℝ)`.

| Closes |
|---|
| `hx : 0 ≤ x, h : a ≤ c ⊢ x * a ≤ x * c` |

---

## Traps

- `Real.log` is defined on all of `ℝ` (`Real.log 0 = 0`), so R11–R13 need positivity or `≠ 0`
  proofs as arguments: collect `hA`, `hA'`, `hB`, `hB'` first.
- `field_simp` does not fail when a `≠ 0` fact is missing: it leaves the denominator, and the next
  `ring` fails (W2). Put `hq : 0 < 1 - p` in the context before proving `e`.
- `linarith` never multiplies two hypotheses. In `kelly_optimal` pass the weighted bounds (R14, R15);
  in `no_edge_no_bet` even those are not enough, because `f * (p * b) ≤ f * (1 - p)` is a product of
  two hypotheses: use `nlinarith` (R19).
- `have hd0 := div_pos (by linarith) hb` proves the wrong fact without any error: the `by linarith`
  goal is `0 < ?a` with `?a` unknown, `linarith` closes it with `hb`, and you get `hd0 : 0 < b / b`.
  Write the type: `have hd0 : 0 < (1 - p) / b := div_pos (by linarith) hb`.
- `kelly_optimal … 0 …` wants `0 ≠ kellyFrac p b` (the hypothesis `f ≠ kellyFrac p b` at `f = 0`).
  From `hk : 0 < kellyFrac p b` that is `hk.ne`, not `hk.ne'` (R10).
- One strict log bound gives a strict result. Use R12 on the loss ratio `(1 - f) / (1 - f*)`, which
  is `≠ 1` by `linarith` from `1 - f = 1 - f*`; the win ratio would need `b ≠ 0` cancelled as well.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `a / c < b` with `0 < c` | `rw [div_lt_iff₀ hc]` | R1 |
| `0 < a / c` | `div_pos ha hc` | R2 |
| see a definition's body | `unfold kellyFrac` | R3 |
| linear goal from hypotheses | `linarith` | R4 |
| both halves of an earlier theorem | `obtain ⟨h1, h2⟩ := thm args` | R5 |
| clear denominators | `field_simp` then `ring` (with the `≠ 0` / `0 <` facts in context) | R6 |
| `0 < 1 + b * f` | `positivity` | R7 |
| prove `a ≠ b` | `intro h`, then `apply hv` or derive `False` | R8 |
| `x / y = 1` → `x = y` | `rw [div_eq_one_iff_eq hy] at h` | R9 |
| `0 < x` → `0 ≠ x` / `x ≠ 0` | `hx.ne` / `hx.ne'` | R10 |
| `log x ≤ x - 1` | `Real.log_le_sub_one_of_pos hx` | R11 |
| `log x < x - 1` for `x ≠ 1` | `Real.log_lt_sub_one_of_pos hx hx1` | R12 |
| `log (x / y)` → `log x - log y` | `rw [Real.log_div hx hy] at g` | R13 |
| weight a bound by `a ≥ 0` / `a > 0` | `mul_le_mul_of_nonneg_left g ha` / `mul_lt_mul_of_pos_left g ha` | R14, R15 |
| finish with extra facts | `linarith [t₁, t₂]` | R16 |
| an earlier theorem at `f = 0` | `have h := thm … 0 le_rfl one_pos hk.ne` | R17 |
| `growth p b 0 = 0` | `simp [growth]` | R18 |
| goal needs a product of hypotheses | `nlinarith` | R19 |
| see the state | infoview | |
