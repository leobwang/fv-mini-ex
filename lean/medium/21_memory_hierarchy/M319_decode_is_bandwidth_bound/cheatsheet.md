# M319 · When is LLM decode bandwidth-bound?: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033, in particular `calc` from E020 and `induction` from
E014), and E166 (the roofline model, `rw [D] at h`, `div_le_iff₀`). **New here:** comparing quotients
over ℝ (`div_le_div_of_nonneg_left`, `div_le_div_iff₀`, `div_lt_div_iff₀`), scaling an inequality
(`mul_le_mul_of_nonneg_left`, `mul_lt_mul_of_pos_left`), facts about `max` (`le_max_right`,
`max_eq_right`), `positivity` and `linarith`, earlier theorems as `calc` steps, and a lower bound on a
`Finset.range` sum proved by induction and closed with `push_cast` and `linear_combination`.

**The model.** A machine has peak compute `P` (flop/s) and memory bandwidth `β` (byte/s). A kernel
that does `F` flops and moves `Q` bytes takes `kTime P β F Q = max (F / P) (Q / β)` seconds: compute and
transfer overlap perfectly, so the slower one sets the time, and nothing else costs time. All quantities
are real numbers (`ℝ`), never floats.

One **decode step** of a dense LLM, for a batch of `b` sequences, produces one token per sequence. The
model has `N` parameters of `w` bytes each, and each sequence has `kv` bytes of KV cache (the stored
keys and values of the tokens it has seen). The step does 2 flops per parameter per token,
`2 * N * b` in all, and reads every weight byte once plus each sequence's KV cache, `w * N + b * kv`
bytes. On-chip memory keeps nothing between steps. So `stepTime = kTime P β (2 * N * b) (w * N + b * kv)`
and `tokensPerSec = b / stepTime`.

- Part 1 is a ceiling, reached or not: **tokens/s ≤ bandwidth / bytes read per token**. A step reads
  `w * N + b * kv` bytes and emits `b` tokens, so it reads `(w * N + b * kv) / b` bytes per token, and
  `β * b / (w * N + b * kv)` is `β` divided by that. (Bandwidth over bytes per *step* would be steps/s,
  `b` times smaller.) At `b = 1` it reads `β / (w * N + kv)`: a single sequence can never go faster
  than reading all the weights once per token.
- Part 2: below the ridge, `2 * N * b * β ≤ P * (w * N + b * kv)` (E166's ridge point, multiplied
  out), the bound is reached exactly.
- Part 3 is why decode is usually bandwidth-bound. Its arithmetic intensity (flops per byte) is
  `2 * N * b / (w * N + b * kv)`, which is below `2 * b / w`, so decode is below the ridge `P / β`
  whenever `2 * b * β ≤ w * P`: for an fp16 model (`w = 2`) on a machine with `P / β ≈ 300`, every
  batch up to about 300. There, batching helps: the weight bytes are shared by the whole batch.
- Hypotheses: each part states only the positivity it uses. Part 2 needs only `0 < P` and `0 < β`;
  Part 4 needs none.
- Part 4: a long generation. At step `t` the KV cache of the sequence holds `k * (c₀ + t)` bytes (`k`
  bytes per token, `c₀` prompt tokens), so the steps get slower; summing gives the bound.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `apply` or `exact`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the proof
state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` in an entry is "the rest of your goal" (`P : ℝ → Prop`), **not** the peak `P` of the exercise.
  The step changes only the part inside `P (…)`, wherever it sits in a larger goal.
- `G : Prop` is a goal the entry leaves alone (the entry changes a hypothesis), and `g` a hypothesis
  that finishes the example once the new fact is there.
- "closes" means the tactic leaves no goal.
- `{α : Type} [LinearOrder α]` is any type whose elements can all be compared with `≤` (`ℕ`, `ℤ`, `ℚ`,
  `ℝ`); `[Preorder α]` is weaker and asks only for a `≤` that chains. The quotient lemmas are stated for
  `ℝ` here; they hold in any ordered field.
- The guide's `perUnit x n = x / n` and `capped c x = min c (x + 1)` (from E166) play the role of
  `tokensPerSec`, `stepTime` and `kTime`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `P`, `β` | peak compute (flop/s) and memory bandwidth (byte/s) of the machine |
| `N`, `w` | number of parameters, bytes per parameter (so `w * N` weight bytes) |
| `b`, `b₁`, `b₂` | batch sizes: sequences decoded together in one step |
| `hsmall : 2 * b₂ * β ≤ w * P` | batch `b₂` is small enough that decode is below the ridge (Part 3) |
| `hN.le` | the proof `0 ≤ N` made from `hN : 0 < N` (`.le` of a strict inequality) |
| `kv` | KV-cache bytes of one sequence (Parts 1–3) |
| `k`, `c₀`, `T` | KV bytes per token, prompt length in tokens, number of generated tokens (Part 4) |
| `max x y` | the larger of `x` and `y`; in `kTime` the left side is the compute time, the right side the memory time |
| `a / b` | real division; Lean also accepts `b = 0` (then `a / 0 = 0`), which is why the lemmas ask for `0 < b` |
| `∑ t ∈ Finset.range T, f t` | `f 0 + f 1 + … + f (T - 1)`; empty (`= 0`) when `T = 0` |
| `↑t`, `↑(n + 1)` | the natural number cast into `ℝ` |
| `stepTime P β N w (k * (c₀ + ↑t)) 1` | step `t` of Part 4: batch size 1, KV cache `k * (c₀ + t)` bytes |
| `1 * (k * (c₀ + ↑n))` | the `b * kv` of `stepTime` at `b = 1`; Lean does not drop the `1 *` by itself |
| `case calc_1`, `case calc_2` | the two steps of a `calc` written with `?_` |
| `case zero`, `case succ` | the `T = 0` and `T = n + 1` goals after `induction` |

---

## Part 1 · `tokensPerSec_le`

Statement: for positive `β, N, w, kv, b`, `tokensPerSec P β N w kv b ≤ β * b / (w * N + b * kv)`.
After unfolding (R1, with the names in the order `tokensPerSec, stepTime, kTime`) the goal is
`b / max (2 * N * b / P) ((w * N + b * kv) / β) ≤ β * b / (w * N + b * kv)`. On paper: the `max` is at
least its memory term, so `b` over it is at most `b / ((w * N + b * kv) / β)`, which is the right side.

**R1 · `rw [D₁, D₂]`** changes the **goal**: each defined name, applied to all its arguments, is replaced
by its body, outermost first. An inner name only appears after the outer one is unfolded. Placeholders:
`(y c x : ℝ)`, with the guide's `perUnit` and `capped`.

| Before | After `rw [perUnit, capped]` |
|---|---|
| `⊢ P (perUnit y (capped c x))` | `⊢ P (y / min c (x + 1))` |

**R2 · `calc _ ≤ m := ?_` then `_ = c := ?_`** changes the **goal list**: the goal `a ≤ c` becomes two
goals through a middle term `m` that you choose. The first `_` stands for the goal's left side, so you
need not copy it. Each `?_` becomes a goal (`case calc_1`, `case calc_2`); you can also put the proof
right there instead of `?_`. The second line is indented under the first. More steps are more
`_ ≤ t := …` lines (`<` and `=` mix freely; one `<` step makes the whole chain `<`), and a step's proof
may be an earlier theorem applied to its arguments. Placeholders:
`{α : Type} [Preorder α] (a m c : α)`.

| Before | After |
|---|---|
| `⊢ a ≤ c` | `⊢ a ≤ m`, `⊢ m = c` |

**R3 · `apply div_le_div_of_nonneg_left`** changes the **goal list**. The lemma is
`div_le_div_of_nonneg_left : 0 ≤ a → 0 < c → c ≤ b → a / b ≤ a / c`: with a nonnegative numerator, a
larger denominator gives a smaller quotient. Written as a term,
`div_le_div_of_nonneg_left p₁ p₂ p₃` takes the three proofs in that order. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ a / b ≤ a / c` | `⊢ 0 ≤ a`, `⊢ 0 < c`, `⊢ c ≤ b` |

**R4 · `positivity`** **closes** a goal `0 < e` or `0 ≤ e` where `e` is built with `+`, `*`, `/` from
numerals and variables it knows to be positive from hypotheses such as `hx : 0 < x`. Inside a term,
write `(by positivity)`. It proves no other comparisons: `0 < b₂` from `0 < b₁` and `b₁ < b₂` is
`linarith`'s job (R9). Placeholders: `(x y z : ℝ)` with `hx`, `hy`, `hz`.

| Before | After |
|---|---|
| `hx : 0 < x, hy : 0 < y, hz : 0 < z ⊢ 0 < (x * y + z) / y` | closes |

**R5 · `exact le_max_right a b`** **closes** the goal. The lemma is `le_max_right : b ≤ max a b`.
`le_max_right _ _` lets Lean read `a` and `b` off the goal, and `exact` also looks through definitions:
it proves `x ≤ stepTime …` when `stepTime …` unfolds to `max _ x`, but `x` must then be **exactly** the
unfolded right side. Placeholders: `{α : Type} [LinearOrder α] (a b : α)`.

| Before | After |
|---|---|
| `⊢ b ≤ max a b` | closes |

**R6 · `rw [div_div_eq_mul_div]`** changes the **goal**. The lemma is
`div_div_eq_mul_div : a / (b / c) = a * c / b`. It rewrites the first nested division `a / (b / c)` it
finds. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a / (b / c))` | `⊢ P (a * c / b)` |

**R7 · `rw [mul_comm a b]`** changes the **goal**. With its two arguments, `mul_comm a b : a * b = b * a`
rewrites only the product `a * b` and leaves every other product alone. Placeholders: `(a b c d : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (c * d + a * b)` | `⊢ P (c * d + b * a)` |

**W1 · a quotient by a `max`** (guide W1): `y / max a (b / 2) ≤ 2 * y / b` for `0 < y`, `0 < b`.
The `calc` through `y / (b / 2)` gives the two goals below. The first is
`div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_right _ _)` (R3, R4, R5), the
second `rw [div_div_eq_mul_div]` then `rw [mul_comm y 2]` (R6, R7).

```lean-goal
⊢ y / max a (b / 2) ≤ y / (b / 2)
⊢ y / (b / 2) = 2 * y / b
```

---

## Part 2 · `tokensPerSec_eq`

Statement: for `0 < P`, `0 < β` and `h : 2 * N * b * β ≤ P * (w * N + b * kv)` (below the ridge),
`tokensPerSec P β N w kv b = β * b / (w * N + b * kv)`. Below the ridge the compute time is at most the
memory time, so the `max` **is** the memory time. Prove that as `hle` first, by cross-multiplying, then
use it to remove the `max`.

**R8 · `rw [div_le_div_iff₀ hb hd]`** changes the **goal**. The lemma is
`div_le_div_iff₀ : 0 < b → 0 < d → (a / b ≤ c / d ↔ a * d ≤ c * b)`: multiply both sides by both
positive denominators. Each denominator ends up on the **other** side. Placeholders: `(a b c d : ℝ)`
with `hb : 0 < b`, `hd : 0 < d`.

| Before | After |
|---|---|
| `hb : 0 < b, hd : 0 < d ⊢ a / b ≤ c / d` | `⊢ a * d ≤ c * b` |

**R9 · `linarith`** **closes** a goal `≤`, `<` or `=` that follows by adding up hypotheses (and the
negated goal) with constant coefficients. It first multiplies every product out, so `a * (b + c)`,
`b * a + c * a` and `(b + c) * a` are the same to it. A product of two unknowns, such as `a * b`, counts as
one more unknown: `linarith` never multiplies two hypotheses together. Give it extra facts with
`linarith [t₁, t₂]`. Placeholders: `(a b c d : ℝ)`.

| Before | After |
|---|---|
| `h : a * (b + c) ≤ d ⊢ b * a + c * a ≤ d` | closes |

**R10 · `rw [max_eq_right hab]`** changes the **goal**. The lemma is
`max_eq_right : a ≤ b → max a b = b`, and `hab : a ≤ b` must match the two sides of the `max` exactly.
Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `hab : a ≤ b ⊢ P (max a b)` | `⊢ P b` |

**W2 · a `max` that is its right side** (guide W2): from `h : 3 * x ≤ 2 * y`, prove
`hle : x / 2 ≤ y / 3` with `rw [div_le_div_iff₀ (by norm_num) (by norm_num)]` and `linarith` (R8, R9).
Then `rw [perUnit, max_eq_right hle]` (R1, R10) closes the goal, because `rw` tries `rfl` at the end.

| Before | After `have hle : x / 2 ≤ y / 3 := …` |
|---|---|
| `h : 3 * x ≤ 2 * y ⊢ perUnit (max (x / 2) (y / 3)) 1 = y / 3 / 1` | `hle : x / 2 ≤ y / 3 ⊢ perUnit (max (x / 2) (y / 3)) 1 = y / 3 / 1` |

---

## Part 3 · `tokensPerSec_lt`

Statement: for positive `P, β, N, w, kv, b₁`, `b₁ < b₂`, and `hsmall : 2 * b₂ * β ≤ w * P`,
`tokensPerSec … b₁ < tokensPerSec … b₂`. Two steps. First, `hsmall` puts `b₂` below the ridge:
`2 * N * b₂ * β ≤ N * (w * P) = P * (w * N) ≤ P * (w * N + b₂ * kv)`. That is `h₂`, the hypothesis
Part 2 needs. Second, a three-step `calc` (R2) through the two memory roofs:
`tokensPerSec … b₁ ≤ β * b₁ / (w * N + b₁ * kv)` is Part 1 at `b₁` (it needs no ridge condition),
the middle `<` compares two quotients, and `β * b₂ / (w * N + b₂ * kv) = tokensPerSec … b₂` is Part 2
at `b₂`, used as a rewrite rule: `rw [tokensPerSec_eq P β N w kv b₂ hP hβ h₂]` (or
`tokensPerSec_eq _ _ _ _ _ _ hP hβ h₂`, since `h₂` fixes the other arguments). Cross-multiplied, the
`b₁ * b₂ * kv` terms of the middle step cancel and the rest is `β * (w * N) * b₁ < β * (w * N) * b₂`:
the weight bytes `w * N` are shared by the whole batch.

**R11 · `have k := mul_le_mul_of_nonneg_left h hc`** changes the **context**. The lemma is
`mul_le_mul_of_nonneg_left : a ≤ b → 0 ≤ c → c * a ≤ c * b`: multiply both sides of a `≤` on the left
by a nonnegative factor. It wants `0 ≤ c`; from `hc : 0 < c` write `hc.le`. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `h : a ≤ b, hc : 0 < c ⊢ G` | `k : c * a ≤ c * b ⊢ G` |

**R12 · `rw [div_lt_div_iff₀ hb hd]`** changes the **goal**: the strict version of R8,
`div_lt_div_iff₀ : 0 < b → 0 < d → (a / b < c / d ↔ a * d < c * b)`. Placeholders: `(a b c d : ℝ)`
with `hb : 0 < b`, `hd : 0 < d`.

| Before | After |
|---|---|
| `hb : 0 < b, hd : 0 < d ⊢ a / b < c / d` | `⊢ a * d < c * b` |

**R13 · `have key := mul_lt_mul_of_pos_left h hc`** changes the **context**. The lemma is
`mul_lt_mul_of_pos_left : a < b → 0 < c → c * a < c * b`: multiply a strict inequality on the left by a
positive factor (the strict version of R11). This is the product `linarith` cannot make by itself
(R9). To fix the factor, give `hc` with its type: `(by positivity : 0 < β * (w * N))`. Placeholders:
`(a b c : ℝ)`.

| Before | After |
|---|---|
| `h : a < b, hc : 0 < c ⊢ G` | `key : c * a < c * b ⊢ G` |

**W3 · a product bound from a scaled hypothesis** (guide W3): from `h : 2 * y ≤ z` and `0 < x`,
prove `2 * x * y ≤ z * x + x * x`. `linarith` alone fails: it would have to multiply `h` by `x`. R11
supplies that product, R4 the nonnegative extra term, and `linarith` (R9) finishes, reading
`x * z` and `z * x` as one product. This is the shape of `h₂` in Part 3.

| Before | After `have k₁ := mul_le_mul_of_nonneg_left h hx.le` |
|---|---|
| `h : 2 * y ≤ z ⊢ 2 * x * y ≤ z * x + x * x` | `k₁ : x * (2 * y) ≤ x * z ⊢ 2 * x * y ≤ z * x + x * x` |

**W4 · `y / (1 + y)` grows with `y`** (guide W4): `linarith` gives `0 < y₂` (R9), R12 with two
`(by positivity)` cross-multiplies, and `linarith` finishes. Here the cancellation leaves `y₁ < y₂`
itself, so no R13 is needed; in Part 3 the leftover has the factor `β * (w * N)`, hence `key`.

| Before | After `rw [div_lt_div_iff₀ (by positivity) (by positivity)]` |
|---|---|
| `h2 : 0 < y₂ ⊢ y₁ / (1 + y₁) < y₂ / (1 + y₂)` | `h2 : 0 < y₂ ⊢ y₁ * (1 + y₂) < y₂ * (1 + y₁)` |

---

## Part 4 · `generate_time_ge`

Statement: for any reals and any `T : ℕ`,
`((T : ℝ) * (w * N + k * c₀) + k * T * (T - 1) / 2) / β ≤ ∑ t ∈ Finset.range T, stepTime P β N w (k * (c₀ + t)) 1`.
Step `t` reads `w * N + k * (c₀ + t)` bytes, so it takes at least that over `β` (R5). The left side is
the sum of those memory times: `0 + 1 + … + (T - 1) = T * (T - 1) / 2`. Prove it by induction on `T`:
going from `n` to `n + 1` steps adds the last step on the right and exactly its memory time on the left.
No positivity is needed: `le_max_right` holds for any reals.

**R14 · `induction n with | zero => ?_ | succ k ih => ?_`** changes the **goal list and the context**.
Case `zero`: `n` becomes `0`. Case `succ`: `n` becomes `k + 1`, and the context gains `k` and
`ih`, the statement for `k`. You may put tactics right after each `=>` instead of `?_`. Placeholders:
`(P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P n` | `⊢ P 0`, `k : ℕ, ih : P k ⊢ P (k + 1)` |

**R15 · `rw [Finset.sum_range_succ]`** changes the **goal**. The lemma is
`Finset.sum_range_succ : ∑ x ∈ range (n + 1), f x = ∑ x ∈ range n, f x + f n`: the last term comes out of
the sum. Lean may rename the bound variable to `x`. Placeholders: `(f : ℕ → ℝ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x ∈ Finset.range (n + 1), f x)` | `⊢ P (∑ x ∈ Finset.range n, f x + f n)` |

**R16 · `push_cast`** changes the **goal**: a cast of a sum, `↑(n + 1)`, becomes the sum of casts,
`↑n + 1`. `ring` and `linear_combination` treat `↑(n + 1)` as one unknown unrelated to `↑n`, so do this
first. Placeholders: `(n : ℕ)`, goal in `ℝ`.

| Before | After |
|---|---|
| `⊢ P ↑(n + 1)` | `⊢ P (↑n + 1)` |

**R17 · `linear_combination h₁ + h₂`** **closes** a goal `a ≤ b` from `h₁ : l₁ ≤ r₁` and
`h₂ : l₂ ≤ r₂`. It adds the hypotheses and checks with `ring` that `(a - b) - ((l₁ + l₂) - (r₁ + r₂))`
is a constant `≤ 0`. Unlike `linarith`, `ring` knows that `x / d + y / d = (x + y) / d` for an unknown
`d`, so it handles the `/ β` of Part 4. Placeholders: `(a b c d e : ℝ)`.

| Before | After |
|---|---|
| `h₁ : a / e ≤ b, h₂ : c / e ≤ d ⊢ (a + c) / e ≤ b + d` | closes |

**W5 · a lower bound on a sum of maxima** (guide W5): `((T : ℝ) * (T - 1) / 2) / d ≤ ∑ t ∈ range T, max 0 (t / d)`.
R14; the `zero` case is `simp`; in the `succ` case R15, then
`have hstep : (n : ℝ) / d ≤ max 0 ((n : ℝ) / d) := le_max_right _ _` (R5), R16, and
`linear_combination ih + hstep` (R17). The succ goal after R14, after R15, after R16:

```lean-goal
⊢ ↑(n + 1) * (↑(n + 1) - 1) / 2 / d ≤ ∑ t ∈ Finset.range (n + 1), max 0 (↑t / d)
⊢ ↑(n + 1) * (↑(n + 1) - 1) / 2 / d ≤ ∑ x ∈ Finset.range n, max 0 (↑x / d) + max 0 (↑n / d)
⊢ (↑n + 1) * (↑n + 1 - 1) / 2 / d ≤ ∑ x ∈ Finset.range n, max 0 (↑x / d) + max 0 (↑n / d)
```

---

## Traps

- `rw [kTime]` before `rw [stepTime]` fails ("Failed to rewrite using equation theorems for `kTime`"):
  `kTime` is not in the goal until `stepTime` is unfolded. Unfold outermost first:
  `rw [tokensPerSec, stepTime, kTime]`.
- Do not rewrite the statement's right side backwards with `rw [← div_div_eq_mul_div]`: it hits the
  first `_ * _ / _` it finds, which is the compute term, and leaves `2 * N / (P / b)`. Go forward from the
  middle term instead (the `calc` of R2).
- In Part 2, `rw [div_div_eq_mul_div]` before `max_eq_right hle` fails ("did not find an occurrence"):
  while the `max` is there, the goal has no nested division `a / (b / c)`.
- `div_le_div_iff₀` gives `2 * N * b * β ≤ (w * N + b * kv) * P`, but `h` says `P * (w * N + b * kv)`.
  `exact h` fails; `linarith` (R9) matches the two.
- `positivity` cannot prove `0 < b₂` in Part 3 ("failed to prove positivity"): that needs `hb₁` **and**
  `hlt`. Use `linarith`.
- Part 3's `h₂`: `linarith` fails with only `k₁` or only `k₂`, and `nlinarith` fails with neither.
  `mul_le_mul_of_nonneg_left hsmall hN` (without `.le`) is an "Application type mismatch": the lemma
  wants `0 ≤ N`, not `0 < N`.
- Part 3's last `calc` step is Part 2 read right to left: `tokensPerSec_eq P β N w kv b₂ hP hβ h₂` as the
  step's proof is a "Type mismatch". Use `by rw [tokensPerSec_eq …]` (or `(tokensPerSec_eq …).symm`).
- Part 3 after cross-multiplying: `linarith` and `nlinarith` both fail without `key`. The leftover
  `β * (w * N) * b₁ < β * (w * N) * b₂` multiplies `hlt` by a product, which neither finds alone.
- In Part 4, `hstep` must copy the unfolded `stepTime` exactly, `1 * (k * (c₀ + n))` included. Without the
  `1 *`, `le_max_right _ _` fails with "Type mismatch".
- In Part 4, `linear_combination ih + hstep` before `push_cast` fails ("ring failed"), and `linarith`
  fails even after it: it does not split `(…) / β` into pieces.
- `simp`, `simp_all`, `aesop`, `grind`, `norm_num`, `decide`, `omega`, `linarith`, `nlinarith`,
  `positivity`, `fun_prop`, `exact?` and `try?` close none of the four theorems. Neither do `simp`,
  `grind` or `nlinarith` given the three definitions: the `max`, the divisions and (Part 4) the
  induction are steps only you can supply.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold nested definitions | `rw [tokensPerSec, stepTime, kTime]` | R1 |
| `a ≤ c` through a middle term | `calc _ ≤ m := … ` / `_ = c := …` | R2 |
| `a / b ≤ a / c` from `c ≤ b` | `div_le_div_of_nonneg_left p₁ p₂ p₃` (proofs of `0 ≤ a`, `0 < c`, `c ≤ b`) | R3 |
| `0 < e` for a positive expression | `positivity`, inside a term `(by positivity)` | R4 |
| `x ≤ max _ x` | `le_max_right _ _` | R5 |
| `a / (b / c) → a * c / b` | `rw [div_div_eq_mul_div]` | R6 |
| swap one product | `rw [mul_comm a b]` | R7 |
| cross-multiply `a / b ≤ c / d` | `rw [div_le_div_iff₀ hb hd]` → `a * d ≤ c * b` | R8 |
| linear arithmetic, products multiplied out | `linarith`, `linarith [t]` | R9 |
| `max a b → b` given `a ≤ b` | `rw [max_eq_right hab]` | R10 |
| multiply `a ≤ b` by `0 ≤ c` | `have k := mul_le_mul_of_nonneg_left h hc.le` | R11 |
| cross-multiply `a / b < c / d` | `rw [div_lt_div_iff₀ hb hd]` → `a * d < c * b` | R12 |
| multiply `a < b` by `0 < c` | `have key := mul_lt_mul_of_pos_left h hc` | R13 |
| induction on `n : ℕ` | `induction n with \| zero => … \| succ k ih => …` | R14 |
| last term out of a range sum | `rw [Finset.sum_range_succ]` | R15 |
| `↑(n + 1) → ↑n + 1` | `push_cast` | R16 |
| add hypotheses, rest by `ring` (`/ d` allowed) | `linear_combination h₁ + h₂` | R17 |
| an earlier theorem as a `calc` step | `_ ≤ t := tokensPerSec_le P β N w kv b₁ hβ hN hw hkv hb₁` | Part 3 |
| an earlier theorem as a rewrite rule | `rw [tokensPerSec_eq _ _ _ _ _ _ hP hβ h₂]` | Part 3 |
| the decode vocabulary | `kTime`, `stepTime`, `tokensPerSec` | GOAL |
| see the state | infoview | |
