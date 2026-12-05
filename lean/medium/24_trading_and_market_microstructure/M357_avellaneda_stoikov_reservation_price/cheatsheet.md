# M357 · Avellaneda-Stoikov: reservation prices from the exponential ansatz: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033: `intro`, `have`, `rw`, `constructor`), plus `ring`
(E034). **New here:** Mathlib's real exponential `Real.exp` and its two key lemmas (`exp_add`,
`exp_eq_exp`); signs inside products (`neg_mul`, `neg_inj`); `ℤ → ℝ` casts with `push_cast`; proving
an `↔`; cancelling a nonzero factor (`mul_left_cancel₀`); `linear_combination`; and using an earlier
`↔` theorem with `.mp`. The trading notions (all over `ℝ`, inventory in `ℤ`):

- **mid** `s`: the mid price, halfway between the best bid and the best ask. It is the mark.
- **inventory** `q`: the market maker's signed position in lots; `q > 0` is long, `q < 0` short.
- **marked wealth** `x + q * s`: cash plus inventory valued at the mid.
- **risk aversion** `γ > 0`: how strongly the MM dislikes uncertain wealth. The MM ranks outcomes by
  the CARA utility `-exp(-γ · wealth)`, which is always negative and increases with wealth.
- **volatility** `σ`: the mid moves like a Brownian motion with variance `σ² τ` over a time `τ`.
- **time left** `τ = T - t`: the time from the current time `t` until the horizon `T`, at which the
  inventory is valued.
- **value function** `u γ σ τ x s q`: the MM's expected utility if it holds `q` lots, untouched,
  until `T` (the *frozen-inventory ansatz*). The first factor is the utility of the marked wealth now;
  the second, `exp(γ² q² σ² τ / 2)`, is the risk penalty of carrying `q` lots for the time `τ`. It
  is ≥ 1 and grows with `q²` when `τ ≥ 0`. The theorems do not need `τ ≥ 0`.
- **indifference price**: a price at which one more fill leaves the value unchanged. The MM would be
  happy to trade at any better price.
- **reservation bid** `rb`: the indifference price for buying one lot,
  `rb = s - (1 + 2q) γ σ² τ / 2`. **Reservation ask** `ra`: the same for selling one lot,
  `ra = s + (1 - 2q) γ σ² τ / 2`.
- **reservation price** `(ra + rb) / 2 = s - q γ σ² τ`: the mid shifted against the inventory. A
  long MM (`q > 0`) values the asset below the mid, so it quotes lower to sell its inventory off. The
  gap `ra - rb = γ σ² τ` does not depend on `q`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `C : Prop` is "the other side of the `↔`", and `G : Prop` is a goal
  the entry does not care about.
- Placeholders are written as Lean binders, all over `ℝ` here except `n : ℤ`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Real.exp a` | the real exponential `e^a` |
| `-a * b` | `(-a) * b`: the minus belongs to `a` alone. `-(a * b)` is the negated product |
| `-Real.exp a * Real.exp b` | `(-(e^a)) * e^b`, which is how `u` is written |
| `↑q` | the inventory `q : ℤ` cast into `ℝ` |
| `↑(q + 1)` | the cast of the whole number `q + 1`; `push_cast` turns it into `↑q + 1` |
| `x ^ 2` | `x` squared (a natural-number power) |
| `A ↔ B` | `A` holds exactly when `B` holds |
| `case mp`, `case mpr` | after `constructor` on `A ↔ B`: the goals `A → B` and `B → A` |
| `case left`, `case right` | after `constructor` on `A ∧ B`: the goals `A` and `B` |
| `hγ.ne'` | the fact `γ ≠ 0`, made from `hγ : 0 < γ` |

---

## Part 1 · `bid_indifference`

Statement: for `0 < γ`, `u γ σ τ (x - r) s (q + 1) = u γ σ τ x s q ↔ r = s - (1 + 2 * ↑q) * γ * σ ^ 2 * τ / 2`.
Buying one lot at `r` (cash `-r`, inventory `+1`) leaves the value unchanged exactly at the
reservation bid. Both sides are `-(e^a · e^b)`; the equation says `a + b` is the same on both sides,
which is linear in `r` with the factor `γ` in front of `r`.

### Unfolding and signs

**R1 · `unfold d`** changes the **goal**: the defined name `d` is replaced by its body. Placeholders:
`(a x : ℝ)`, with `w a x := -Real.exp (-a * x)`.

| Before | After |
|---|---|
| `⊢ P (w a x)` | `⊢ P (-Real.exp (-a * x))` |

**R2 · `simp only [neg_mul]`** changes the **goal**. The lemma is `neg_mul : -a * b = -(a * b)`.
`simp only` rewrites every product whose first factor is negated, each with its own `a` and `b`. In
the exercise that is the outer `-Real.exp … * Real.exp …` on both sides and the inner `-γ * (…)` in
both exponents. Placeholders: `(a b c d : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (-a * b) (-c * d)` | `⊢ P (-(a * b)) (-(c * d))` |

`rw [neg_mul]` is not the same: it fixes `a` and `b` at the first match and rewrites only that product.

| Before | After `rw [neg_mul]` | After `rw [neg_mul]` again |
|---|---|---|
| `⊢ P (-a * b) (-c * d)` | `⊢ P (-(a * b)) (-c * d)` | `⊢ P (-(a * b)) (-(c * d))` |

**R3 · `rw [neg_inj]`** changes the **goal**. The lemma is `neg_inj : -a = -b ↔ a = b`. `rw` with an `↔`
lemma swaps the statement on its left for the one on its right, even inside a larger `↔`.
Placeholders: `(a b : ℝ) (C : Prop)`.

| Before | After |
|---|---|
| `⊢ -a = -b ↔ C` | `⊢ a = b ↔ C` |

### Exponentials

**R4 · `rw [← Real.exp_add]`** changes the **goal**. The lemma is `Real.exp_add : exp (x + y) = exp x * exp y`,
and `←` uses it right to left: two exponentials multiplied become one. Each `rw` merges one product,
so the exercise needs it twice, once per side. Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (Real.exp x * Real.exp y)` | `⊢ P (Real.exp (x + y))` |

**R5 · `rw [Real.exp_eq_exp]`** changes the **goal**. The lemma is
`Real.exp_eq_exp : exp x = exp y ↔ x = y`: `exp` is injective, so two exponentials are equal exactly
when their exponents are. Placeholders: `(x y : ℝ) (C : Prop)`.

| Before | After |
|---|---|
| `⊢ Real.exp x = Real.exp y ↔ C` | `⊢ x = y ↔ C` |

### Casts

**R6 · `push_cast`** changes the **goal**: it moves `ℤ → ℝ` casts inward, past `+`, `-` and `*`. After
it, `↑q` is the only cast left, and `ring` or `linear_combination` treat it as one unknown.
Placeholders: `(n : ℤ)`.

| Before | After |
|---|---|
| `⊢ P ↑(n + 1) ↑(n - 1)` | `⊢ P (↑n + 1) (↑n - 1)` |

### Proving an `↔` and cancelling `γ`

**R7 · `constructor`** on an `↔` changes the **goal list**: `A ↔ B` becomes the two implications.
Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R8 · `intro h`** changes the **goal and the context**: the premise of an implication becomes the
hypothesis `h`. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A → B` | `h : A ⊢ B` |

**R9 · `apply mul_left_cancel₀ ha`** changes the **goal**: to prove `b = c` it is enough to prove
`a * b = a * c`, when `a ≠ 0`. The lemma is `mul_left_cancel₀ : a ≠ 0 → a * b = a * c → b = c`; Lean
reads `a` from `ha`. Placeholders: `(a b c : ℝ) (ha : a ≠ 0)`.

| Before | After |
|---|---|
| `ha : a ≠ 0 ⊢ b = c` | `ha : a ≠ 0 ⊢ a * b = a * c` |

**R10 · `ha.ne'`** is a proof of `a ≠ 0` made from `ha : 0 < a` (the lemma `LT.lt.ne'`). Without the
prime, `ha.ne` proves `0 ≠ a`, which R9 does not accept. Use it directly as R9's argument:
`apply mul_left_cancel₀ hγ.ne'`. As a step on its own it changes the **context**. Placeholders:
`(a : ℝ) (ha : 0 < a)`.

| Before | After `have h := ha.ne'` |
|---|---|
| `ha : 0 < a ⊢ G` | `h : a ≠ 0 ⊢ G` |

**R11 · `linear_combination k * h`** **closes** a goal that is `k` times the equation `h`, up to
`ring`. It checks `(goal left − goal right) − k · (h left − h right) = 0` with `ring`. `k` can be any
expression; `linear_combination h` means `k = 1` and `linear_combination -h` means `k = -1`.
Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `h : a + 2 * b = c ⊢ 2 * a + 4 * b = 2 * c` | no goal, with `linear_combination 2 * h` |
| `h : a - b = c ⊢ b - a = -c` | no goal, with `linear_combination -h` |

**W1: the whole chain on another value function.** `v a x n := -Real.exp (-a * x) * Real.exp (a * n)`
with `n : ℤ`; prove `0 < a → (v a (x - p) (n + 1) = v a x n ↔ p = -1)`. R1, then R2, R3, R4 twice,
R5 and R6 take the goal through

```lean-goal
⊢ -Real.exp (-a * (x - p)) * Real.exp (a * ↑(n + 1)) = -Real.exp (-a * x) * Real.exp (a * ↑n) ↔ p = -1
⊢ -(Real.exp (-(a * (x - p))) * Real.exp (a * ↑(n + 1))) = -(Real.exp (-(a * x)) * Real.exp (a * ↑n)) ↔ p = -1
⊢ Real.exp (-(a * (x - p))) * Real.exp (a * ↑(n + 1)) = Real.exp (-(a * x)) * Real.exp (a * ↑n) ↔ p = -1
⊢ Real.exp (-(a * (x - p)) + a * ↑(n + 1)) = Real.exp (-(a * x)) * Real.exp (a * ↑n) ↔ p = -1
⊢ Real.exp (-(a * (x - p)) + a * ↑(n + 1)) = Real.exp (-(a * x) + a * ↑n) ↔ p = -1
⊢ -(a * (x - p)) + a * ↑(n + 1) = -(a * x) + a * ↑n ↔ p = -1
⊢ -(a * (x - p)) + a * (↑n + 1) = -(a * x) + a * ↑n ↔ p = -1
```

Then R7 and R8. In `mp`, `apply mul_left_cancel₀ ha.ne'` (R10 → R9) leaves

| Before | After |
|---|---|
| `h : -(a * (x - p)) + a * (↑n + 1) = -(a * x) + a * ↑n ⊢ p = -1` | `h : -(a * (x - p)) + a * (↑n + 1) = -(a * x) + a * ↑n ⊢ a * p = a * -1` |

and `linear_combination h` closes it: the goal's `a * p + a` is exactly `h`'s left minus right side.
In `mpr`, `rw [h]` puts `-1` for `p`:

| Before | After |
|---|---|
| `h : p = -1 ⊢ -(a * (x - p)) + a * (↑n + 1) = -(a * x) + a * ↑n` | `h : p = -1 ⊢ -(a * (x - -1)) + a * (↑n + 1) = -(a * x) + a * ↑n` |

and `ring` closes it.

---

## Part 2 · `ask_indifference`

Statement: for `0 < γ`, `u γ σ τ (x + r) s (q - 1) = u γ σ τ x s q ↔ r = s + (1 - 2 * ↑q) * γ * σ ^ 2 * τ / 2`.
Selling one lot at `r` (cash `+r`, inventory `-1`) leaves the value unchanged exactly at the
reservation ask. The steps are those of Part 1, R1–R11, with one change: `r` now enters the cash
with a plus sign, so after R9 the goal is `-1` times the exponent equation, not `+1` times it. Work
out the sign of `k` in R11 by comparing the coefficient of `γ * r` on both sides.

---

## Part 3 · `reservation_price`

Statement: if `rb` is an indifference price for buying (`hb`) and `ra` one for selling (`ha`), then
`(ra + rb) / 2 = s - ↑q * γ * σ ^ 2 * τ ∧ ra - rb = γ * σ ^ 2 * τ`. No exponential is needed: Parts 1
and 2 turn `hb` and `ha` into formulas for `rb` and `ra`.

**R12 · `have h' := (L args).mp h`** changes the **context**. If `L args : A ↔ B` and `h : A`, then
`(L args).mp h : B` (`.mpr` goes from `B` to `A`). Pass all of `L`'s explicit arguments, its side
condition included. Your own theorems from Parts 1 and 2 are such `L`s. Placeholders:
`(a b : ℝ) (ha : a ≠ 0)`, with `scale_iff a b ha : a * b = a ↔ b = 1`.

| Before | After |
|---|---|
| `hab : a * b = a ⊢ G` | `hab : a * b = a, h' : b = 1 ⊢ G` |

**W2: two `↔` facts, then both conjuncts.** From `h1 : a * b = a` and `h2 : a * c = a`, R12 twice gives
`hb : b = 1` and `hc : c = 1`. `constructor` splits `b + c = 2 ∧ b - c = 0`, and in each goal
`rw [hb, hc]` leaves numbers:

| Before | After |
|---|---|
| `hb : b = 1, hc : c = 1 ⊢ b + c = 2` | `hb : b = 1, hc : c = 1 ⊢ 1 + 1 = 2` |
| `hb : b = 1, hc : c = 1 ⊢ b - c = 0` | `hb : b = 1, hc : c = 1 ⊢ 1 - 1 = 0` |

which `ring` closes. In the exercise the right sides of `hb'` and `ha'` are formulas, and `ring`
treats `↑q`, `γ`, `σ`, `τ` and `s` as unknowns.

---

## Traps

- **The proof starts with `by`.** Each theorem ends in `:=` and the hole `sorry` is on the next line.
  Replace `sorry` with `by` followed by the tactics. Without `by`, Lean reads the first tactic as a
  term: "Unknown identifier `unfold`" (or `induction`, or whatever comes first).
- **A FAIL with no Lean error in sight: run `./check -v lean M357`.** On a failure `./check lean M357`
  prints only the last 25 lines, which are the checker's own probe output (`#print axioms`, elaborated
  definitions); Lean's errors come before them. `-v` shows the whole output.
- **`rw [neg_mul]` rewrites one product only** (R2). It catches the outer minus on the left side and
  nothing else, so the two sides no longer have the same shape and `rw [neg_inj]` fails. Use
  `simp only [neg_mul]`.
- **`rw [← Real.exp_add]` merges one product per call.** The left and right sides have different
  exponents, so write it twice (R4).
- **`push_cast` before the algebra.** `↑(q + 1)` and `↑q` are different atoms to `ring` and
  `linear_combination`; without R6 the identity they check is false.
- **`linarith` cannot cancel `γ`.** The exponent equation has `γ * r`, and the goal has `r`. Dividing
  by an unknown is not linear arithmetic. Make the goal `γ * r = γ * (…)` first (R9), then R11.
- **`ha.ne` versus `ha.ne'`.** From `0 < γ`, `.ne'` gives `γ ≠ 0` and `.ne` gives `0 ≠ γ`. R9 needs
  the first (R10).
- **R12 needs every explicit argument, in order:** `(bid_indifference γ σ τ x s rb q hγ).mp hb`. Leave
  one out and the rest shift by one place: Lean reports an `Application type mismatch` (for example
  `hγ` where a `ℤ` was expected).
- **`grind` and `try?` are banned.** Neither closes Parts 1–2, but once those are proved, `try?`
  finds `grind only [bid_indifference, ask_indifference]` for Part 3. That skips the step Part 3 is
  for: turning each `↔` theorem into a formula with `.mp` (R12).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold the value function | `unfold u` | R1 |
| every `-a * b` → `-(a * b)` | `simp only [neg_mul]` | R2 |
| `-a = -b` → `a = b` | `rw [neg_inj]` | R3 |
| `exp x * exp y` → `exp (x + y)` | `rw [← Real.exp_add]` (once per product) | R4 |
| `exp x = exp y` → `x = y` | `rw [Real.exp_eq_exp]` | R5 |
| `↑(q + 1)` → `↑q + 1` | `push_cast` | R6 |
| split an `↔` | `constructor` | R7 |
| assume the left side | `intro h` | R8 |
| cancel a nonzero factor | `apply mul_left_cancel₀ hγ.ne'` | R9, R10 |
| goal = `k` × hypothesis, up to `ring` | `linear_combination h` / `linear_combination -h` | R11 |
| substitute, then finish | `rw [h]`, `ring` | |
| use an earlier `↔` theorem | `have h' := (L args).mp h` | R12 |
| split an `∧` | `constructor` | |
| start a tactic proof | replace `sorry` with `by` and the tactics | |
| see the state | infoview | |
