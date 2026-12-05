# M356 · Kyle: the insider's best response to linear pricing: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033: `intro`, `have`, `rw`, `simp`), plus `ring` (E034) and
`linarith` (E035). E181 introduced the uniform average over `Bool` outcomes. **New here:** clearing
denominators (`field_simp`, `le_div_iff₀`, `eq_div_iff`), side conditions by `positivity`, completing
the square (`nlinarith [sq_nonneg …]`, `linear_combination`, `pow_eq_zero_iff`), and proving an `↔`
(`constructor`, `le_antisymm`, `rintro rfl`). The trading notions (all over `ℝ`):

- **Kyle model**: one batch auction. An **insider** who knows the asset's value trades against
  **noise traders** (who trade for reasons unrelated to the value) through a **market maker** who
  sees only the total order flow and sets the price.
- **true value** `v`: what one unit is worth once the information is public. It is the **mark** for
  the insider's position.
- **prior price** `p0`: the price with zero order flow.
- **price impact** `lam` (written `lam` because `λ` is reserved in Lean): the price rises by `lam`
  per unit of net buying, `price = p0 + lam * (x + u)`. In Kyle's model `lam` measures how much the
  market maker fears trading against information; it is frozen here.
- **order** `x`: the insider's signed quantity; `x > 0` is a buy.
- **noise order** `u = noise σ ω = σ * sgn ω`: `+σ` or `-σ` with probability `1/2` each.
- **profit** `x * (v - price)`: the units bought, times what each is worth minus what it cost.
- **expected profit** `expProfit`: the average of the profit over the two noise outcomes.
- **best response** `x`: an order no other order beats, `∀ y, expProfit y ≤ expProfit x`.
- **`x* = (v - p0) / (2 * lam)`**: the order whose own expected price impact `lam * x*` closes half of
  the gap `v - p0` (`lam * x* = (v - p0) / 2`). Trading more would move the price against itself
  faster than it gains.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `G : Prop` is a goal the entry does not care about; `hg` is only there to
  close it.
- Placeholders are written as Lean binders: `(a b c : ℝ)` are real numbers, `(Q : ℝ → Prop)` is a
  statement about one real number.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Ω` | `Bool`, the noise traders' coin; `true` = they buy `σ` |
| `∑ ω, f ω` | `f true + f false`: the sum over both outcomes |
| `if true = true then a else b` | how `sgn true` unfolds; `if b then …` on `b : Bool` means `if b = true then …` |
| `if True then a else b` | the same after `simp only` evaluated `true = true` to the proposition `True` |
| `2⁻¹` | `1 / 2`; `simp` writes it this way, `ring` treats it as the number `0.5` |
| `x + -σ` | `x - σ`: the noise order on `false` is `σ * -1`, and `simp` writes `σ * -1` as `-σ` |
| `(v - p0) / (2 * lam)` | the optimal order `x*`; real division, `0` if `lam = 0` (hence `hlam : 0 < lam`) |
| `∀ (y : ℝ), …` | "for every order `y`"; Lean adds the type when it prints |
| `case mp`, `case mpr` | the `→` and the `←` halves of an `↔` after `constructor` |
| `heq`, `hstar` | your own `have` names (any names work) |

---

## Part 1 · `expProfit_eq`

Statement: `expProfit lam p0 σ v x = x * ((v - p0) - lam * x)`. On the outcome `true` the insider pays
`p0 + lam * (x + σ)`, on `false` it pays `p0 + lam * (x - σ)`. The average price is `p0 + lam * x`:
the noise is as likely to push the price up as down, so it drops out of the expected profit. One
`simp` with every name to unfold expands the average; `ring` cancels the `σ` terms.

**R1 · `Fintype.sum_bool`** changes the **goal**: a sum over `Bool` becomes its two terms. The lemma is
`∑ b, f b = f true + f false`. `simp` applies it by itself. Placeholders: `(f : Bool → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ b, f b)` | `⊢ P (f true + f false)` |

**R2 · `simp [d]` on a concrete `Bool`** changes the **goal**: a def written `if b then … else …` is
unfolded, and on `true` or `false` its condition is decided, so one branch is left. The guide's
`bump b := if b then 2 else 0` plays the role of `sgn`. Placeholders: `(P : ℝ → Prop)`.

| Before | After `simp only [bump]` | After `simp` |
|---|---|---|
| `⊢ P (bump true) ∧ P (bump false)` | `⊢ P (if True then 2 else 0) ∧ P (if false = true then 2 else 0)` | `⊢ P 2 ∧ P 0` |

In the exercise one call does it all: `simp` with the six names (`expProfit`, `E`, `profit`, `price`,
`noise`, `sgn`) unfolds them, applies R1 and R2, and writes `1 / 2` as `2⁻¹`.

**W1: a coin average in which the shock cancels.** `coinMean g := (∑ b, g b) / 2`. On the payoff
`c + d * bump b - d` (`c + d` or `c - d`), `simp [coinMean, bump]` (R1, R2) leaves

```lean-goal
⊢ (c + d * 2 + c - 2 * d) / 2 = c
```

with no `∑` and no `if`, and `ring` closes it.

---

## Part 2 · `insider_optimal`

Statement: if `0 < lam`, then for every order `x`,
`expProfit lam p0 σ v x ≤ expProfit lam p0 σ v ((v - p0) / (2 * lam))`. Write `a = v - p0`. By Part 1
the expected profit is the parabola `x * (a - lam * x)`. Its value at `x* = a / (2 * lam)` is
`a ^ 2 / (4 * lam)`, and

  `a ^ 2 - 4 * lam * (x * (a - lam * x)) = (2 * lam * x - a) ^ 2 ≥ 0`

(completing the square). The proof: compute the top value (`hstar`), clear the division, give the
square to `nlinarith`.

### Clearing denominators

**R3 · `field_simp`** changes the **goal**: it multiplies out every division, so both sides become
fraction-free, and **closes** the goal when that is already an identity. It needs each denominator
to be nonzero; a hypothesis `hc : 0 < c` in the context is enough. What it leaves is usually a ring
identity for `ring`. Placeholders: `(a c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ a / (3 * c) * (c * 3) = a` | no goal |
| `hc : 0 < c ⊢ a / c * (2 * a - c * (a / c)) = a ^ 2 / c` | `⊢ a ^ 2 * (2 - 1) = a ^ 2` |

In the exercise, `hstar` is `rw [expProfit_eq]`, then `field_simp`, then `ring`.

**R4 · `rw [le_div_iff₀ hc]`** changes the **goal**: a division on the right of `≤` is multiplied
across. The lemma is `le_div_iff₀ : 0 < c → (a ≤ b / c ↔ a * c ≤ b)`.
Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ a ≤ b / c` | `hc : 0 < c ⊢ a * c ≤ b` |

**R5 · `(by positivity)`** **closes** a side condition `0 < e`, `0 ≤ e` or `e ≠ 0` when `e` is built
from positive pieces; for a variable it uses a hypothesis such as `hc : 0 < c`. Write it as the
lemma's argument: `rw [le_div_iff₀ (by positivity)]`, `rw [eq_div_iff (by positivity)]`.
Placeholders: `(c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ 0 < 4 * c` | no goal |
| `hc : 0 < c ⊢ 4 * c ≠ 0` | no goal |

### Completing the square

**R6 · `nlinarith [sq_nonneg e]`** **closes** a polynomial inequality once it is given the square
`sq_nonneg e : 0 ≤ e ^ 2` as an extra fact. Choose `e` so that `e ^ 2` expands to the difference of
the two sides; what is left is then linear in the products, which `nlinarith` (and even `linarith`)
handles. Without the hint it fails. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ 2 * a * b ≤ a ^ 2 + b ^ 2` | no goal (hint `sq_nonneg (a - b)`) |

**W2: the top of a concrete parabola.** `9 - y * (6 - y) = (y - 3) ^ 2`, so
`nlinarith [sq_nonneg (y - 3)]` closes `⊢ y * (6 - y) ≤ 9`.

**W3: a bound with a division (R4 with R5, then R6).** For `hc : 0 < c`:

```lean-goal
⊢ y ≤ (y ^ 2 + c ^ 2) / (2 * c)
⊢ y * (2 * c) ≤ y ^ 2 + c ^ 2
```

The first is the goal, the second is after `rw [le_div_iff₀ (by positivity)]`; the gap is
`(y - c) ^ 2`, so `nlinarith [sq_nonneg (y - c)]` closes it.

---

## Part 3 · `best_response_iff`

Statement: if `0 < lam`, then `(∀ y, expProfit y ≤ expProfit x) ↔ x = (v - p0) / (2 * lam)`: the best
response is unique. `←`: `x*` is a best response by Part 2. `→`: a best response `x` earns at least
the top value (it beats `x*`) and at most (Part 2), so exactly the top value; then the square
`(2 * lam * x - a) ^ 2` from Part 2 is `0`, so `2 * lam * x = a`.

### Splitting the `↔` and getting the equation

**R7 · `constructor` on `↔`** changes the **goal list**: `A ↔ B` becomes `A → B` (case `mp`) and
`B → A` (case `mpr`). Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R8 · `h t`** changes the **context** (inside a `have`): a hypothesis `h : ∀ y, Q y` applied to `t`
is a proof of `Q t`. A theorem works the same way: `insider_optimal lam p0 σ v hlam x` is Part 2 at
`x`. With `h _` Lean finds `t` from the type it expects. Placeholders: `(Q : ℝ → Prop) (t : ℝ)`.

| Before | After `have ht := h t` |
|---|---|
| `h : ∀ (y : ℝ), Q y ⊢ G` | `ht : Q t ⊢ G` |

**R9 · `le_antisymm`** changes the **context** (inside a `have`): two opposite inequalities give an
equation. The lemma is `a ≤ b → b ≤ a → a = b`. Placeholders: `(a b : ℝ)`.

| Before | After `have heq : a = b := le_antisymm h1 h2` |
|---|---|
| `h1 : a ≤ b, h2 : b ≤ a ⊢ G` | `heq : a = b ⊢ G` |

**R10 · `rw [eq_div_iff hc]`** changes the **goal**, or with `at h` a **hypothesis**: a division on
the right of `=` is multiplied across. The lemma is `c ≠ 0 → (a = b / c ↔ a * c = b)`. Note `≠ 0`,
not `0 <`: `(by positivity)` proves either. Placeholders: `(a b c : ℝ) (hc : c ≠ 0)`.

| Before | After |
|---|---|
| `hc : c ≠ 0 ⊢ a = b / c` | `⊢ a * c = b` |
| `h : a = b / c ⊢ G` | `h : a * c = b ⊢ G` |

### A square that is zero

**R11 · `linear_combination k * h`** **closes** an equation `L = R` when `L - R` equals
`k * (lhs of h - rhs of h)` after `ring`. `k` can be a number or an expression; `-h` means `k = -1`,
and several hypotheses combine as `h₁ + 2 * h₂`. Use it to say "this equation is that one,
rearranged". Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `h : 2 * a * b = a ^ 2 + b ^ 2 ⊢ (a - b) ^ 2 = 0` | no goal (`linear_combination -h`) |

Here `(a - b) ^ 2 - 0 = a ^ 2 - 2ab + b ^ 2 = -(2ab - (a ^ 2 + b ^ 2))`, hence `-h`.

**R12 · `pow_eq_zero_iff`** changes the **context** (inside a `have`): a power that is `0` has base
`0`. The lemma is `n ≠ 0 → (a ^ n = 0 ↔ a = 0)`; `two_ne_zero : 2 ≠ 0` supplies the side condition and
`.mp` takes the `→` direction. Placeholders: `(e : ℝ)`.

| Before | After `have he : e = 0 := (pow_eq_zero_iff two_ne_zero).mp h` |
|---|---|
| `h : e ^ 2 = 0 ⊢ G` | `he : e = 0 ⊢ G` |

**W4: equality at the top forces the point.** From `h : y * (6 - y) = 9`: R11 gives `hsq`, R12 gives
`hlin`, and `linarith` finishes:

```lean-goal
⊢ y = 3
```

The goal stays `y = 3` throughout; the context gains `hsq : (y - 3) ^ 2 = 0`, then `hlin : y - 3 = 0`.

### The other direction

**R13 · `rintro rfl`** changes the **goal and the context**: on a goal `x = e → Q x` it introduces the
equation and substitutes it, so every `x` becomes `e`. `x` must be a local variable. In the
exercise, `x` becomes `(v - p0) / (2 * lam)` and what is left is exactly Part 2.
Placeholders: `(a c : ℝ) (Q : ℝ → Prop) (x : ℝ)`.

| Before | After |
|---|---|
| `h : Q (a / c), x : ℝ ⊢ x = a / c → Q x` | `h : Q (a / c) ⊢ Q (a / c)` |

---

## Traps

- **The proof starts with `by`.** Each theorem ends in `:=` and the hole `sorry` is on the next line.
  Replace `sorry` with `by` followed by the tactics. Without `by`, Lean reads the first tactic as a
  term: "Unknown identifier `intro`" (or `simp`).
- **A FAIL with no Lean error in sight: run `./check -v lean M356`.** On a failure `./check lean M356`
  prints only the last 25 lines, which are the checker's own probe output (`#print axioms`, elaborated
  definitions); Lean's errors come before them. `-v` shows the whole output.
- **`simp` alone does not finish Part 1.** It stops at `2⁻¹ * (… (x + σ) … + … (x + -σ) …)`: the `σ`
  terms cancel only after multiplying out, which is `ring`'s job. And `simp` must be given every
  name: without `sgn` it stops at `σ * sgn true` and `σ * sgn false`, which `ring` cannot evaluate.
- **`nlinarith` needs the hint and a goal without `/`.** On Part 2's closed forms it fails without
  `sq_nonneg …`, and it still fails with the hint while `/ (4 * lam)` is in the goal: clear the
  division first with `le_div_iff₀` (R4).
- **`field_simp` needs `lam ≠ 0`.** Real division by `0` is `0`, so `hstar` is false at `lam = 0`.
  `hlam : 0 < lam` in the context is enough for `field_simp`; `le_div_iff₀` and `eq_div_iff` take the
  fact as an argument, `(by positivity)` (R5).
- **`le_div_iff₀` wants `0 < c`, `eq_div_iff` wants `c ≠ 0`.** `(by positivity)` proves both, but a
  hand-written `hlam` of the wrong shape does not fit.
- **`hstar` must be proved in each proof that uses it.** A `have` lives in one proof; Part 3 repeats it
  (or prove it once as your own lemma outside the spec).
- **Rewrite with `hstar` before `expProfit_eq`.** `rw [expProfit_eq]` rewrites one `expProfit` per
  use (the first it finds), so `rw [expProfit_eq, expProfit_eq]` also rewrites the `x*` side, and then
  `rw [hstar]` fails: "Did not find an occurrence of the pattern `expProfit lam p0 σ v ((v - p0) / (2 *
  lam))`". Write `rw [hstar, expProfit_eq, …]`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| expand the coin average | `simp [expProfit, E, profit, price, noise, sgn]` | R1, R2 |
| finish after `simp` | `ring` | |
| the top value `hstar` | `rw [expProfit_eq]`, `field_simp`, `ring` | R3 |
| `a ≤ b / c` → `a * c ≤ b` | `rw [le_div_iff₀ (by positivity)]` | R4, R5 |
| `a = b / c` → `a * c = b` (goal or `at h`) | `rw [eq_div_iff (by positivity)]` | R10, R5 |
| complete the square | `nlinarith [sq_nonneg (2 * lam * x - (v - p0))]` | R6 |
| split an `↔` | `constructor` | R7 |
| use a `∀` hypothesis or theorem at a point | `h _`, `insider_optimal lam p0 σ v hlam x` | R8 |
| `≤` both ways → `=` | `le_antisymm h1 h2` | R9 |
| an equation rearranged | `linear_combination -heq` | R11 |
| `e ^ 2 = 0` → `e = 0` | `(pow_eq_zero_iff two_ne_zero).mp hsq` | R12 |
| substitute `x = e` | `rintro rfl` | R13 |
| finish a linear goal | `linarith` | |
| start a tactic proof | replace `sorry` with `by` and the tactics | |
| see the state | infoview | |
