# M353 · Arbitrage cycles, -log weights and consistent prices: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033: `List`, `induction`, `have`), `ring` (E034), `linarith`
(E035), and E180 (`Real.log_mul`, `Real.log_pos_iff`, `hx.ne'` on three fixed rates). **New here:** a
recursive function along a walk whose start vertex changes at every step; induction that lets the start
vary; a helper fact proved for every walk and then specialised to a closed one; keeping the last vertex
fixed with `l ++ [k]`. The trading notions (all rates and prices are positive reals, no fees):

- **rate** `r a b`: units of currency `b` received for one unit of currency `a`. Currencies are
  numbered `0, …, n-1`, the elements of `Fin n`.
- **walk** `i → js`: start with currency `i`, then convert into each currency of the list `js` in
  order. `walkRate r i js` is the product of the edge rates: 1 unit of `i` becomes `walkRate r i js`
  units of the last currency. The empty walk has rate `1`.
- **closed walk** `js ++ [i]`: the walk ends where it started.
- **arbitrage**: a closed walk with `1 < walkRate r i (js ++ [i])`, so a round trip turns 1 unit into
  more than 1 unit, with no risk.
- **-log weight** `-Real.log (r a b)`: the weight of the edge `a → b`; `walkCost w i js` adds the edge
  weights `w a b` along the walk. Since `log` turns products into sums, an arbitrage is a negative cycle,
  which a shortest-path algorithm such as Bellman-Ford finds.
- **consistent prices** `π`: `π a > 0` is the value of one unit of `a` in a common unit (a *numeraire*,
  such as gold). Consistency, `r a b * π b ≤ π a`, says that one conversion never gains value; then no
  sequence of conversions does either.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`/`exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `Q : Prop` plays the same role for the other side of an `↔`.
- Placeholders are written as Lean binders. `{α : Type}` is any type; here it plays the currency type
  `Fin n`, and `List α` a walk.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin n` | the currencies `0, …, n-1` |
| `r : Fin n → Fin n → ℝ`, `r a b` | the rate table, and the rate of the edge `a → b` |
| `walkRate r i js` | the product of the rates along `i → js` |
| `walkCost (fun a b => -Real.log (r a b)) i js` | the sum of the `-log` weights along `i → js` |
| `j :: js` | the list with first currency `j`, then `js` |
| `js ++ [i]` | the list `js` followed by `i`: a walk that ends at `i` |
| `x :: xs ++ [k]` | how Lean prints `(x :: xs) ++ [k]`; it is NOT `x :: (xs ++ [k])` until R10 |
| `Real.log x` | the natural logarithm; Mathlib sets `Real.log 0 = 0` and `Real.log (-x) = Real.log x`, so the lemmas need `x ≠ 0` or `0 ≤ x` |
| `ih : ∀ (i : Fin n), …` | the induction hypothesis, for EVERY start currency (R1) |
| `i✝`, `js✝` | an older variable that a newer one of the same name hides; rename your `∀` binders to avoid it |
| `case nil`, `case cons` | the goals for the empty walk and for `j :: js` |

---

## Part 1 · `arbitrage_iff_negative_cycle`

Statement: for positive rates and any closed walk `i → js ++ [i]`,
`1 < walkRate r i (js ++ [i]) ↔ walkCost (fun a b => -Real.log (r a b)) i (js ++ [i]) < 0`. In words: a
round trip is an arbitrage exactly when its `-log` cost is negative. Prove two facts about every walk
first (its rate is positive; its cost is minus the log of its rate), then rewrite.

### Induction along a walk

**R1 · `induction l generalizing i with | nil => ?_ | cons x xs ih => ?_`** changes the **goal list and
the context**. The walk `i → x :: xs` continues as the walk `x → xs`, which starts somewhere else, so the
induction hypothesis must hold for every start. `generalizing i` gives exactly that. Placeholders:
`{α : Type} (P : α → List α → Prop) (l : List α) (i : α)`.

| Before | After |
|---|---|
| `l : List α, i : α ⊢ P i l` | `i : α ⊢ P i []`, `ih : ∀ (i : α), P i xs, i : α ⊢ P i (x :: xs)` |

**R2 · `simp only [f]`** changes the **goal**: it rewrites `f i []` or `f i (j :: js)` with the
matching clause of the recursive definition `f`. It unfolds only when the list is literally `[]` or
`_ :: _` (for `l ++ [k]`, first R10). In the exercise `simp only [walkCost, walkRate]` unfolds both at
once, and the weight `(fun a b => -Real.log (r a b)) a b` is reduced to `-Real.log (r a b)` on the way.
Placeholders: `(h : ℕ → ℤ) (i j : ℕ) (js : List ℕ)` with the guide's `climb`.

| Before | After |
|---|---|
| `⊢ P (climb h i (j :: js))` | `⊢ P (h j - h i + climb h j js)` |

**R3 · `simp [f]`** **closes** a `nil` case: it unfolds `f` at `[]` and finishes the numbers. It knows
`Real.log_one : Real.log 1 = 0` and `neg_zero : -0 = 0`, so `0 = -Real.log 1` closes too.
Placeholders: `(g : ℕ → ℝ)` with the guide's `growth` and `logGrowth`.

| Before | After |
|---|---|
| `⊢ 0 < growth g []` | no goal |
| `⊢ logGrowth g [] = Real.log (growth g [])` | no goal |

**R4 · `exact mul_pos ha hb`** **closes** `0 < a * b`. The lemma is `mul_pos : 0 < a → 0 < b → 0 < a * b`.
In the exercise `ha` is `hr a b` and `hb` is the induction hypothesis at the new start, `ih b`.
`positivity` cannot do this step: it does not look inside `walkRate`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `ha : 0 < a, hb : 0 < b ⊢ 0 < a * b` | no goal |

### Logs

**R5 · `rw [Real.log_mul hx hy]`** changes the **goal**: `Real.log (x * y)` becomes
`Real.log x + Real.log y`. The lemma is
`Real.log_mul : x ≠ 0 → y ≠ 0 → Real.log (x * y) = Real.log x + Real.log y`. In the exercise the two
proofs are `(hr a b).ne'` and `(hpos b l).ne'` (R6). Placeholders: `(x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0)`.

| Before | After |
|---|---|
| `⊢ P (Real.log (x * y))` | `⊢ P (Real.log x + Real.log y)` |

**R6 · `(hf a).ne'`** is a **term**: from a proof of `0 < f a` it makes a proof of `f a ≠ 0` (lemma
`LT.lt.ne'`; `.ne` without the prime would give `0 ≠ f a`). It works on any term proving `0 < _`, such
as `hpos b l`. Placeholders: `(f : ℕ → ℝ) (hf : ∀ a, 0 < f a) (a : ℕ)`.

| Before | After |
|---|---|
| `hf : ∀ (a : ℕ), 0 < f a ⊢ f a ≠ 0` | no goal |

**R7 · `rw [neg_lt_zero]`** changes the **goal**: `-x < 0` becomes `0 < x`. The lemma is
`neg_lt_zero : -a < 0 ↔ 0 < a`; `rw` rewrites with an `↔` as with an `=`. Placeholders: `(x : ℝ) (Q : Prop)`.

| Before | After |
|---|---|
| `⊢ Q ↔ -x < 0` | `⊢ Q ↔ 0 < x` |

**R8 · `rw [Real.log_pos_iff hx]`** changes the **goal**: `0 < Real.log x` becomes `1 < x`. The lemma is
`Real.log_pos_iff : 0 ≤ x → (0 < Real.log x ↔ 1 < x)` (E180 used it right to left). If the rewrite makes
the two sides of an `↔` the same, `rw` closes the goal by itself. Placeholders: `(x : ℝ) (hx : 0 ≤ x)`.

| Before | After |
|---|---|
| `hx : 0 ≤ x ⊢ 1 < x ↔ 0 < Real.log x` | no goal |

**R9 · `(hf a).le`** is a **term**: from a proof of `0 < f a` it makes a proof of `0 ≤ f a` (lemma
`LT.lt.le`). In the exercise: `(hpos i _).le` for R8's side condition, `(hr a b).le` for R12's.
Placeholders: `(f : ℕ → ℝ) (hf : ∀ a, 0 < f a) (a : ℕ)`.

| Before | After |
|---|---|
| `hf : ∀ (a : ℕ), 0 < f a ⊢ 0 ≤ f a` | no goal |

**W1: a product along a list, and its log.** `growth g (t :: ts) = g t * growth g ts` and
`logGrowth g (t :: ts) = Real.log (g t) + logGrowth g ts`, with `hg : ∀ t, 0 < g t`. First
`have hpos : ∀ l, 0 < growth g l` by induction (R1, R3, then R2 and R4). Then the induction for the
identity; after R2 the `cons` goal is

```lean-goal
⊢ Real.log (g t) + logGrowth g ts = Real.log (g t * growth g ts)
```

and `rw [ih, Real.log_mul (hg t).ne' (hpos ts).ne']` (R5, R6) makes both sides equal. The exercise's
walk adds one thing: the start changes at each step, so the induction needs `generalizing` (R1).

---

## Part 2 · `consistent_prices_no_arbitrage`

Statement: if `0 < π a` and `r a b * π b ≤ π a` for all `a b`, then every closed walk has
`walkRate r i (js ++ [i]) ≤ 1`. The induction cannot run on `js ++ [i]` with `i` at both ends, because
the cons case moves the start and keeps the end. So prove, for a FIXED last currency `k` and every start
`a`, that `walkRate r a (l ++ [k]) * π k ≤ π a`: converting along the walk never gains value. Then take
`k = a = i` and cancel `π i`.

### A walk with a fixed last step

**R10 · `simp only [List.cons_append]`, `simp only [List.nil_append]`** change the **goal**: they move
the `++ [k]` inside, so the list is `[]` or `_ :: _` and R2 can unfold the definition.
`List.cons_append : x :: xs ++ ys = x :: (xs ++ ys)` and `List.nil_append : [] ++ ys = ys`.
Placeholders: `{α : Type} (x k : α) (xs : List α) (P : List α → Prop)`.

| Before | After |
|---|---|
| `⊢ P (x :: xs ++ [k])` | `⊢ P (x :: (xs ++ [k]))` |
| `⊢ P ([] ++ [k])` | `⊢ P [k]` |

**R11 · `mul_one`** changes the **goal**: `a * 1` becomes `a` (the empty walk's rate `1` at the end of
`walkRate r a [k] = r a k * 1`). Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (a * 1 * b)` | `⊢ P (a * b)` |

### Inequalities with products

**R12 · `mul_le_mul_of_nonneg_left hbc ha`** is a **term**: it multiplies the inequality `hbc : b ≤ c`
by `a ≥ 0` on the left. The lemma is `mul_le_mul_of_nonneg_left : b ≤ c → 0 ≤ a → a * b ≤ a * c`. In the
exercise `hbc` is `ih b` and `ha` is `(hr a b).le` (R9). Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `hbc : b ≤ c, ha : 0 ≤ a ⊢ a * b ≤ a * c` | no goal |

**R13 · `linarith` with products** **closes** a goal that is a sum of hypotheses times constants.
Before it adds things up it multiplies out and sorts every product, so `a * (b * c)` and `a * b * c` are
the same unknown (a *monomial*). It never multiplies two facts together: the product `r a b * (… )`
must already be in a hypothesis (R12). Placeholders: `(a b c d e : ℝ)`.

| Before | After |
|---|---|
| `h1 : a * (b * c) ≤ a * d, h2 : a * d ≤ e ⊢ a * b * c ≤ e` | no goal |

**R14 · `(mul_le_iff_le_one_left hb).mp h`** is a **term**: it cancels a positive factor. The lemma is
`mul_le_iff_le_one_left : 0 < b → (a * b ≤ b ↔ a ≤ 1)`, and `.mp` uses the `↔` left to right.
Placeholders: `(a b : ℝ) (hb : 0 < b) (h : a * b ≤ b)`.

| Before | After |
|---|---|
| `hb : 0 < b, h : a * b ≤ b ⊢ a ≤ 1` | no goal |

**W2: a hike to a fixed hill.** `climb h i (j :: js) = (h j - h i) + climb h j js` is the height
climbed from hill `i` through `js`. With the last hill `k` fixed and the start generalised (R1), the
`cons` goal reads

```lean-goal
⊢ climb h i (j :: js ++ [k]) = h k - h i
```

R10 and R2 turn it into `h j - h i + climb h j (js ++ [k]) = h k - h i`; `rw [ih j]` gives

```lean-goal
⊢ h j - h i + (h k - h j) = h k - h i
```

and `ring` closes it. In the `nil` case R10 and R2 leave `h k - h i + 0 = h k - h i`, also closed by
`ring`.

**W3: a two-currency round trip.** Rates `x` (B per A) and `y` (A per B), consistent prices
`hAB : x * pB ≤ pA` and `hBA : y * pA ≤ pB`. Multiply `hBA` by `x ≥ 0` (R12 with R9) to get
`h1 : x * (y * pA) ≤ x * pB`; then `linarith` (R13) gives `h2 : x * y * pA ≤ pA`, and R14 with
`0 < pA` gives

| Before | After |
|---|---|
| `h2 : x * y * pA ≤ pA ⊢ x * y ≤ 1` | no goal |

---

## Traps

- **The proof starts with `by`.** Each theorem ends in `:=` and the hole `sorry` is on the next line.
  Replace `sorry` with `by` followed by the tactics. Without `by`, Lean reads `have` or `induction` as a
  term: "Unknown identifier `induction`".
- **A FAIL with no Lean error in sight.** On a failure `./check lean M353` prints only the last 25
  lines, which are the checker's own probe output, and Lean's errors come before them. Run
  `./check -v lean M353` to see them.
- **Induction on the closed walk is stuck.** `induction js` on the theorem itself fails: in the cons case
  the walk starts at `j`, but the statement wants it to end at `i` = its start. Prove the facts for every
  walk and every start first (`hpos`, `hlog`, `key`), then specialise.
- **No `generalizing`.** Without it, `ih` is about the walk from the old start, but the cons goal needs
  the walk from `b` (R1).
- **`positivity` does not see inside `walkRate`.** It knows `0 < r a b` only if that exact term is a
  hypothesis, and it never unfolds a recursive definition. Prove `hpos` by induction (R4).
- **`Real.log` is total: `Real.log 0 = 0` and `Real.log (-x) = Real.log x`.** So `Real.log_mul` needs
  `x ≠ 0` and `y ≠ 0` (because of `log 0 = 0`), and `Real.log_pos_iff` needs `0 ≤ x` (otherwise
  `Real.log (-2) = Real.log 2 > 0` while `-2 < 1`). Supply them from `hr` and `hpos` with `.ne'` and
  `.le` (R6, R9).
- **`walkRate r a (l ++ [k])` does not unfold.** `simp only [walkRate]` needs `[]` or `_ :: _`; move
  `++ [k]` inside first (R10). `x :: xs ++ [k]` is printed without brackets but means `(x :: xs) ++ [k]`.
- **Shadowed names.** `have hpos : ∀ (i : Fin n) (js : List (Fin n)), …` followed by `intro i js`
  hides the theorem's own `i js` (they show as `i✝ js✝`). It still works, but naming the binders
  `a l` keeps the infoview readable.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact for every walk, inside a proof | `have hpos : ∀ (a : Fin n) (l : List (Fin n)), … := by intro a l; …` | |
| induction along a walk, any start | `induction l generalizing a with \| nil => … \| cons b l ih => …` | R1 |
| unfold one clause of `walkRate`/`walkCost` | `simp only [walkCost, walkRate]` | R2 |
| close a `nil` case | `simp [walkCost, walkRate]` | R3 |
| `0 < x * y` from `0 < x`, `0 < y` | `exact mul_pos (hr a b) (ih b)` | R4 |
| log of a product | `rw [Real.log_mul hx hy]` | R5 |
| `x ≠ 0` from `0 < x` | `(hr a b).ne'` | R6 |
| `-x < 0` → `0 < x` | `rw [neg_lt_zero]` | R7 |
| `0 < Real.log x` → `1 < x` | `rw [Real.log_pos_iff hx]` | R8 |
| `0 ≤ x` from `0 < x` | `(hpos i _).le` | R9 |
| move `++ [k]` inside | `simp only [List.cons_append]` / `[List.nil_append]` | R10 |
| `x * 1` → `x` | `mul_one` | R11 |
| multiply an inequality by `a ≥ 0` | `mul_le_mul_of_nonneg_left h ha` | R12 |
| add up linear facts about products | `linarith` | R13 |
| `a * b ≤ b`, `0 < b` → `a ≤ 1` | `(mul_le_iff_le_one_left hb).mp h` | R14 |
| close an identity | `ring` | |
| start a tactic proof | replace `sorry` with `by` and the tactics | |
