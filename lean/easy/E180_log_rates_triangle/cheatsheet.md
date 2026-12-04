# E180 · Triangular arbitrage as a negative log-cycle: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `rw`, `exact` and `↔`. **New here:** Mathlib's
natural logarithm `Real.log` on `ℝ`, and the way the trading topic models currency exchange:

- A **rate** is the number of units of the next currency received for one unit of the current one.
  In general `r i j` is units of currency `j` per unit of currency `i`; here the three rates of the
  cycle USD → EUR → JPY → USD are just named `a`, `b`, `c`. Rates are positive reals and there are no
  fees unless a problem names them.
- Following a cycle multiplies the rates: 1 USD becomes `a * b * c` USD. The round trip is an
  **arbitrage** (a riskless profit) when `1 < a * b * c`.
- The **weight** of an edge with rate `r` is `-Real.log r`, and a cycle's weight is the sum of its
  edge weights. Because `log` turns products into sums, "profitable cycle" becomes "negative cycle",
  which is what a shortest-path algorithm such as Bellman-Ford detects. The arbitrage-cycle medium
  of this topic uses the same weight on `n` currencies.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `Q : Prop` plays the same role for the other side of an `↔`.
- Placeholders are written as Lean binders: `(x y : ℝ)` are real numbers, `(A B : Prop)` statements.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Real.log x` | the natural logarithm of `x : ℝ`. Mathlib defines it for every real (`Real.log 0 = 0`, `Real.log (-x) = Real.log x`), so its lemmas carry side conditions such as `x ≠ 0` or `0 ≤ x` |
| `a * b * c` | `(a * b) * c`: `*` groups to the left, so the outer product is `(a * b)` times `c` |
| `-Real.log a + -Real.log b` | the sum of two edge weights; `-` binds tighter than `+` |
| `A ↔ B` | `A` holds exactly when `B` holds: two implications, `A → B` and `B → A` |
| `x ≠ 0` | `¬ (x = 0)`, the side condition of `Real.log_mul` |
| `hx.ne'` | the proof of `x ≠ 0` obtained from `hx : 0 < x` (R4) |
| `case mp`, `case mpr` | after `constructor` on `↔`: the `→` direction (`mp`) and the `←` direction (`mpr`) |

---

## Part 1 · `arbitrage_iff_negative_log_cycle`

Statement: for positive rates `a b c : ℝ`, `1 < a * b * c ↔ -Real.log a + -Real.log b + -Real.log c < 0`.
The left side is about a product, the right side about a sum of logs. The plan: move the left side into
logs (R1, R2), split the log of the product into three logs (R3, R4), then both sides are linear in the
three numbers `Real.log a`, `Real.log b`, `Real.log c`, and `linarith` finishes each direction (R5–R7).

### From a product of rates to a sum of logs

**R1 · `rw [← Real.log_pos_iff]`** changes the **goal list**. The lemma is
`Real.log_pos_iff : 0 ≤ x → (0 < Real.log x ↔ 1 < x)`: `rw` rewrites with an `↔` the same way as with an
`=`, and `←` uses it right to left, so `1 < x` becomes `0 < Real.log x`. The hypothesis `0 ≤ x` is added as
a side goal. Write `rw [← Real.log_pos_iff (by positivity)]` to close it on the spot (R2).
Placeholders: `(x : ℝ) (Q : Prop)`.

| Before | After |
|---|---|
| `⊢ 1 < x ↔ Q` | `⊢ 0 < Real.log x ↔ Q`, `⊢ 0 ≤ x` |

**R2 · `positivity`** **closes** a goal `0 ≤ e`, `0 < e` or `e ≠ 0` when `e` is built from pieces it knows
are positive: numerals, squares, and atoms `x` with a hypothesis `hx : 0 < x` in the context. Products of
positive atoms qualify. Placeholders: `(x y z : ℝ)` with `hx : 0 < x`, `hy : 0 < y`, `hz : 0 < z`.

| Before | After |
|---|---|
| `hx : 0 < x, hy : 0 < y, hz : 0 < z ⊢ 0 ≤ x * y * z` | no goals |
| `hx : 0 < x, hy : 0 < y ⊢ x * y ≠ 0` | no goals |

**R3 · `rw [Real.log_mul]`** changes the **goal list**. The lemma is
`Real.log_mul : x ≠ 0 → y ≠ 0 → Real.log (x * y) = Real.log x + Real.log y`. Without arguments, `rw` adds
the two side goals `x ≠ 0` and `y ≠ 0`. Give the proofs as arguments, `rw [Real.log_mul hx hy]`, and none
is left. Each rewrite splits **one** product, the outermost one inside `Real.log (…)`.
Placeholders: `(x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (Real.log (x * y))` | `⊢ P (Real.log x + Real.log y)`, `⊢ x ≠ 0`, `⊢ y ≠ 0` |

**R4 · `hx.ne'`** is a proof term, not a tactic: from `hx : 0 < x` it gives `x ≠ 0` (the lemma
`LT.lt.ne'`). `hx.ne` gives `0 ≠ x` instead, the wrong way round for `Real.log_mul`. Use it as an argument,
`Real.log_mul ha.ne' hb.ne'`. For a product such as `a * b ≠ 0`, write `(by positivity)` (R2).
Placeholders: `(x : ℝ) (hx : 0 < x)`.

| Before | After |
|---|---|
| `hx : 0 < x ⊢ x ≠ 0` | no goals (`exact hx.ne'`) |

**W1 · a two-currency round trip USD → EUR → USD** (guide W1). Rates `x`, `y` with `hx : 0 < x`,
`hy : 0 < y`. R1 with R2 as its argument, then R3 with R4 as its arguments; after the second rewrite both
sides of the `↔` are the same, and `rw` closes the goal by itself.

```lean-goal
⊢ 1 < x * y ↔ 0 < Real.log x + Real.log y
⊢ 0 < Real.log (x * y) ↔ 0 < Real.log x + Real.log y
```

### An `↔` between two inequalities

After the rewrites the goal is `0 < Real.log a + Real.log b + Real.log c ↔ -Real.log a + -Real.log b + -Real.log c < 0`.
The two sides say the same thing up to a sign, but `linarith` proves inequalities, not `↔`. Split first.

**R5 · `constructor`** on `↔` changes the **goal list**: one goal becomes the two implications, named
`mp` and `mpr`. (TACTIC_STATES shows it on `∧`; on `↔` it works the same way.) Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R6 · `intro h`** changes the **goal and the context**: the premise of `A → B` becomes a hypothesis `h`,
and the goal is `B`. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A → B` | `h : A ⊢ B` |

**R7 · `linarith`** **closes** a goal `t < 0`, `t ≤ 0`, `t = 0` (or any `<`, `≤`, `=`, `False`) that follows
from the hypotheses by adding up linear inequalities. Anything non-linear, such as `Real.log u`, counts as
an unknown number, so `Real.log (u * v)` and `Real.log u + Real.log v` are unrelated to it: split the
logs (R3) before calling it. Placeholders: `(u v : ℝ)`.

| Before | After |
|---|---|
| `h : 0 < Real.log u + Real.log v ⊢ -Real.log u + -Real.log v < 0` | no goals |

**W2 · both directions at once** (guide W2) on `u + v < 0 ↔ 0 < -u + -v`: `constructor`, then
`all_goals intro h`, then `all_goals linarith`. In one line that is `constructor <;> intro h <;> linarith`:
`<;>` runs the next tactic on every goal the previous one produced. The states after `constructor` and
after the `intro`s:

```lean-goal
⊢ u + v < 0 → 0 < -u + -v
⊢ 0 < -u + -v → u + v < 0
⊢ 0 < -u + -v
⊢ u + v < 0
```

---

## Traps

- `rw [Real.log_mul ha.ne' hb.ne']` as the first log rewrite fails ("Did not find an occurrence of the
  pattern Real.log (a * b)"): the goal holds `Real.log (a * b * c)`, which is `Real.log ((a * b) * c)`.
  Split the outer product first, with `x := a * b` and `y := c`.
- `rw [Real.log_pos_iff …]` without `←` fails: it looks for `0 < Real.log ?x`, and the goal has `1 < …`.
- `positivity` does not look inside `∀` hypotheses or guess: with no `0 < a` in the context it fails with
  "failed to prove positivity/nonnegativity/nonzeroness".
- `linarith` directly on the `↔` fails ("linarith failed to find a contradiction"): split it with
  `constructor` and `intro` first (R5, R6).
- `constructor <;> intro h <;> linarith` right after R1, without R3, fails: `Real.log (a * b * c)` is one
  unknown to `linarith`, unrelated to `Real.log a`, `Real.log b`, `Real.log c`.
- Bare `simp` does not close the theorem: it stops at `1 < a * b * c ↔ -Real.log a < Real.log c + Real.log b`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `1 < x` → `0 < Real.log x` | `rw [← Real.log_pos_iff (by positivity)]` | R1, R2 |
| `0 ≤ x * y * z`, `x * y ≠ 0` from `0 < x`, … | `positivity` | R2 |
| `Real.log (x * y)` → `Real.log x + Real.log y` | `rw [Real.log_mul hx hy]` | R3 |
| `x ≠ 0` from `hx : 0 < x` | `hx.ne'` | R4 |
| `Real.log (a * b * c)` → three logs | outer product first: `rw [Real.log_mul _ _, Real.log_mul _ _]` | R3, R4, W1 |
| split `A ↔ B` | `constructor` | R5 |
| assume the premise of `A → B` | `intro h` | R6 |
| linear goal from hypotheses | `linarith` | R7 |
| both directions of an `↔` | `constructor <;> intro h <;> linarith` | W2 |
| see the state | infoview | |
