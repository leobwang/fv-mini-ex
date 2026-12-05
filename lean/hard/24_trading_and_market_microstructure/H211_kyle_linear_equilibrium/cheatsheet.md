# H211 · Kyle's one-period linear equilibrium: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033: `intro`, `have`, `rw`, `simp`, `exact`), plus `ring`
(E034) and `linarith` (E035). M356 (the insider's best response to a FIXED `lam`) is the medium this
problem builds on: it introduced `field_simp`, `le_div_iff₀`, `nlinarith [sq_nonneg …]`,
`le_antisymm` and `pow_eq_zero_iff`. **New here:** using a `∀` optimality hypothesis at points you
choose, clearing denominators inside a hypothesis (`field_simp at h`, also on `≤`),
`linear_combination` for `≤`, square roots (`Real.sqrt_eq_iff_mul_self_eq`, `Real.sq_sqrt`),
taking an `↔` theorem apart with `rintro`/`obtain` and `rfl`, and comparing two equilibria through
their closed forms (`Real.sqrt_lt_sqrt`, `div_lt_div_of_pos_right`/`_left`). The trading notions (all
over `ℝ`):

- **Kyle model**: one batch auction. An **insider** who knows the asset's value trades against
  **noise traders** (who trade for reasons unrelated to the value) through a **market maker** who
  sees only the total order flow and sets the price.
- **value** `v`: what one unit is worth once the information is public. Before trading the market
  believes `v` has mean `p0` (the **prior price**) and variance `S0` (the **prior variance**,
  written `S0` because `Σ` is reserved in Lean).
- **surprise** `a = v - p0`: what the insider knows that the market does not.
- **noise order** `u`: mean `0`, standard deviation `σu`. Its variance `σu ^ 2` is how much
  camouflage the insider has.
- **linear strategy** `x = β * a`: the insider trades `β` units per unit of surprise.
- **price impact** `lam` (written `lam` because `λ` is reserved): the clearing price is
  `p0 + lam * (x + u)`.
- **expected profit** `profit lam a x = x * (a - lam * x)`: what the order `x` earns on average
  given the surprise `a`, with `E[u] = 0` folded in. The insider's **best response** to `lam` makes
  `β * a` the best order for EVERY `a`.
- **market-maker efficiency** `mmEff`: the price equals the expected value given the order flow.
  For Gaussian `v, u` that makes `lam = Cov(v, x + u) / Var(x + u) = β * S0 / (β ^ 2 * S0 + σu ^ 2)`.
  This formula is frozen in the spec (it is a theorem about Gaussians, not proved here).
- **linear equilibrium** `IsEq`: `lam > 0`, the insider best-responds to `lam`, and the market
  maker's `lam` is efficient for `β`. Each side's choice is right given the other's: a fixed point.
- **ex-ante profit** `exAnteProfit`: the insider's profit averaged over the surprise too, using
  `E[a ^ 2] = S0`.
- **posterior variance** `postVar`: how uncertain `v` still is after the order flow is seen. (3)
  says half of the prior uncertainty is revealed by trading, whatever `S0` and `σu` are.
- **comparative statics** (4): compare two markets, each in equilibrium, that differ in one
  parameter. More private information (`S0' > S0`) makes the market maker more careful
  (`lam' > lam`); more noise (`σu' > σu`) gives the insider cover, so `lam' < lam`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`/`exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `G : Prop` is a goal the entry does not care about; `hg` is
  only there to close it.
- Placeholders are written as Lean binders: `(a b c : ℝ)` are real numbers, `(Q : ℝ → ℝ → Prop)` is
  a statement about two real numbers, `(s : Set ℝ)` is a set of reals.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `√S0` | `Real.sqrt S0`, the nonnegative square root; Lean prints `Real.sqrt x` as `√x` |
| `∀ (a x : ℝ), profit lam a x ≤ profit lam a (β * a)` | the insider best-responds: for every surprise `a`, no order `x` beats `β * a` |
| `IsEq S0 σu β lam`, `mmEff S0 σu β lam` | the spec's named `∧` and equation; `rintro`/`refine ⟨…⟩` see through `IsEq`, `unfold`/`rw` open `mmEff` |
| `2 - 1`, `2 ^ 2` | numerals `field_simp` leaves unevaluated; `linarith`, `ring` and `linear_combination` read them fine |
| `1 / (2 * lam)` | the best order when `a = 1`; real division (`0` if `lam = 0`, hence `0 < lam` everywhere) |
| `S0'`, `σu'`, `β'`, `lam'` | the second market in (4); the prime is part of the name |
| `h : IsEq S0 σu β (√S0 / (2 * σu))` | after `obtain ⟨-, rfl⟩` the variable `lam` is gone everywhere, also inside `h` |
| `case mp`, `case mpr` | the `→` and `←` halves of an `↔` after `constructor` |
| `case left`, `case right` | the two halves of an `∧` after `constructor` |
| `hb`, `h4`, `hs`, `e` | your own `have` names (any names work) |

---

## Part 1 · `best_response_slope` (milestone 1)

Statement: if `0 < lam` and `β * a` is a best response for every `a`, then `2 * lam * β = 1`. You do
not need every `a`: at `a = 1` the parabola `x * (1 - lam * x)` has its top at `x = 1 / (2 * lam)`,
with value `1 / (4 * lam)`. The order `β` must do at least as well, and

  `1 / (4 * lam) ≤ β * (1 - lam * β)`  ⟺  `(2 * lam * β - 1) ^ 2 ≤ 0`

(multiply by `4 * lam > 0`). A square that is `≤ 0` is `0`, so `2 * lam * β = 1`: the best response
is unique, and optimality pins the slope.

### Using the optimality hypothesis

**R1 · `have h1 := h t s`** changes the **context**: a hypothesis `h : ∀ y z, Q y z` applied to the
points `t, s` you choose is a proof of `Q t s`. A theorem works the same way: in Part 5,
`best_response_slope lam β hlam hopt` is milestone 1 at `lam, β` with its two hypotheses. With `_`
Lean finds an argument from the expected type. Placeholders: `(Q : ℝ → ℝ → Prop) (t s : ℝ)`.

| Before | After |
|---|---|
| `h : ∀ (y z : ℝ), Q y z ⊢ G` | `h1 : Q t s ⊢ G` |

**R2 · `simp only [d] at h`** changes the **context**: the name `d` inside `h` is replaced by its
body. In the exercise `d` is `profit`. The guide's `triple y := 3 * y` stands in for it.
Placeholders: `(y : ℝ) (P : ℝ → Prop)`.

| Before | After |
|---|---|
| `h : P (triple y) ⊢ G` | `h : P (3 * y) ⊢ G` |

**R3 · `field_simp at h`** changes the **context**: every `/` in `h` is multiplied out. On an
**inequality** it multiplies by the denominators, which is only allowed when they are positive, so it
needs `hc : 0 < c` in the context. With only `c ≠ 0` it leaves a division behind. On an
**equation** `c ≠ 0` is enough, but every denominator must be known nonzero. Placeholders:
`(c y : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `hc : 0 < c, h : 3 / (2 * c) ≤ y * (1 - c) ⊢ G` | `h : 3 ≤ 2 * c * y * (1 - c) ⊢ G` |
| `hc : 0 < c, h : y = 2 / (c + 1 / c) ⊢ G` | `h : y * (c ^ 2 + 1) = 2 * c ⊢ G` |

### A square that is at most zero

**R4 · `linear_combination k * h`** **closes** a goal `L ≤ R` or `L = R` that is `h` rearranged. It
checks with `ring` that `(L - R) - k * (lhs of h - rhs of h)` is `0` (for `≤`, that it is `≤ 0`, with
`k ≥ 0`). `k = 1` is written `linear_combination h`, `k = -1` is `-h`, and `k` may be any
expression, e.g. `(-S0 / 2) * hb`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `h : a ^ 2 + b ^ 2 ≤ 2 * a * b ⊢ (a - b) ^ 2 ≤ 0` | no goal (`linear_combination h`) |
| `h : a * b = 1 ⊢ 3 - 3 * a * b = 0` | no goal (`linear_combination (-3) * h`) |

**R5 · `le_antisymm h (sq_nonneg e)`** changes the **context** (inside a `have`): a square that is
`≤ 0` is `0`. `sq_nonneg e : 0 ≤ e ^ 2` and `le_antisymm : a ≤ b → b ≤ a → a = b`. Placeholders:
`(e : ℝ)`.

| Before | After `have h0 : e ^ 2 = 0 := le_antisymm h (sq_nonneg e)` |
|---|---|
| `h : e ^ 2 ≤ 0 ⊢ G` | `h0 : e ^ 2 = 0 ⊢ G` |

**R6 · `pow_eq_zero_iff`** changes the **context** (inside a `have`): a power that is `0` has base
`0`. The lemma is `n ≠ 0 → (a ^ n = 0 ↔ a = 0)`; `two_ne_zero : 2 ≠ 0` supplies the side condition,
`.mp` takes the `→` direction. Placeholders: `(e : ℝ)`.

| Before | After `have he : e = 0 := (pow_eq_zero_iff two_ne_zero).mp h` |
|---|---|
| `h : e ^ 2 = 0 ⊢ G` | `he : e = 0 ⊢ G` |

**W1: a square hidden in a polynomial bound.** `h : 4 * y ^ 2 + 9 ≤ 12 * y` is
`(2 * y - 3) ^ 2 ≤ 0` rearranged, so it forces `2 * y = 3`: `have h2 : (2 * y - 3) ^ 2 ≤ 0` by
`linear_combination h` (R4), then `have h3 : 2 * y - 3 = 0` from R5 inside R6, and `linarith`. The
goal stays the same throughout:

```lean-goal
⊢ 2 * y = 3
```

In milestone 1 the bound comes from R1 and `field_simp at h1` (R3) first.

---

## Part 2 · `fixed_point` (milestone 2)

Statement: if `0 < S0`, `0 < lam`, `2 * lam * β = 1` and `mmEff S0 σu β lam`, then
`4 * lam ^ 2 * σu ^ 2 = S0`. Put `β = 1 / (2 * lam)` into the efficiency equation:

  `lam = (S0 / (2 * lam)) / (S0 / (4 * lam ^ 2) + σu ^ 2)`  ⟺  `S0 + 4 * lam ^ 2 * σu ^ 2 = 2 * S0`.

**R7 · `field_simp`** changes the **goal**: every `/` is multiplied out, and the goal is **closed**
when what is left is an identity. It needs each denominator to be nonzero; `0 < c` in the context
is enough. Use it to solve `hb` for `β` (the goal `β = 1 / (2 * lam)` becomes a product, which
`linarith` gets from `hb`), and to check a fact like `2 * (√S0 / (2 * σu)) * (σu / √S0) = 1`.
Placeholders: `(c d y : ℝ) (hc : 0 < c) (hd : 0 < d)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ y = 1 / (3 * c)` | `⊢ y * 3 * c = 1` |
| `hc : 0 < c, hd : 0 < d ⊢ 3 * (c / (3 * d)) * (d / c) = 1` | no goal |

**R8 · `rw [d, h] at h'`** changes the **context**: `rw [d]` unfolds a definition by its defining
equation (this works for a `Prop` such as `mmEff` too), then `rw [h]` with `h : x = e` puts `e` for
every `x` in `h'`. The guide's `Fair c y := y = c / 2` stands in for `mmEff`. Placeholders:
`(c y : ℝ) (hc : c = 4)`.

| Before | After |
|---|---|
| `h' : Fair c y ⊢ G` | `h' : y = 4 / 2 ⊢ G` |

Then `field_simp at hm` (R3, an equation) clears the nested divisions. It must know the denominator
`S0 + 4 * lam ^ 2 * σu ^ 2` is nonzero, which it sees from `hS : 0 < S0`.

---

## Part 3 · `sqrt_identify` (milestone 3)

Statement: if `0 < S0`, `0 < σu`, `0 < lam` and `4 * lam ^ 2 * σu ^ 2 = S0`, then
`√S0 = 2 * lam * σu`. The positive number whose square is `S0` is `√S0`.

**R9 · `rw [Real.sqrt_eq_iff_mul_self_eq hx hy]`** changes the **goal**: `√x = y` becomes
`x = y * y`. The lemma is `0 ≤ x → 0 ≤ y → (√x = y ↔ x = y * y)`; the `0 ≤ y` matters because
`√x` is never negative. Placeholders: `(x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)`.

| Before | After |
|---|---|
| `hx : 0 ≤ x, hy : 0 ≤ y ⊢ √x = y` | `⊢ x = y * y` |

**R10 · `h.le`** is a term: from `h : a < b` it gives `h.le : a ≤ b`. Use it where R9, R18 or R20 want
`0 ≤ x` and you have `hx : 0 < x`: `Real.sqrt_eq_iff_mul_self_eq hS.le …`. Placeholders:
`(a b : ℝ) (h : a < b)`.

**R11 · `(by positivity)`** **closes** a side condition `0 < e`, `0 ≤ e` or `e ≠ 0` when `e` is built
from positive pieces: products, sums, squares, `√`. For a variable it uses a hypothesis such as
`hc : 0 < c`. Write it as the lemma's argument: `Real.sqrt_eq_iff_mul_self_eq hS.le (by positivity)`.
Placeholders: `(c d x : ℝ) (hc : 0 < c) (hd : 0 < d) (hx : 0 < x)`.

| Before | After |
|---|---|
| `hc : 0 < c, hd : 0 < d ⊢ 0 < 2 * c * d` | no goal |
| `hc : 0 < c, hd : 0 < d ⊢ 0 ≤ 2 * c * d` | no goal |
| `hx : 0 < x ⊢ 0 < √x` | no goal |

After R9 the goal is `S0 = 2 * lam * σu * (2 * lam * σu)`, which is `h4` rearranged (R4,
`linear_combination -h4`).

---

## Part 4 · `optimal_of_slope` (milestone 4)

Statement: if `0 < lam` and `2 * lam * β = 1`, then `β * a` is a best response for every `a`. This is
M356's completing the square, with `β * a = a / (2 * lam)`: the best profit is
`a ^ 2 / (4 * lam)` and `a ^ 2 - 4 * lam * x * (a - lam * x) = (2 * lam * x - a) ^ 2 ≥ 0`. First
solve `hb` for `β` (R7, `linarith`), then compute the best profit (`e`, with R2 or `rw`, R7, `ring`).

**R12 · `rw [le_div_iff₀ hc]`** changes the **goal**: a division on the right of `≤` is multiplied
across. The lemma is `0 < c → (a ≤ b / c ↔ a * c ≤ b)`; write `(by positivity)` for `hc`.
Placeholders: `(a b c : ℝ) (hc : 0 < c)`.

| Before | After |
|---|---|
| `hc : 0 < c ⊢ a ≤ b / c` | `⊢ a * c ≤ b` |

**R13 · `nlinarith [sq_nonneg e]`** **closes** a polynomial inequality once it is given the square
`sq_nonneg e : 0 ≤ e ^ 2`. Choose `e` so that `e ^ 2` expands to the difference of the two sides.
Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ 2 * a * b ≤ a ^ 2 + b ^ 2` | no goal (hint `sq_nonneg (a - b)`) |

---

## Part 5 · `kyle_eq_iff`

Statement: for `0 < S0` and `0 < σu`,
`IsEq S0 σu β lam ↔ β = σu / √S0 ∧ lam = √S0 / (2 * σu)`. The equilibrium exists and is unique.
`→`: milestones 1, 2, 3 give `2 * lam * β = 1`, `4 * lam ^ 2 * σu ^ 2 = S0` and
`√S0 = 2 * lam * σu`; rewrite `√S0` in the goal and clear the divisions. `←`: substitute the two
formulas. Then `0 < lam` is positivity, optimality is milestone 4 (its slope fact clears with R7),
and `mmEff` is a computation where `√S0 ^ 2 = S0` is the one non-field step.

**R14 · `constructor` on `↔`** changes the **goal list**: `A ↔ B` becomes `A → B` (case `mp`) and
`B → A` (case `mpr`). Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R15 · `rintro ⟨ha, hb, hc⟩`** changes the **goal and the context**: on a goal `X → G` where `X` is
an `∧` of three parts, even behind a name like `IsEq` or the guide's `Box`, it introduces `X` and
splits it into three hypotheses. Placeholders: `(A B C G : Prop)`.

| Before | After |
|---|---|
| `⊢ Box A B C → G` | `ha : A, hb : B, hc : C ⊢ G` |

**R16 · `rintro ⟨rfl, rfl⟩`** changes the **goal and the context**: on a goal
`x = e₁ ∧ y = e₂ → Q x y` it introduces both equations and substitutes them, so `x` and `y` vanish
and every occurrence becomes `e₁`, `e₂`. In the exercise `β` becomes `σu / √S0` and `lam` becomes
`√S0 / (2 * σu)`. Afterwards there is no `β` or `lam` to name: write `_` where a lemma wants them.
Placeholders: `(c d : ℝ) (Q : ℝ → ℝ → Prop) (x y : ℝ)`.

| Before | After |
|---|---|
| `h : Q (c / 2) (d / 3), x y : ℝ ⊢ x = c / 2 ∧ y = d / 3 → Q x y` | `h : Q (c / 2) (d / 3) ⊢ Q (c / 2) (d / 3)` |

**R17 · `unfold d`** changes the **goal**: the name `d` is replaced by its body. In the exercise:
`unfold mmEff`, `unfold exAnteProfit`, `unfold postVar`. Placeholders: `(y : ℝ) (P : ℝ → Prop)`,
with the guide's `triple`.

| Before | After |
|---|---|
| `⊢ P (triple y)` | `⊢ P (3 * y)` |

**R18 · `rw [Real.sq_sqrt hx]`** changes the **goal**: the square of a root becomes the number. The
lemma is `0 ≤ x → √x ^ 2 = x`. `field_simp` leaves `√S0 ^ 2` alone; this is the step it cannot do.
Placeholders: `(x : ℝ) (hx : 0 ≤ x)`.

| Before | After |
|---|---|
| `hx : 0 ≤ x ⊢ P (√x ^ 2)` | `⊢ P x` |

**W2: a root in a denominator.** From `hx : 0 < x`, `field_simp` (R7) clears `x / √x` (it knows
`√x ≠ 0`) and leaves a square root squared; `rw [Real.sq_sqrt hx.le]` (R18, R10) closes it:

```lean-goal
⊢ x / √x = √x
⊢ x = √x ^ 2
```

In the `←` half of the exercise the same happens: after `unfold mmEff` and `field_simp` the goal is
`S0 + √S0 ^ 2 = 2 * S0`, and R18 then `ring` finish.

---

## Part 6 · `insider_profit_eq`

Statement: at an equilibrium (`h : IsEq S0 σu β lam`, with `0 < S0`, `0 < σu`),
`exAnteProfit S0 β lam = σu * √S0 / 2`. Use Part 5 forward to replace `β` and `lam` by their
formulas, then compute: `β * S0 = σu * √S0` and `lam * β ^ 2 * S0 = σu * √S0 / 2`.

**R19 · `obtain ⟨…⟩ := e`** changes the **context**: it takes a proof `e` of an `∧` apart. `e` can be
a hypothesis, or `(T args).mp h`, the `→` half of an `↔` theorem `T` applied to `h`. In the
pattern, `rfl` substitutes an equation (as in R16) and `-` drops a part you do not need.
Placeholders: `(A B C G : Prop)`; in the other rows `(c x y : ℝ) (A : Prop) (T : A ↔ …) (hA : A)`,
with `R : ℝ → ℝ → Prop` in the second row and `R : ℝ → Prop` in the third.

| Before | After |
|---|---|
| `h : A ∧ B ∧ C ⊢ G` | `ha : A, hb : B ⊢ G` (`obtain ⟨ha, hb, -⟩ := h`) |
| `T : A ↔ x = c / 2 ∧ y = c / 3, hA : A ⊢ R x y` | `⊢ R (c / 2) (c / 3)` (`obtain ⟨rfl, rfl⟩ := T.mp hA`) |
| `T : A ↔ x = c / 2 ∧ y = c / 3, hA : A ⊢ R y` | `⊢ R (c / 3)` (`obtain ⟨-, rfl⟩ := T.mp hA`) |

In the exercise `e` is `(kyle_eq_iff S0 σu β lam hS hσ).mp h`.

After `unfold exAnteProfit` (R17) and `field_simp` (R7) the goal is `S0 * (2 - 1) = √S0 ^ 2`; R18
and `ring` finish.

---

## Part 7 · `posterior_variance_eq`

Statement: at an equilibrium, `postVar S0 β lam = S0 / 2`. No new entries. You do not need the closed
forms, or even `mmEff`: optimality alone gives `2 * lam * β = 1` (milestone 1), and
`S0 - lam * β * S0 - S0 / 2 = (-S0 / 2) * (2 * lam * β - 1)`. Take `h` apart dropping its last part
(R19 with `-`), apply milestone 1 (R1), `unfold postVar` (R17), and `linear_combination` with the
coefficient `-S0 / 2` (R4).

---

## Part 8 · `eq_lam_monotone`

Statement: for `0 < S0` and `0 < σu`, compare an equilibrium `β, lam` at `S0, σu` with an
equilibrium `β', lam'` of a second market. If the second market has more private information
(`S0 < S0'`, same `σu`), then `lam < lam'`; if it has more noise (`σu < σu'`, same `S0`), then
`lam' < lam`. Split the `∧` (`constructor`) and `intro hlt h h'` in each half. Use Part 5 forward
on both markets, keeping only the `lam` equation (R19 with `⟨-, rfl⟩`). For the primed market (1)
needs its own positivity fact, `0 < S0'` or `0 < σu'`, which `linarith` gets from `hlt`. After the
two `obtain`s the goals are

  `√S0 / (2 * σu) < √S0' / (2 * σu)`  and  `√S0 / (2 * σu') < √S0 / (2 * σu)`,

and one division lemma closes each.

**R20 · `Real.sqrt_lt_sqrt`** **closes** `√x < √y` from `0 ≤ x` and `x < y`: the square root is
strictly increasing. Use it as the first argument of R21. Placeholders: `(x y : ℝ) (hx : 0 ≤ x)
(hxy : x < y)`.

| Before | After |
|---|---|
| `hx : 0 ≤ x, hxy : x < y ⊢ √x < √y` | no goal (`exact Real.sqrt_lt_sqrt hx hxy`) |

**R21 · `div_lt_div_of_pos_right`** **closes** `a / c < b / c` from `a < b` and `0 < c`: dividing by
the same positive number keeps the order. Placeholders: `(a b c : ℝ) (hab : a < b) (hc : 0 < c)`.

| Before | After |
|---|---|
| `hab : a < b, hc : 0 < c ⊢ a / c < b / c` | no goal (`exact div_lt_div_of_pos_right hab hc`) |

**R22 · `div_lt_div_of_pos_left`** **closes** `a / b < a / c` from `0 < a`, `0 < c` and `c < b`: the same
positive numerator over a larger denominator is smaller. Note the order: the SMALLER denominator `c`
is on the right of the goal. Placeholders: `(a b c : ℝ) (ha : 0 < a) (hc : 0 < c) (hcb : c < b)`.

| Before | After |
|---|---|
| `ha : 0 < a, hc : 0 < c, hcb : c < b ⊢ a / b < a / c` | no goal (`exact div_lt_div_of_pos_left ha hc hcb`) |

**W3: a root divided by a constant keeps the order.** From `hx : 0 < x` and `hxy : x < y`,
`exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt hx.le hxy) (by norm_num)` (R21 with R20 and R10
inside) closes

```lean-goal
⊢ √x / 5 < √y / 5
```

---

## Traps

- **The proof starts with `by`.** Each theorem ends in `:=` and the hole `sorry` is on the next line.
  Replace `sorry` with `by` followed by the tactics. Without `by`, Lean reads the first tactic as a
  term: "Unknown identifier `constructor`" (or `have`, `intro`).
- **A FAIL with no Lean error in sight: run `./check -v lean H211`.** On a failure `./check lean H211`
  prints only the last 25 lines, which are the checker's own probe output (`#print axioms`, the
  elaborated definitions). Lean's errors come before them. `-v` shows everything.
- **`field_simp at h` on a `≤` needs `0 < lam`, not `lam ≠ 0`.** Multiplying an inequality through
  needs the sign. With only `lam ≠ 0` in the context, milestone 1's `h1` stays as
  `(2 - 1) / lam ≤ …`.
- **`field_simp at hm` needs `hS : 0 < S0`.** In milestone 2 the cleared denominator is
  `S0 + 4 * lam ^ 2 * σu ^ 2`. Without `hS` in the context `field_simp` cannot show it is nonzero,
  and `hm` stays a fraction, `1 = 2 * S0 / (…)`.
- **`field_simp` does not know `√S0 ^ 2 = S0`.** It clears `√S0` from denominators (from `0 < S0`)
  but leaves `√S0 ^ 2`. Finish with `rw [Real.sq_sqrt hS.le]` (R18, R10). `Real.sq_sqrt` wants
  `0 ≤ S0`; `hS` is `0 < S0`, hence `.le`.
- **Milestone 4: get rid of `β` before `nlinarith`.** With `β` still in the goal, even
  `nlinarith [sq_nonneg (2 * lam * x - a)]` fails. The same holds after the closed form `e`, without
  the hint. Substitute `β = 1 / (2 * lam)`, compute the best profit, clear the division (R12), then
  give the square.
- **`rw [hs]` before `field_simp` in Part 5.** `hs : √S0 = 2 * lam * σu` turns the goal's `√S0` into a
  product of positive variables. The first half then clears to `β * 2 * lam = 1`, which is `hb`
  (`linarith`). The second half closes during `field_simp` itself.
- **After `rintro ⟨rfl, rfl⟩` there is no `β` and no `lam`.** They were replaced by their formulas.
  Pass milestone 4 its arguments as `_` (`optimal_of_slope _ _ (by positivity) hb`) and state the
  slope fact with the formulas written out.
- **Part 8: (1) on the primed market needs `0 < S0'` (or `0 < σu'`).** `kyle_eq_iff` asks for the
  positivity of the market it is applied to. Get it first, `have hS' : 0 < S0' := by linarith`
  (from `hS` and `hlt`), or pass `(by linarith)` in its place.
- **Part 8: keep only the `lam` equation.** `obtain ⟨-, rfl⟩ := …` substitutes `lam` and drops the
  `β` equation; `⟨rfl, rfl⟩` also works but is not needed. After the first `obtain`, `lam` no
  longer exists, so the second `obtain` is about `lam'` (and `h'`).
- **Part 8, second half: R22 wants the SMALLER denominator as `c`.** The goal is
  `√S0 / (2 * σu') < √S0 / (2 * σu)`, so `c` is `2 * σu` and `c < b` is `2 * σu < 2 * σu'`
  (`by linarith` from `hlt`).
- **Part 7 does not need Part 5.** Optimality alone fixes `lam * β = 1 / 2`. Taking `h` apart with
  `-` for `mmEff` keeps the proof short.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use the optimality at chosen points | `have h1 := h 1 (1 / (2 * lam))` | R1 |
| unfold a def in a hypothesis | `simp only [profit] at h1` | R2 |
| clear `/` in a hypothesis (`≤` needs `0 < c`) | `field_simp at h1` | R3 |
| a goal that is `h` rearranged (`=` or `≤`) | `linear_combination h`, `linear_combination (-S0 / 2) * hb` | R4 |
| `e ^ 2 ≤ 0` → `e ^ 2 = 0` | `le_antisymm hsq (sq_nonneg _)` | R5 |
| `e ^ 2 = 0` → `e = 0` | `(pow_eq_zero_iff two_ne_zero).mp h0` | R6 |
| clear `/` in the goal; solve for `β` | `field_simp` (then `linarith`) | R7 |
| unfold and substitute in a hypothesis | `rw [mmEff, hβ] at hm` | R8 |
| `√x = y` → `x = y * y` | `rw [Real.sqrt_eq_iff_mul_self_eq hS.le (by positivity)]` | R9 |
| `0 < x` → `0 ≤ x` | `hS.le` | R10 |
| side condition `0 < e`, `e ≠ 0` | `(by positivity)` | R11 |
| `a ≤ b / c` → `a * c ≤ b` | `rw [le_div_iff₀ (by positivity)]` | R12 |
| complete the square | `nlinarith [sq_nonneg (2 * lam * x - a)]` | R13 |
| split an `↔` | `constructor` | R14 |
| take `IsEq` apart | `rintro ⟨hlam, hopt, hm⟩` | R15 |
| substitute two equations | `rintro ⟨rfl, rfl⟩` | R16 |
| unfold a def in the goal | `unfold mmEff` | R17 |
| `√x ^ 2` → `x` | `rw [Real.sq_sqrt hS.le]` | R18 |
| use an `↔` theorem forward | `obtain ⟨rfl, rfl⟩ := (kyle_eq_iff S0 σu β lam hS hσ).mp h` | R19 |
| drop a part | `obtain ⟨hlam, hopt, -⟩ := h`, `obtain ⟨-, rfl⟩ := … .mp h'` | R19 |
| `√x < √y` | `Real.sqrt_lt_sqrt hx hxy` | R20 |
| `a / c < b / c` | `div_lt_div_of_pos_right hab hc` | R21 |
| `a / b < a / c` | `div_lt_div_of_pos_left ha hc hcb` | R22 |
| a positivity fact for the primed market | `have hS' : 0 < S0' := by linarith` | |
| build an `∧` with some parts now | `refine ⟨by positivity, optimal_of_slope _ _ (by positivity) hb, ?_⟩` | |
| finish a linear goal | `linarith` | |
| start a tactic proof | replace `sorry` with `by` and the tactics | |
| see the state | infoview | |
