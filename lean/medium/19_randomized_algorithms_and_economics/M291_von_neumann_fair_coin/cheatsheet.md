# M291 · Von Neumann's fair coin from a biased one: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's discrete distributions (`PMF`) and
their sequencing `PMF.bind`, the number type `ℝ≥0∞` and the way from it to `ℝ`, a loop described by its
fixed-point equation, and `nlinarith`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal** or **context**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- The lemma entries show the step on a goal. In the exercise you apply most of them to a hypothesis `e`: write
  the same tactic with `at e` at the end, as in R2. Then `e` changes and the goal stays.
- Placeholders are written as Lean binders. `{α : Type}` is any type.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ENNReal`, `ℝ≥0∞` | the real numbers `≥ 0` together with `∞`; the type of a PMF's probabilities |
| `⊤` | `∞`, the largest element of `ℝ≥0∞`; `x ≠ ⊤` says that `x` is finite |
| `PMF Bool` | a distribution on `{false, true}`: a coin, not necessarily fair |
| `c true` with `c : PMF Bool` | the probability that `c` shows `true` |
| `PMF.pure a` | the distribution that always gives `a` |
| `c.bind fun a => f a` | draw `a` from `c`, then draw the result from the distribution `f a` |
| `(c.bind f) b` | the probability that this two-stage draw gives `b` |
| `(if a = b then p else PMF.pure a) true` | choose the distribution by the `if`, then take its probability of `true` |
| `∑' (a : Bool), f a` | an infinite sum (`tsum`), here over the two values of `Bool` |
| `x.toReal` | the element `x` of `ℝ≥0∞` as a real number (`∞` becomes `0`) |

---

## Part 1 · `vn_fair`

Statement: if `c true ≠ 0`, `c false ≠ 0` and `vnStep c p = p`, then `p true = 1 / 2`. The hypothesis `hp` is an
equation between two distributions. Its value at `true` is one equation for the unknown number `p true`.

Why `hp` describes the loop: `vnStep c retry` is the output distribution of one round, where "start again" is
replaced by a draw from the distribution `retry`. If `p` is the output distribution of the whole loop, then
starting again also gives `p`. So one round with `retry := p` has the output distribution `p`: `vnStep c p = p`.

R1–R5 make that equation explicit, R6–R14 move everything to `ℝ`, and R15–R16 solve it.

The theorem ends in `:=`, so a tactic proof starts with `by`: replace `sorry` with `by`, and write the tactics
indented below it.

### From distributions to numbers

**R1 · `have e := DFunLike.congr_fun h b`** changes the **context**: equal distributions give `b` equal
probabilities. A `PMF` is a structure that Lean uses as a function; `DFunLike` is the type class for that.
Placeholders: `{β : Type} (p q : PMF β) (b : β) (h : p = q)`, any goal `G`.

| Before | After |
|---|---|
| `h : p = q ⊢ G` | `h : p = q, e : p b = q b ⊢ G` |

**R2 · `rw [d] at e`** changes the **context**: in the hypothesis `e`, a defined name is replaced by its body.
Placeholders: `(c : PMF Bool)`, and `twice`, defined by
`def twice (c : PMF Bool) : PMF Bool := c.bind fun a => c.bind fun b => PMF.pure (a && b)`.

| Before | After |
|---|---|
| `e : P (twice c) ⊢ G` | `e : P (c.bind fun a => c.bind fun b => PMF.pure (a && b)) ⊢ G` |

**R3 · `rw [PMF.bind_apply]`** changes the **goal**. The lemma is `(c.bind f) b = ∑' a, c a * f a b`: add up, over
the first draw `a`, the probability of `a` times the probability that the second stage gives `b`.
Placeholders: `{α β : Type} (c : PMF α) (f : α → PMF β) (b : β)`.

| Before | After |
|---|---|
| `⊢ P ((c.bind f) b)` | `⊢ P (∑' (a : α), c a * (f a) b)` |

**R4 · `rw [tsum_bool]`** changes the **goal**: a sum over `Bool` becomes two terms, `false` first.
Placeholders: `(f : Bool → ENNReal)`.

| Before | After |
|---|---|
| `⊢ P (∑' (a : Bool), f a)` | `⊢ P (f false + f true)` |

**R5 · `simp`** changes the **goal**: it decides conditions such as `true = false`, picks the branch of each
`if`, evaluates `PMF.pure` with `PMF.pure_apply : (PMF.pure a) b = if b = a then 1 else 0`, and cleans up
`* 1`, `* 0` and `+ 0`. Placeholders: `(x y : ENNReal) (q : PMF Bool)`.

| Before | After |
|---|---|
| `⊢ P (x * (if false = false then q else PMF.pure false) true)` | `⊢ P (x * q true)` |
| `⊢ P (x * (if true = false then q else PMF.pure true) true + y * (PMF.pure false) true)` | `⊢ P x` |

### Facts about every distribution

**R6 · `have s := c.tsum_coe`** changes the **context**: the probabilities of a `PMF` add up to 1. For a coin,
continue with `rw [tsum_bool] at s` (R4). Placeholders: `{α : Type} (c : PMF α)`, any goal `G`.

| Before | After |
|---|---|
| `⊢ G` | `s : ∑' (a : α), c a = 1 ⊢ G` |

**R7 · `have ct := c.apply_ne_top a`** changes the **context**: a probability is never `∞`. Placeholders:
`{α : Type} (c : PMF α) (a : α)`, any goal `G`.

| Before | After |
|---|---|
| `⊢ G` | `ct : c a ≠ ⊤ ⊢ G` |

**R8 · `have a0 := ENNReal.toReal_pos h ht`** changes the **context**: an `x` that is neither `0` nor `∞` is a
positive real number. Placeholders: `(x : ENNReal) (h : x ≠ 0) (ht : x ≠ ⊤)`, any goal `G`.

| Before | After |
|---|---|
| `h : x ≠ 0, ht : x ≠ ⊤ ⊢ G` | `a0 : 0 < x.toReal ⊢ G` |

### From `ℝ≥0∞` to `ℝ`

`ℝ≥0∞` has no negative numbers and no cancellation at `∞`, so `linarith` and `nlinarith` are of little use
there. Translate every equation to `ℝ` first.

**R9 · `have er := congrArg ENNReal.toReal e`** changes the **context**: apply `toReal` to both sides of an
equation. Placeholders: `(x y : ENNReal) (e : x = y)`, any goal `G`.

| Before | After |
|---|---|
| `e : x = y ⊢ G` | `e : x = y, er : x.toReal = y.toReal ⊢ G` |

**R10 · `rw [ENNReal.toReal_add hx hy]`** changes the **goal**: `toReal` of a sum becomes the sum of the
`toReal`s. Both terms must be finite, because `∞.toReal = 0`. Write `(by finiteness)` (R12) in place of `hx` and
`hy` when the terms are products. Placeholders: `(x y : ENNReal) (hx : x ≠ ⊤) (hy : y ≠ ⊤)`.

| Before | After |
|---|---|
| `⊢ P (x + y).toReal` | `⊢ P (x.toReal + y.toReal)` |

**R11 · `rw [ENNReal.toReal_mul]`, `rw [ENNReal.toReal_one]`** change the **goal**: `toReal` goes inside a
product, and `toReal` of `1` is `1`. There are no conditions. One `rw` handles one product, so repeat the name
for the next one. Placeholders: `(x y : ENNReal)`.

| Before | After |
|---|---|
| `⊢ P (x * y).toReal` | `⊢ P (x.toReal * y.toReal)` |
| `⊢ P (ENNReal.toReal 1)` | `⊢ P 1` |

**R12 · `finiteness`** **closes** a goal `… ≠ ⊤` whose expression is built with `+` and `*` from finite parts. It
finds facts such as `hx : x ≠ ⊤` in the context, so do R7 for every probability first. Placeholders:
`(x y z : ENNReal)`.

| Before | After |
|---|---|
| `hx : x ≠ ⊤, hy : y ≠ ⊤, hz : z ≠ ⊤ ⊢ x * (y + x * z) ≠ ⊤` | no goals |

**R13 · `rw [← ENNReal.toReal_eq_toReal_iff' hx hy]`** changes the **goal**. The lemma is
`x.toReal = y.toReal ↔ x = y` for finite `x` and `y`, and `←` uses it right to left. For a numeral, `hy` is
`(by finiteness)`. Placeholders: `(x y : ENNReal) (hx : x ≠ ⊤) (hy : y ≠ ⊤)`.

| Before | After |
|---|---|
| `⊢ x = y` | `⊢ x.toReal = y.toReal` |

**R14 · `norm_num`** changes the **goal**: it computes `toReal` of a number. Placeholders: `(r : ℝ)`.

| Before | After |
|---|---|
| `⊢ r = (3 / 4).toReal` | `⊢ r = 3 / 4` |

### Algebra in `ℝ`

**R15 · `have hb : b = … := by linarith`, then `rw [hb] at …`** changes the **context**. `linarith` proves
equations and inequalities that follow from the hypotheses by adding them with constant factors; here it solves
`s` for `b`. The `rw` then removes `b` from every hypothesis you name. Placeholders: `(a b : ℝ)`,
`(P : ℝ → Prop)`, any goal `G`.

| Before | After `have hb` | After `rw [hb] at e` |
|---|---|---|
| `s : b + a = 1, e : P b ⊢ G` | `hb : b = 1 - a, e : P b ⊢ G` | `hb : b = 1 - a, e : P (1 - a) ⊢ G` |

**R16 · `nlinarith [mul_pos ha hb]`** **closes** the goal. `nlinarith` is `linarith` after multiplying pairs of
facts. To prove `x = 3` it assumes `x < 3`, then `x > 3`, and looks for a contradiction each time. The fact in
brackets, `0 < a * b`, is an extra one for it to multiply with: that is how a common factor `a * b` gets
cancelled. Placeholders: `(a b x : ℝ)`.

| Before | After |
|---|---|
| `ha : 0 < a, hb : 0 < b, e : a * b * x = 3 * (a * b) ⊢ x = 3` | no goals |

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1: two nested draws.** `twice c` flips `c` twice and outputs "both are `true`". The second `bind` is hidden
under `∑' a` until R4 has split the first sum. So: R2, R3, R4 for the first flip; R3 twice and R4 twice for the
second; then R5:

```lean-goal
⊢ P ((twice c) true)
⊢ P ((c.bind fun a => c.bind fun b => PMF.pure (a && b)) true)
⊢ P (∑' (a : Bool), c a * (c.bind fun b => PMF.pure (a && b)) true)
⊢ P (c true * c true)
```

**W2: another loop, moved to `ℝ`.** "Flip `c` until it shows `true`, then output `true`." One round gives
`true` with probability `c true`, and with probability `c false` the loop starts again. So a fixed point `p`
satisfies `e` below. The left side of `er` is taken apart from the outside in: first the sum (R10), then the
product (R11).

| Step | State |
|---|---|
| start | `e : c false * p true + c true = p true ⊢ G` |
| R7 (three times), R9 | `er : (c false * p true + c true).toReal = (p true).toReal ⊢ G` |
| R10 with `(by finiteness)` twice | `er : (c false * p true).toReal + (c true).toReal = (p true).toReal ⊢ G` |
| R11 | `er : (c false).toReal * (p true).toReal + (c true).toReal = (p true).toReal ⊢ G` |
| R6, R4 | `s : c false + c true = 1 ⊢ G` |
| R9, R10, R11 | `sr : (c false).toReal + (c true).toReal = 1 ⊢ G` |

**W3: the algebra for that loop.** Substitute (R15), then cancel the positive factor (R16). Here the factor is
`a` alone, so the fact in brackets is `a0`:

| Before | After R15 | After `nlinarith [a0]` |
|---|---|---|
| `a0 : 0 < a, sr : b + a = 1, er : b * x + a = x ⊢ x = 1` | `er : (1 - a) * x + a = x ⊢ x = 1` | no goals |

---

## Traps

- `hp` is a model, not a fact about running time: it says "one round, then the loop, is the loop". It can be
  satisfied: the fair coin is a fixed point for every `c`. The reference solution proves this in an `example`.
- `h1` and `h0` are needed. If `c` always shows `true`, the flips always agree, `vnStep c p = p` holds for
  **every** `p`, and nothing follows about `p true`.
- `rw [PMF.bind_apply, PMF.bind_apply] at e` fails at the second step with
  ``Tactic `rewrite` failed: Did not find an occurrence of the pattern``: the inner `bind` is under `∑' (a : Bool)`,
  where `rw` cannot go. Split the sum with R4 first (W1).
- `simp` can also do R3 and R4, but it puts `true` first in a sum over `Bool`, while `rw [tsum_bool]` puts `false`
  first. So if you skip the second flip's R3, R3, R4, R4 (or only its R4, R4), nothing fails: after `simp at e` the
  second bracket of `e` reads `c true * p true + c false` instead of `c false + c true * p true`. A single
  `simp [vnStep] at e` replaces R2–R5 and also swaps the two outer terms. Every one of these forms of `e` works in
  the rest of the proof; the `rw` steps show you where each term comes from.
- `finiteness` without the facts from R7 fails with ``Tactic `aesop` failed, maximum number of rule applications``.
  Read the last `⊢ … ≠ ⊤` in the message and look for a probability with no `≠ ⊤` fact in the context.
- `rw [ENNReal.toReal_mul]` finds nothing while the whole side is `(… + …).toReal`. Go from the outside in: the
  outer operation is `+`, so R10 comes first.
- `norm_num` on the goal before R13 only turns `1 / 2` into `2⁻¹`. The goal stays in `ℝ≥0∞`, and `nlinarith`
  cannot connect it with facts about `(p true).toReal`.
- `nlinarith` needs help here. Without the fact in brackets, or without the substitution R15 in **both** the
  equation and the positivity fact for `c false`, it reports `linarith failed to find a contradiction`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| equal distributions → equal probabilities at `b` | `have e := DFunLike.congr_fun h b` | R1 |
| unfold a definition in a hypothesis | `rw [d] at e` | R2 |
| probability after `bind` → sum → two terms | `rw [PMF.bind_apply, tsum_bool] at e` | R3, R4 |
| evaluate `if`s and `PMF.pure` | `simp at e` | R5 |
| probabilities of a coin add up to 1 | `have s := c.tsum_coe`, then `rw [tsum_bool] at s` | R6, R4 |
| a probability is finite | `have ct := c.apply_ne_top a` | R7 |
| nonzero → positive in `ℝ` | `have a0 := ENNReal.toReal_pos h ht` | R8 |
| equation in `ℝ≥0∞` → equation in `ℝ` | `have er := congrArg ENNReal.toReal e` | R9 |
| `toReal` of a sum | `rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at er` | R10, R12 |
| `toReal` of a product / of `1` | `rw [ENNReal.toReal_mul] at er` / `rw [ENNReal.toReal_one] at er` | R11 |
| goal `x = y` in `ℝ≥0∞` → goal in `ℝ` | `rw [← ENNReal.toReal_eq_toReal_iff' hx hy]` | R13 |
| `toReal` of a number | `norm_num` | R14 |
| remove a variable | `have hb : b = … := by linarith`, then `rw [hb] at …` | R15 |
| cancel a positive factor and finish | `nlinarith [mul_pos ha hb]` | R16 |
| see the state | infoview | |
