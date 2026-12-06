# M288 · No-arbitrage band for the futures basis with a borrow/lend spread: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033);
[M277](../M277_no_arbitrage_dominance/problem.lean): proof by contradiction that builds an arbitrage
(`by_contra`, `not_le`, `apply` on a "no portfolio works" hypothesis, `refine` through a definition,
`linarith [hdom ω]`); [M281](../M281_binomial_no_arbitrage_iff/problem.lean): an `↔` in two
directions, `rintro`, `nlinarith`. Every entry is repeated here, so you can start from this file alone.

**New here:** a definition with an `if` inside (`if_pos`, `if_neg`, `split_ifs`), where each case of
the split needs `nlinarith`, and a no-arbitrage argument over a continuum of outcomes (every terminal price
`ST ≥ 0`), where the trick is to test a portfolio at two well-chosen prices. This problem does not use
the `Market` block of topic 18: the borrow/lend spread makes the payoff non-linear in the holdings.
Finance notions:

- **Spot, futures price.** The *spot price* `S` is what one unit of the asset costs today. A *futures
  contract* agreed today at the *futures price* `F` costs nothing to enter; at the delivery date the
  long side receives `ST - F` per unit, where `ST` is the spot price then (the short side pays it).
  `y > 0` futures is a long position, `y < 0` a short one.
- **Futures vs forward.** A real futures contract is settled every day (*marked to market*): gains and
  losses are paid daily, not once at delivery. A contract that pays `ST - F` once at delivery is a
  *forward*, and that is what this problem models; with deterministic rates and no spread the futures
  and forward prices coincide.
- **Basis.** Here `F - S`, the gap between the futures and spot prices. This problem bounds it. Some
  texts (e.g. Hull) define the basis the other way round, as `S - F`.
- **Lending and borrowing rates.** Cash lent for the period grows by the factor `1 + rl`; cash
  borrowed must be repaid times `1 + rb`. Banks lend to you at a higher rate than they pay you, so
  in practice `rl ≤ rb`; the difference is the *spread*. The theorem does not assume it: when
  `rl > rb` the band below is empty, and the theorem says an arbitrage exists.
- **Cost of carry.** Holding one unit of spot until delivery costs its price plus the interest on the
  money tied up: `S * (1 + rb)` if you borrow it, `S * (1 + rl)` if it would otherwise be lent.
- **Cash-and-carry.** Borrow `S`, buy one unit of spot, sell one future (`x = 1, y = -1`). At delivery
  the spot and the future cancel (`ST - (ST - F) = F`), so you collect `F` and repay `S * (1 + rb)`:
  free money when `F > S * (1 + rb)`.
- **Reverse cash-and-carry.** Sell one unit of spot short, lend the `S` received, buy one future
  (`x = -1, y = 1`). You collect `S * (1 + rl)` and pay `F`: free money when `F < S * (1 + rl)`.
- **No-arbitrage band.** With a spread, neither trade works exactly when
  `S * (1 + rl) ≤ F ≤ S * (1 + rb)`. Without a spread (`rl = rb = r`) the band is the single price
  `F = S * (1 + r)`.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`.
- Placeholders are written as Lean binders. `{α : Type}` is any type; `(A B : Prop)` are any statements.
  `[Decidable c]` says Lean can decide `c`: every `≤` between real numbers qualifies.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `grow rl rb c` | what the cash `c` grows to: `c * (1 + rl)` if `c ≥ 0` (lent), `c * (1 + rb)` if not (borrowed) |
| `payoff S F rl rb x y ST` | what the portfolio of `x` spot units and `y` futures pays when the spot ends at `ST` |
| `IsArb S F rl rb x y` | the portfolio never pays a negative amount at `ST ≥ 0`, and pays a positive amount at some `ST ≥ 0` |
| `payoff S F rl rb (-1) 1 ST` | the reverse cash-and-carry; `(1, -1)` is the cash-and-carry |
| `- -1 * S` | `-(-1) * S`, the cash after selling one unit of spot: `+S`. `linarith` and `ring` read it as `S` |
| `if 0 ≤ c then a else b` | `a` when `0 ≤ c` holds, `b` otherwise |
| `A ↔ B` | `A` if and only if `B`: both `A → B` and `B → A` |
| `¬A` | `A → False` |
| `case mp`, `case mpr` | the `→` and `←` directions after `constructor` on `↔` (R1) |
| `case pos`, `case neg` | the `then` and `else` cases after `split_ifs` (R12) |
| `x✝ : 0 ≤ ST` | an unnamed hypothesis (from `fun ST _ => ?_`); tactics such as `linarith` still use it |

---

## Part 1 · `futures_basis_band`

Statement: with `0 < S` and `0 ≤ rl`, no portfolio `(x, y)` is an arbitrage iff
`S * (1 + rl) ≤ F ∧ F ≤ S * (1 + rb)`.
(→): if `F` is below the band, the reverse cash-and-carry is an arbitrage; if above, the
cash-and-carry is. Each pays the same amount at every `ST`.
(←): split on the `if` in `grow`. If the cash `-x * S` is lent (`x ≤ 0`), the portfolio pays
`(x + y) * (ST - F)` minus `-x * (F - S * (1 + rl))`, and both factors are `≥ 0` by the lower bound. If
it is borrowed (`x > 0`), it pays `(x + y) * (ST - F)` minus `x * (S * (1 + rb) - F)`, both factors
`≥ 0` by the upper bound. Either way it pays at most `(x + y) * (ST - F)`, what `x + y` futures alone
would pay. At `ST = 0` that bound is
`-(x + y) * F`, at `ST = 2 * F` it is `(x + y) * F`; both must be `≥ 0` and `F > 0`, so `x + y = 0`
and the portfolio never pays a positive amount.

### An `↔`: two directions

**R1 · `constructor` on `A ↔ B`** changes the **goal list**: an `↔` becomes its two directions, named
`mp` (`→`) and `mpr` (`←`). Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R2 · `intro h`** changes the **goal and the context**: a goal `A → B` loses its premise, which joins the
context as `h`. On a goal `∀ ST, Q ST`, `intro ST` adds a new `ST`. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A → B` | `h : A ⊢ B` |

### An `if` in a definition

**R3 · `rw [tilt]`** changes the **goal**: `rw` with the name of a definition replaces one occurrence of
the name, applied to its arguments, by the body. In the guide `tilt k c` is
`if 0 ≤ c then c else k * c`; in the exercise write `rw [payoff, grow]` (one after the other: `payoff`'s
body contains `grow`) or `rw [grow]`. Placeholders: `(k c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (tilt k c)` | `⊢ P (if 0 ≤ c then c else k * c)` |

**R4 · `if_pos`** changes the **goal**: `if_pos : c → (if c then a else b) = a`. Write `rw [if_pos hc]`,
or `rw [if_pos (by linarith)]` to prove the condition on the spot. Placeholders:
`{α : Type} (c : Prop) [Decidable c] (a b : α)`.

| Before | After |
|---|---|
| `hc : c ⊢ P (if c then a else b)` | `hc : c ⊢ P a` |

**R5 · `if_neg`** changes the **goal**: `if_neg : ¬c → (if c then a else b) = b`. The condition to prove
is a negation, such as `¬0 ≤ -1 * S`; `linarith` proves it (R10). Placeholders: as in R4.

| Before | After |
|---|---|
| `hc : ¬c ⊢ P (if c then a else b)` | `hc : ¬c ⊢ P b` |

**W1: a constant gain is `Lucky`.** In the guide, `bet s t = t - t + tilt 3 s` and
`Lucky g` says `g t ≥ 0` for every `t ≥ 0` and `g t > 0` for some `t ≥ 0`. With `0 < s`, first prove
`hg : ∀ t, bet s t = s` (`intro t`, `rw [bet, tilt, if_pos (by linarith)]`, `ring`), exactly like
`hval` in the exercise. Then `refine ⟨fun t ht => ?_, 0, le_refl 0, ?_⟩` (R9) leaves

```lean-goal
⊢ 0 ≤ bet s t
⊢ 0 < bet s 0
```

and `rw [hg]; linarith` closes each.

### Contradiction: building an arbitrage

**R6 · `by_contra h`** changes the **goal and the context**: to prove `G`, assume `h : ¬G` and prove
`False`. Placeholders: `(G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ¬G ⊢ False` |

**R7 · `rw [not_le] at h`** changes the **context**: `not_le : ¬a ≤ b ↔ b < a`, so
`h : ¬S * (1 + rl) ≤ F` reads `h : F < S * (1 + rl)`. For readability only: `linarith` reads the `¬`
form as it is. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `h : ¬a ≤ b ⊢ b < a` | `h : b < a ⊢ b < a` |

**R8 · `apply hno`** changes the **goal**: with `hno : ¬Q`, which is `Q → False`, the goal `False`
becomes `Q`. In the exercise `Q` is `∃ x y, IsArb S F rl rb x y`. Placeholders: `(Q : Prop)`.

| Before | After |
|---|---|
| `hno : ¬Q ⊢ False` | `hno : ¬Q ⊢ Q` |

**R9 · `refine ⟨a, b, fun t ht => ?_, s, hs, ?_⟩`** changes the **goal list**: it gives the two
witnesses `a`, `b`, introduces `t` and `ht : 0 ≤ t` for the `∀` part, gives the witness `s` and its
proof `hs : 0 ≤ s` for the inner `∃`, and leaves two goals. It sees through `IsArb`, whose body has this
shape. Use `le_refl 0` for `0 ≤ 0`, and `_` instead of `ht` if you will not name it.
Placeholders: `(A B : ℝ → ℝ → ℝ → Prop) (a b s : ℝ)`.

| Before | After |
|---|---|
| `⊢ ∃ x y, (∀ (t : ℝ), 0 ≤ t → A x y t) ∧ ∃ t, 0 ≤ t ∧ B x y t` | `t : ℝ, ht : 0 ≤ t ⊢ A a b t`, `⊢ B a b s` |

**R10 · `linarith`** **closes** a goal `<`, `≤`, `=`, `¬ … ≤ …` or `False` that follows linearly from
the hypotheses. Products of a number and an unknown (`2 * c`, `-1 * S`) are linear; a product of two
unknowns (`x * S`) is a new unknown to it. It never instantiates a `∀` (R14). Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `h1 : a < b, h2 : b ≤ 2 * c ⊢ ¬2 * c ≤ a` | no goal |

### Naming many hypotheses at once

**R11 · `rintro ⟨h₁, h₂⟩ ⟨x, y, hA, t, ht, hB⟩`** changes the **goal and the context**: it introduces
the premise `A ∧ B` split into its parts, then takes the `¬∃ …` apart (`¬X` is `X → False`), naming the
witnesses and every conjunct. It sees through `IsArb`. Placeholders:
`(A B : Prop) (C : ℝ → ℝ → Prop) (D : ℝ → ℝ → ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ A ∧ B → ¬∃ x y, C x y ∧ ∃ t, 0 ≤ t ∧ D x y t` | `h₁ : A, h₂ : B, x y : ℝ, hA : C x y, t : ℝ, ht : 0 ≤ t, hB : D x y t ⊢ False` |

### Inequalities with products

**R12 · `split_ifs with h`** changes the **goal list and the context**: a goal containing
`if c then a else b` becomes two goals, `pos` with `h : c` and the `then` branch, `neg` with `h : ¬c`
and the `else` branch. Unlike R4/R5, you need not know which case holds. Placeholders:
`{α : Type} (c : Prop) [Decidable c] (a b : α)`.

| Before | After |
|---|---|
| `⊢ P (if c then a else b)` | `h : c ⊢ P a`, `h : ¬c ⊢ P b` |

**R13 · `nlinarith`** **closes** a goal that follows linearly from the hypotheses and their pairwise
products (the negated goal counts as a hypothesis). Here it multiplies `c < 0` by `a ≤ b`; `linarith`
fails on the same goal. It does not instantiate a `∀` (R14). In the exercise it also proves
`hF : 0 < F` (from the product of `hS` and `hl`, with `hlo`). Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `hc : c < 0, hab : a ≤ b ⊢ c * b ≤ c * a` | no goal |

**W2: an `if` below one of its lines.** In the guide, with `1 ≤ k`, prove `tilt k c ≤ c`:
`rw [tilt]` (R3), `split_ifs with h` (R12) leaves

```lean-goal
⊢ c ≤ c
⊢ k * c ≤ c
```

The first is linear (`linarith`). The second, with `h : ¬0 ≤ c`, needs the product of `c < 0` and
`1 ≤ k` (`nlinarith`, R13). The exercise's `key` has the same shape, after `rw [payoff, grow]`: there
both cases need `nlinarith`, because the case hypothesis `h` fixes the sign of `x` and a bound of the
band gives the other factor.

**R14 · `linarith [hall t ht, …]`** **closes** a goal using extra facts: each term in the list is an
instance of a `∀`. `hall t ht : Q t` is the instance at `t` of `hall : ∀ t, 0 ≤ t → Q t`, with `ht`
proving the premise: write `hall 0 (le_refl 0)`, or `hall (2 * F) (by linarith)`, or `key 0`.
`nlinarith [hall 0 (le_refl 0), key 0]` works the same way. To keep an instance in the context, write
`have k₀ := key ST₀`. Plain `linarith` fails on the example: it cannot use `hall` itself.
Placeholders: `(g : ℝ → ℝ)`.

| Before | After |
|---|---|
| `hall : ∀ (t : ℝ), 0 ≤ t → 1 ≤ g t ⊢ 2 ≤ g 0 + g 3` | no goal |

**W3: testing at two points.** In the guide, `m` is a slope and `p > 0`; `h` says the line `m * (t - p)`
is never negative for `t ≥ 0`. `have hle : m ≤ 0 := by nlinarith [h 0 (le_refl 0)]` (R14, R13: the
instance `0 ≤ m * (0 - p)` times `hp`). The instance at `t = 2 * p` (premise by `linarith`) gives
`hge : 0 ≤ m` the same way, and `linarith` closes

```lean-goal
⊢ m = 0
```

In the exercise the line is the bound `key`, the slope is `x + y`, and `p` is `F`; there you pass two
instances to `nlinarith`, one of `hall` and one of `key`.

---

## Traps

- `F > 0` is not a hypothesis. Derive it (`nlinarith`, from `hS`, `hl` and the lower bound) before
  testing at `ST = 2 * F`: without it, `2 * F` might be negative, and `nlinarith` cannot conclude
  `x + y ≤ 0` from `0 ≤ (x + y) * (0 - F)`.
- `rw [if_pos …]` needs the condition exactly as the `if` states it: `0 ≤ - -1 * S` for `x = -1`,
  `¬0 ≤ -1 * S` for `x = 1`. Read it in the infoview after `rw [payoff, grow]`; `by linarith` proves both.
- In `key`, `linarith` fails in both cases of the `if`: the needed fact is a product (the sign of `x`
  times a bound of the band). Use `nlinarith` there.
- `linarith`/`nlinarith` never use `hall` or `key` directly: pass their instances at `0` and `2 * F`
  in the hint list (R14), and take `key ST₀` with `have`.
- Both arbitrage portfolios gain the same amount at every `ST`; any `ST ≥ 0` works as the witness. `0`
  is the simplest (`le_refl 0`).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `A ↔ B` | `constructor`, then one proof per direction | R1 |
| goal `A → B`, `∀ ST, …` | `intro h`, `intro ST` | R2 |
| unfold `payoff`, `grow` | `rw [payoff, grow]` | R3 |
| take the `then`/`else` branch | `rw [if_pos (by linarith)]`, `rw [if_neg (by linarith)]` | R4, R5 |
| proof by contradiction | `by_contra h`, then `rw [not_le] at h` | R6, R7 |
| `False` from `hno : ¬∃ x y, IsArb …` | `apply hno` | R8 |
| build the arbitrage | `refine ⟨-1, 1, fun ST _ => ?_, 0, le_refl 0, ?_⟩` | R9 |
| finish a linear goal | `linarith` | R10 |
| take apart `A ∧ B → ¬∃ x y, IsArb …` | `rintro ⟨hlo, hhi⟩ ⟨x, y, hall, ST₀, hST₀, hpos⟩` | R11 |
| case split on an `if` | `split_ifs with h` | R12 |
| inequality with products (`hF`, `key`) | `nlinarith` | R13 |
| use instances of `hall`/`key` | `nlinarith [hall 0 (le_refl 0), key 0]`, `have k₀ := key ST₀` | R14 |
| from `x + y = 0` to the contradiction | `rw [hsum] at k₀`, then `linarith` | R10 |
| see the state | infoview | |
