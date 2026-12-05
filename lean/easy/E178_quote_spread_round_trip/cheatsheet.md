# E178 · Quotes in ticks: the spread is the round-trip cost: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular structures, `rw`, `exact` and `ring`. **New here:**
the conventions every problem of the trading topic uses:

- **Prices are integer ticks** (`ℤ`): a price of 10 042 means 10 042 times the minimum price step.
  **Unsigned quantities are integer lots** (`ℕ`); a quantity that can be negative is an `ℤ`. Never floats.
- **A quote** is `structure Quote where bid : ℤ; ask : ℤ`. The bid is the best price someone will
  buy at, so it is the price *you* can sell at; the ask is the price you can buy at. The **spread** is
  `ask - bid`.
- **Sign convention:** a trade of signed quantity `qty` at price `px` means you buy when `qty > 0` and
  sell when `qty < 0`. Your cash changes by `-(qty * px)` and your position by `+qty`. Selling `n` lots
  is the trade with `qty = -n`.
- A `Nat` quantity `n` used in an integer formula is cast: Lean writes `↑n` for the integer `(n : ℤ)`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`apply`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℤ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- The guide's structure `Level` (a price `px : ℤ` and a quantity `qty : ℕ`, with
  `Level.notional l = ↑l.qty * l.px`) plays the role of the exercise's `Quote`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `q.bid`, `q.ask` | the fields of the quote `q` (field projections), both integers in ticks |
| `q.spread` | `Quote.spread q`, written with dot notation; its body is `q.ask - q.bid` |
| `↑n` | the lot count `n : ℕ` cast to an integer, `(n : ℤ)` |
| `-↑n` | the integer `-(n : ℤ)`: the signed quantity of selling `n` lots |
| `cashChange qty px` | the cash change of one trade, `-(qty * px)` |
| `roundTrip q n` | `cashChange ↑n q.ask + cashChange (-↑n) q.bid`: buy `n` at the ask, sell `n` at the bid |
| `-(-↑n * q.bid)` | the cash from the sale, `+n * bid`, before `ring` simplifies it |
| `case ha`, `case hb` | the two goals `apply mul_pos` leaves: first factor positive, second factor positive |

---

## Part 1 · `roundTrip_eq_neg_spread`

Statement: `roundTrip q n = -(↑n * q.spread)`. Buying `n` lots at the ask and selling them at the bid
changes your cash by minus `n` times the spread, whatever the prices are. After unfolding, both sides are
polynomials in the unknowns `↑n`, `q.ask`, `q.bid`.

**R1 · `unfold D`** changes the **goal**: the defined name `D` is replaced by its body. `unfold D₁ D₂ D₃`
does several names in one step. A def declared as `Quote.spread` is printed `q.spread`, but `unfold` wants
the full name. Placeholders: `(l : Level) (P : ℤ → Prop)`, with the guide's
`Level.notional l = ↑l.qty * l.px`.

| Before | After |
|---|---|
| `⊢ P l.notional` | `⊢ P (↑l.qty * l.px)` |

In the exercise, `unfold roundTrip cashChange Quote.spread` leaves
`-(↑n * q.ask) + -(-↑n * q.bid) = -(↑n * (q.ask - q.bid))`.

**R2 · `ring`** **closes** an equation that holds in every commutative ring. Field projections such as
`q.ask` and casts such as `↑n` are treated as unknowns. It does not unfold definitions, and it does not
use hypotheses. Placeholders: `(k : ℕ) (a b : Level)`; the guide's example is
`↑k * a.px - ↑k * b.px = ↑k * (a.px - b.px)`.

**W1 · two levels with the same quantity** (guide W1): R1, then `rw [h]` with `h : b.qty = a.qty`, then R2.

```lean-goal
⊢ a.notional - b.notional = ↑a.qty * (a.px - b.px)
⊢ ↑a.qty * a.px - ↑b.qty * b.px = ↑a.qty * (a.px - b.px)
⊢ ↑a.qty * a.px - ↑a.qty * b.px = ↑a.qty * (a.px - b.px)
```

---

## Part 2 · `roundTrip_neg`

Statement: if `q.bid < q.ask` and `0 < n`, then `roundTrip q n < 0`. A round trip across a positive
spread always loses money. Start from Part 1 (`rw [roundTrip_eq_neg_spread]` turns the goal into
`-(↑n * q.spread) < 0`), then show that the product is positive.

**R3 · `rw [neg_lt_zero]`** changes the **goal**. The lemma is `neg_lt_zero : -a < 0 ↔ 0 < a`; `rw` with an
`↔` replaces one side by the other. Placeholders: `(a : ℤ)`.

| Before | After |
|---|---|
| `⊢ -a < 0` | `⊢ 0 < a` |

**R4 · `apply mul_pos`** changes the **goal list**: one goal becomes two. The lemma is
`mul_pos : 0 < a → 0 < b → 0 < a * b`, and `apply` leaves one goal per hypothesis, named `ha` and `hb`.
Placeholders: `(a b : ℤ)`.

| Before | After |
|---|---|
| `⊢ 0 < a * b` | `⊢ 0 < a`, `⊢ 0 < b` |

**R5 · `exact_mod_cast h`** **closes** a goal that is `h` up to casts. With `hn : 0 < n` for `n : ℕ`, the
goal `0 < ↑n` is about an integer, so `exact hn` fails; `exact_mod_cast hn` removes the cast and then uses
`hn`. Placeholders: `(n : ℕ) (hn : 0 < n)`.

| Goal | Closed by |
|---|---|
| `⊢ 0 < ↑n` | `exact_mod_cast hn` |

**R6 · `rw [sub_pos]`** changes the **goal**. The lemma is `sub_pos : 0 < a - b ↔ b < a`. Placeholders:
`(a b : ℤ)`.

| Before | After |
|---|---|
| `⊢ 0 < a - b` | `⊢ b < a` |

**W2 · a level with a positive price and at least one lot has positive notional** (guide W2): R1, then R4,
then R5 on the first goal and the price hypothesis on the second.

```lean-goal
⊢ 0 < l.notional
⊢ 0 < ↑l.qty * l.px
⊢ 0 < ↑l.qty
⊢ 0 < l.px
```

---

## Traps

- `ring` without `unfold` fails and suggests `ring_nf`: it sees `roundTrip q n` and `q.spread` as two
  unrelated unknowns.
- `unfold spread` fails with "Unknown identifier": the name is `Quote.spread`, even though the goal prints `q.spread`.
- `exact hn` on `0 < ↑n` is a type mismatch: `hn` is about `n : ℕ`, the goal about the integer `↑n`. Use
  `exact_mod_cast hn` (R5).
- `apply mul_pos` on `-(↑n * q.spread) < 0` fails: the goal is not yet of the form `0 < a * b`. Apply R3
  first.
- `rw [sub_pos]` on `0 < q.spread` fails: `rw` looks for `0 < _ - _` literally. Unfold `Quote.spread` first.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| replace defined names by their bodies | `unfold roundTrip cashChange Quote.spread` | R1 |
| a polynomial identity in `↑n`, `q.ask`, `q.bid` | `ring` | R2 |
| use a theorem proved above | `rw [roundTrip_eq_neg_spread]` | TACTIC_STATES |
| `-x < 0 → 0 < x` | `rw [neg_lt_zero]` | R3 |
| `0 < a * b` → two goals | `apply mul_pos` | R4 |
| `0 < ↑n` from `hn : 0 < n` | `exact_mod_cast hn` | R5 |
| `0 < a - b → b < a` | `rw [sub_pos]` | R6 |
| focus one of two goals | `· tac` | TACTIC_STATES |
| see the state | infoview | |
