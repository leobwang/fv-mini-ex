# E159 · Second-price auction with two bidders: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033. **New here:** splitting an `if` inside a goal with `split_ifs`,
`linarith` on the resulting cases, and the auction conventions:

- **Money is real-valued** (`ℝ`), never `Float`. Values and bids are not assumed nonnegative.
- **A sealed-bid second-price auction** sells one item. Everyone submits one bid without seeing the
  others. The highest bid wins and the winner pays the highest *other* bid; with two bidders that is
  the rival's bid.
- **Ties go to the lowest index**, so bidder 0 wins when `b1 ≤ b0`, equality included.
- **Quasi-linear utility** means value minus payment: `v - b1` for bidder 0 if he wins, and `0` if he
  loses (no item, no payment). `v` is what the item is worth to him.
- **A dominant strategy** is a bid that does at least as well as every other bid, against every bid of
  the rival. In Lean this is a `∀` over the rival's bid `b1` and over the alternative bid `b0`.
- **Argument order** of `util0 v b0 b1`: the value first, then the bids by index. `util0 v v b1` is
  the utility from bidding the true value.

## How to read an entry

Each entry is one tactic. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- The guide's `shipping c x = if c ≤ x then 0 else 5` (shipping costs 5, and is free for an order `x`
  of at least `c`) plays the role of the exercise's utility.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `util0 v b0 b1` | bidder 0's utility when his value is `v`, he bids `b0` and the rival bids `b1` |
| `if b1 ≤ b0 then v - b1 else 0` | the body of `util0`: `v - b1` if he wins, `0` if he loses |
| `¬b1 ≤ v` | `b1 ≤ v` is false, that is `v < b1`. `¬` applies to the whole comparison |
| `case pos`, `case neg` | the goal where the last condition split is true, and the one where it is false |
| `h✝` | a hypothesis whose name you cannot type; name it with `split_ifs with …` |

---

## Part 1 · `truthful0`

Statement: `∀ v b0 b1 : ℝ, util0 v b0 b1 ≤ util0 v v b1`. For every value `v` and every rival bid
`b1`, bidding any `b0` earns bidder 0 at most what bidding `v` earns. His bid decides only whether he
wins; the price `b1` does not depend on it. Bidding `v` makes him win exactly when `b1 ≤ v`, that is,
when winning does not lose money.

**R1 · `intro x y`** changes the **goal and the context**: the variables of a `∀` move into the
context, under the names you give. Placeholders: `(Q : ℝ → ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (x y : ℝ), Q x y` | `x y : ℝ ⊢ Q x y` |

**R2 · `unfold D`** changes the **goal**: the defined name `D` is replaced by its body, at every place
it occurs. Placeholders: `(c x : ℝ) (P : ℝ → Prop)`, with the guide's `shipping`.

| Before | After |
|---|---|
| `⊢ P (shipping c x)` | `⊢ P (if c ≤ x then 0 else 5)` |

**R3 · `split_ifs with h`** changes the **goal list and the context**: one goal becomes two. In the
first, the condition holds and the `if` is replaced by its `then` value. In the second, the condition
fails and the `if` is replaced by its `else` value. Placeholders:
`(a b s t : ℝ) (P : ℝ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (if a ≤ b then s else t)` | `h : a ≤ b ⊢ P s`, `h : ¬a ≤ b ⊢ P t` |

One call splits every `if` in the goal, so two `if`s with different conditions give four goals.

**R4 · `linarith`** **closes** a goal that is a linear inequality or equation following from the
hypotheses. It reads `¬a ≤ b` as `b < a`, and it also closes a goal whose hypotheses contradict each
other. Placeholders: `(a b : ℝ)`.

| Goal | Closed by |
|---|---|
| `h : a ≤ b ⊢ 0 ≤ b - a` | `linarith` |
| `h : ¬a ≤ b ⊢ b - a ≤ 0` | `linarith` |

**W1 · a larger order never pays more for shipping** (guide W1): with `hxy : x ≤ y`, use R2, then R3 on
the two `if`s, then R4 on every goal.

```lean-goal
⊢ shipping c y ≤ shipping c x
⊢ (if c ≤ y then 0 else 5) ≤ if c ≤ x then 0 else 5
```

| Goal after `split_ifs with hy hx hx` | Closed by |
|---|---|
| `hy : c ≤ y, hx : c ≤ x ⊢ 0 ≤ 0` | `linarith` |
| `hy : c ≤ y, hx : ¬c ≤ x ⊢ 0 ≤ 5` | `linarith` |
| `hy : ¬c ≤ y, hx : c ≤ x ⊢ 5 ≤ 0` | `linarith` |
| `hy : ¬c ≤ y, hx : ¬c ≤ x ⊢ 5 ≤ 5` | `linarith` |

The third goal is false by itself. `linarith` closes it because `c ≤ x`, `x ≤ y` and `¬c ≤ y`
contradict each other.

---

## Traps

- `split_ifs` before `unfold util0` fails with "no if-then-else conditions to split": the `if`s are
  still hidden inside the definition.
- `split_ifs` before `intro` fails with the same message, even after `unfold`: the conditions mention
  variables that are still bound by the `∀`.
- `split_ifs; linarith` runs `linarith` on the first goal only and leaves the other three. Use
  `split_ifs <;> linarith`.
- `linarith` does not look inside an `if`. Without `split_ifs` it fails with "linarith failed to find a
  contradiction".
- `split_ifs with h₁ h₂` hands out names in goal order, not once per `if`. For two `if`s in four goals
  give three names (`with hy hx hx`), or the last two goals keep an `h✝`.
- `grind` and `try?` are banned: either finds the whole proof in one step, which is not the point.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| move `∀ v b0 b1` into the context | `intro v b0 b1` | R1 |
| replace the utility by its body | `unfold util0` | R2 |
| split every `if` in the goal | `split_ifs` | R3 |
| the same, with names for the conditions | `split_ifs with h` | R3 |
| a linear inequality from hypotheses | `linarith` | R4 |
| run a tactic on every goal `t` leaves | `t <;> linarith` | TACTIC_STATES |
| see the state | infoview | |
