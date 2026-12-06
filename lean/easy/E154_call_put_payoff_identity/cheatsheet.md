# E154 · Call minus put is a forward: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `rw`, `exact`, `constructor` and `ring`. **New here:**
`max` on the reals and the lemmas that remove it, the case split `rcases le_total`, `linarith`, and
the option-payoff conventions every problem of the quantitative-finance topic uses:

- **Everything is real-valued** (`ℝ`), never `Float`. `S : ℝ` is the stock price **at expiry** (the
  date the option is settled) and `K : ℝ` is the **strike**, the price fixed in the contract.
  Prices are not assumed positive.
- **A European call** with strike `K` is the right, not the obligation, to buy one share at `K` at
  expiry. You use it only when `S > K`, so it pays `callPayoff K S = max (S - K) 0`.
- **A European put** with strike `K` is the right to sell one share at `K`. It pays
  `putPayoff K S = max (K - S) 0`.
- **A forward** with delivery price `K` is the obligation to buy one share at `K`: it pays `S - K`,
  which can be negative. `S - K` is also called the call's **intrinsic value**.
- The strike comes first: `callPayoff K` is the payoff as a function of the price at expiry. Later
  problems write a call on a stock as `fun ω => callPayoff K (stock ω)`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- `{α : Type} [LinearOrder α]` is any type whose elements can all be compared with `≤` (a *type
  class*). `ℝ`, `ℤ` and `ℕ` qualify, so every `max` lemma below works on the reals.
- The guide's `floored L x = max x L` (a price `x` that is never paid out below the floor `L`) plays
  the role of the exercise's payoffs.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `callPayoff K S` | the call's payoff at expiry; its body is `max (S - K) 0` |
| `putPayoff K S` | the put's payoff at expiry; its body is `max (K - S) 0` |
| `max a b` | the larger of `a` and `b` |
| `a ≤ b ∨ b ≤ a` | the statement of `le_total a b`: one of the two is at most the other |
| `case inl`, `case inr` | the two goals after `rcases … with h \| h`: left side of the `∨`, right side |
| `case left`, `case right` | the two goals after `constructor` on an `∧` |
| `S - K - 0` | what is left of `call - put` once both `max` are gone; `ring` finishes it |

---

## Part 1 · `call_sub_put`

Statement: `callPayoff K S - putPayoff K S = S - K`. A long call plus a short put pays exactly what a
forward pays, at every price at expiry. After unfolding, the goal is
`max (S - K) 0 - max (K - S) 0 = S - K`. Neither `max` can be removed until you know whether `K ≤ S`
or `S ≤ K`, and that one comparison decides both of them.

### Unfolding and splitting

**R1 · `unfold D`** changes the **goal**: the defined name `D` is replaced by its body.
`unfold D₁ D₂` does several names in one step. Placeholders: `(L x : ℝ) (P : ℝ → Prop)`, with the
guide's `floored L x = max x L`.

| Before | After |
|---|---|
| `⊢ P (floored L x)` | `⊢ P (max x L)` |

In the exercise, `unfold callPayoff putPayoff` leaves `⊢ max (S - K) 0 - max (K - S) 0 = S - K`.

**R2 · `rcases le_total a b with h | h`** changes the **goal list and the context**: one goal becomes
two, and each gets its own `h`. The lemma is `le_total a b : a ≤ b ∨ b ≤ a`; `rcases … with h | h`
takes the `∨` apart. Placeholders: `{α : Type} [LinearOrder α] (a b : α) (P : Prop)`.

| Before | After |
|---|---|
| `⊢ P` | `h : a ≤ b ⊢ P`, `h : b ≤ a ⊢ P` |

### Removing a `max`

**R3 · `rw [max_eq_left hba]`** changes the **goal**. The lemma is `max_eq_left : b ≤ a → max a b = a`:
when the second argument is the smaller one, `max a b` is `a`. Placeholders:
`{α : Type} [LinearOrder α] (a b : α) (hba : b ≤ a)`.

| Before | After |
|---|---|
| `⊢ P (max a b)` | `⊢ P a` |

**R4 · `rw [max_eq_right hab]`** changes the **goal**. The lemma is `max_eq_right : a ≤ b → max a b = b`.
Placeholders: `{α : Type} [LinearOrder α] (a b : α) (hab : a ≤ b)`.

| Before | After |
|---|---|
| `⊢ P (max a b)` | `⊢ P b` |

**R5 · `linarith`** **closes** a goal that is a linear inequality or equation following from the
hypotheses (sums of hypotheses times nonnegative constants). In this problem it proves the side
condition of R3 and R4 from `h`: write `rw [max_eq_left (by linarith)]`, and `rw` first finds which
`max a b` to rewrite, then runs `linarith` on `b ≤ a`. Placeholders: `(a b : ℝ) (h : a ≤ b)`.

| Goal | Closed by |
|---|---|
| `h : a ≤ b ⊢ 0 ≤ b - a` | `linarith` |

**W1 · a floored price is the floor plus the excess over it** (guide W1): R1, R2 on `le_total x L`,
then in each case remove both `max` and finish with `ring`. In the first case the hypothesis `h` itself
is the side condition of R4; the second `max` needs `(by linarith)`.

```lean-goal
⊢ floored L x = L + max (x - L) 0
⊢ max x L = L + max (x - L) 0
```

After the rewrites, the case `h : x ≤ L` is left with `L = L + 0` and the case `h : L ≤ x` with
`x = L + (x - L)`; `ring` closes both. In the exercise the two cases end at `S - K - 0 = S - K` and
`0 - (K - S) = S - K`.

**Library shortcut.** Mathlib has the identity in one lemma,
`max_zero_sub_max_neg_zero_eq_self (a) : max a 0 - max (-a) 0 = a`. It applies once you rewrite
`K - S` as `-(S - K)`. The case split above is the technique the later payoff problems need.

---

## Part 2 · `call_ge_intrinsic`

Statement: `S - K ≤ callPayoff K S ∧ 0 ≤ callPayoff K S`. The call pays at least its intrinsic value,
and never a negative amount. After `constructor` there are two goals, `S - K ≤ callPayoff K S` and
`0 ≤ callPayoff K S`, and no case split is needed. `exact` accepts a lemma whose statement matches the
goal once definitions are unfolded, so R6 and R7 apply directly; run `unfold callPayoff` (R1) first if
you want to see the `max` (`S - K ≤ max (S - K) 0` and `0 ≤ max (S - K) 0`).

**R6 · `exact le_max_left a b`** **closes** the goal. The lemma is `le_max_left a b : a ≤ max a b`.
Placeholders: `{α : Type} [LinearOrder α] (a b : α)`.

| Goal | Closed by |
|---|---|
| `⊢ a ≤ max a b` | `exact le_max_left a b` |

**R7 · `exact le_max_right a b`** **closes** the goal. The lemma is `le_max_right a b : b ≤ max a b`.
Placeholders: `{α : Type} [LinearOrder α] (a b : α)`.

| Goal | Closed by |
|---|---|
| `⊢ b ≤ max a b` | `exact le_max_right a b` |

`exact le_max_left _ _` also works: Lean fills the `_` from the goal.

**W2 · a floored price is at least the price and at least the floor** (guide W2): R1, `constructor`,
then R6 and R7.

```lean-goal
⊢ x ≤ floored L x ∧ L ≤ floored L x
⊢ x ≤ max x L ∧ L ≤ max x L
⊢ x ≤ max x L
⊢ L ≤ max x L
```

---

## Traps

- `rw [max_eq_left …]` rewrites the **first** `max` in the goal that fits. In the case `h : S ≤ K` that
  is `max (S - K) 0`, which equals `0`: start with `max_eq_right`. With the wrong lemma first,
  `linarith` fails on the side condition `0 ≤ S - K` with "linarith failed to find a contradiction".
- `ring` right after the case split fails and suggests `ring_nf`: it treats each `max` as an unknown
  and knows nothing about `h`. Remove both `max` first.
- `rcases` names both hypotheses `h` because the pattern is `h | h`; each lives in its own goal, so
  they do not clash.
- `grind` and `try?` are banned: either closes the identity in one step, which is not the point.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| replace the payoffs by their bodies | `unfold callPayoff putPayoff` | R1 |
| split on `K ≤ S` or `S ≤ K` | `rcases le_total K S with h \| h` | R2 |
| work on one case | `· tac` | TACTIC_STATES |
| `max a b → a` when `b ≤ a` | `rw [max_eq_left (by linarith)]` | R3, R5 |
| `max a b → b` when `a ≤ b` | `rw [max_eq_right (by linarith)]` | R4, R5 |
| a linear inequality from hypotheses | `linarith` | R5 |
| finish `S - K - 0 = S - K` | `ring` | TACTIC_STATES |
| split `A ∧ B` | `constructor` | TACTIC_STATES |
| `a ≤ max a b` / `b ≤ max a b` | `exact le_max_left _ _` / `exact le_max_right _ _` | R6, R7 |
| one-lemma identity `max a 0 - max (-a) 0 = a` | `max_zero_sub_max_neg_zero_eq_self` | Part 1 |
| see the state | infoview | |
