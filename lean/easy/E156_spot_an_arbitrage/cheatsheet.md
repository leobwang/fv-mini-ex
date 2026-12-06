# E156 · Spot an arbitrage: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `structure`, `def`, `∧`, `∨`, `∃`, `¬` and
`norm_num`. **New here:** the quantitative-finance topic's frozen market block, which every later
pricing problem re-declares word for word:

- a one-period `Market Ω n`: `n` assets indexed by `Fin n`, a type `Ω` of states of the world, the
  price `price i` of asset `i` today and its payoff `payoff i ω` tomorrow in state `ω`;
- a portfolio `θ : Fin n → ℝ`, holding `θ i` units of asset `i` (negative means short: borrowed and
  sold), with fractional holdings, short sales and no transaction costs;
- `cost M θ = ∑ i, θ i * price i` (paid today) and `value M θ ω = ∑ i, θ i * payoff i ω` (received
  tomorrow in state `ω`);
- `IsArbitrage M θ`: `cost ≤ 0`, `value ≥ 0` in every state, and `cost < 0` or `value > 0` in some
  state (money for nothing, at no risk); `NoArbitrage M`: no portfolio is an arbitrage;
- the bond (riskless asset) costs 1 and pays `1 + r` in every state, where `r` is the interest rate
  per period; it is asset 0, the stock is asset 1.

On the Lean side: vector literals `![a, b]`, sums over `Fin 2`, case splits on a `Bool` state, and
choosing a side of `∨` with a witness.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as
  `[AddCommMonoid β]` is a requirement on `β` (a *type class*); each entry says which familiar types
  meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Market Bool 2` | a market with 2 assets (`Fin 2 = {0, 1}`) and two states, `true` (up) and `false` (down) |
| `bondStock.price i`, `bondStock.payoff i ω` | the fields of the market: price of asset `i`, its payoff in state `ω` |
| `![-100, 1]` | the vector with entries `-100` (asset 0) and `1` (asset 1): borrow 100 in bonds, buy one share |
| `![-100, 1] 0` | entry 0 of that vector, `-100` (R5) |
| `∑ i, f i`, `∑ x, f x` | the sum over every index of `Fin 2`, that is `f 0 + f 1` (R4) |
| `![fun x => 1, fun b => …] 1 false` | the payoff function of asset 1, applied to the state `false` |
| `if b = true then 105 else 101` | how Lean prints `if b then 105 else 101` for `b : Bool` (R8) |
| `case false`, `case true` | the goals for the two states after `cases b` (R7) |
| `¬A` | `A → False` (R10) |

---

## Part 1 · `spot_an_arbitrage`

Statement: `IsArbitrage bondStock ![-100, 1]`. Borrow 100 (sell 100 bonds) and buy one share of
stock. Today this costs `-100 * 1 + 1 * 100 = 0`. Tomorrow it pays `-100 * 1 + 1 * 105 = 5` up and
`-100 * 1 + 1 * 101 = 1` down: never negative, and positive in state `true`. The stock beats the bond
in every state, so its price 100 is too low.

### Splitting the definition

**R1 · `unfold Both`** changes the **goal**: a defined predicate is replaced by its body. Optional:
`refine` (R2) sees through the definition by itself, but `unfold IsArbitrage` shows the three
conditions to prove. Placeholders: the guide's own `def Both (A B : Prop) : Prop := A ∧ B`,
`(A B : Prop)`. Use `unfold D at h` to do the same to a hypothesis `h`.

| Before | After |
|---|---|
| `⊢ Both A B` | `⊢ A ∧ B` |

**R2 · `refine ⟨?_, ?_, Or.inr ⟨w, ?_⟩⟩`** changes the **goal list**: one goal becomes three, and the
last one is already specialised to the right side of `∨` at the witness `w`. `Or.inr` proves `C ∨ E`
from a proof of `E`; `Or.inl` would need `C`. `⟨w, ?_⟩` proves `∃ x, D x` from `D w`.
Placeholders: `{α : Type} (A B C : Prop) (D : α → Prop) (w : α)`.

| Before | After |
|---|---|
| `⊢ A ∧ B ∧ (C ∨ ∃ x, D x)` | `⊢ A`, `⊢ B`, `⊢ D w` |

### Unfolding to numbers

Each of the three goals is plain arithmetic once the definitions are unfolded. R3–R5 and R8 are the
steps; R9 (`norm_num` with the definition names) runs all of them at once.

**R3 · `simp only [total, ex]`** changes the **goal**: each defined name is replaced by its body, and a
field read off a record just built, `{ fst := 2, snd := 3 }.fst`, reduces to `2`. Placeholders: the
guide's own record `Pair` with fields `fst snd : ℝ`, `total p = p.fst + p.snd` and `ex` with
`fst := 2`, `snd := 3`. In the exercise the names are `cost` (or `value`) and `bondStock`.

| Before | After |
|---|---|
| `⊢ P (total ex)` | `⊢ P (2 + 3)` |

**R4 · `rw [Fin.sum_univ_two]`** changes the **goal**: a sum over `Fin 2` becomes two terms. The lemma
is `∑ i, f i = f 0 + f 1`. Placeholders: `{β : Type} [AddCommMonoid β] (f : Fin 2 → β)` (β has a
commutative `+` with `0`; `ℝ` qualifies). `simp` and `norm_num` apply it by themselves.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1)` |

**R5 · `simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]`** changes the
**goal**: entries of a vector literal are read off. Placeholders: `{α : Type} (a b : α)`. `simp` and
`norm_num` apply these lemmas by themselves. An entry of a vector of functions, such as
`![f, g] 1 false`, becomes `g false`, which Lean then evaluates.

| Before | After |
|---|---|
| `⊢ P (![a, b] 0) ∧ P (![a, b] 1)` | `⊢ P a ∧ P b` |

### A statement for every state

**R6 · `intro b`** changes the **goal and the context**: the `∀` moves into the context as a fresh
name. Placeholders: `(P : Bool → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (b : Bool), P b` | `b : Bool ⊢ P b` |

**R7 · `cases b`** changes the **goal list and the context**: `b : Bool` leaves the context, and there is
one goal for each value, `false` first. Placeholders: `(P : Bool → Prop) (b : Bool)`. Use
`cases b <;> tac` to run `tac` on both.

| Before | After |
|---|---|
| `b : Bool ⊢ P b` | `⊢ P false`, `⊢ P true` |

**R8 · `simp only [↓reduceIte, Bool.false_eq_true]`** changes the **goal**: an `if` on a known Boolean
becomes one of its branches. `Bool.false_eq_true` turns the condition `false = true` into `False`, and
`↓reduceIte` picks the branch. Placeholders: `{α : Type} (x y : α)`. `simp` and `norm_num` do this by
themselves.

| Before | After |
|---|---|
| `⊢ P (if true = true then x else y) ∧ P (if false = true then x else y)` | `⊢ P x ∧ P y` |

**R9 · `norm_num [total, ex]`** **closes** a goal that is plain numbers once the named definitions are
unfolded. The names in brackets are unfolded as in R3; `norm_num` applies R4, R5 and R8 by itself and
then decides the equality or inequality of real numerals. Plain `simp` would stop at goals such as
`100 ≤ 101` over `ℝ`.

**W1 · one portfolio's payoff in one state, step by step** (guide W1, on the guide's own payoff
table `pay = ![fun _ => 2, fun b => if b then 7 else 3]` and the portfolio `![-1, 1]`): R3
(`simp only [pay]`), R4, R5, R8, then R9.

```lean-goal
⊢ 0 ≤ ∑ i, ![-1, 1] i * pay i false
⊢ 0 ≤ ∑ x, ![-1, 1] x * ![fun x => 2, fun b => if b = true then 7 else 3] x false
⊢ 0 ≤ -1 * 2 + 1 * if false = true then 7 else 3
⊢ 0 ≤ -1 * 2 + 1 * 3
```

After R4 the goal is the two-term sum (too long to show here); R5 reads off the entries, and Lean
applies the payoff function `fun b => …` to `false` on the way. `norm_num` closes the last goal.

**W2 · the same in every state** (guide W2): R6 and R7 give one goal per state, and
`cases b <;> norm_num [pay]` closes both: R9 runs R3–R5 and R8 by itself.

| Before | After `intro b` |
|---|---|
| `⊢ ∀ (b : Bool), 0 ≤ ∑ i, ![-1, 1] i * pay i b` | `b : Bool ⊢ 0 ≤ ∑ i, ![-1, 1] i * pay i b` |

---

## Part 2 · `bondStock_not_noArbitrage`

Statement: `¬ NoArbitrage bondStock`. The market is not arbitrage-free. `NoArbitrage bondStock` is by
definition `∀ θ, ¬ IsArbitrage bondStock θ`, and Part 1 gives one `θ` that is an arbitrage.

**R10 · `intro h`** on a negation changes the **goal and the context**. `¬ A` is defined as
`A → False`, so `intro` assumes `A` and leaves `False` to prove. Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `⊢ ¬A` | `h : A ⊢ False` |

**R11 · `exact h x hx`** **closes** `False`. With `h : ∀ y, ¬ A y`, `h x` is a proof of `¬ A x`, which
is `A x → False`; applied to `hx : A x` it gives `False`. Placeholders:
`{α : Type} (A : α → Prop) (x : α)`. In the exercise, `h : NoArbitrage bondStock` already has this
shape: Lean unfolds `NoArbitrage` when you apply `h`, so no `unfold` is needed.

**W3 · one example refutes "nothing works"** (guide W3): R10, then `exact h 3 h3` (R11).

| Before | After `intro h` |
|---|---|
| `⊢ ¬∀ (n : ℕ), ¬A n` | `h : ∀ (n : ℕ), ¬A n ⊢ False` |

---

## Traps

- The cost of `![-100, 1]` is exactly `0`, not negative. `Or.inl` (or `refine ⟨?_, ?_, Or.inl ?_⟩`)
  leaves the goal `cost bondStock ![-100, 1] < 0`, which `norm_num` reduces to `False`: take `Or.inr`
  with a state where the payoff is positive.
- Name the market as well as the function: `norm_num [cost]` without `bondStock` stops at
  `bondStock.price 1 ≤ 100 * bondStock.price 0`, because the fields of `bondStock` stay unknown.
- Split on the state before evaluating the payoff: `norm_num [value, bondStock]` on the `∀ ω` goal
  after only `intro b` stops at `100 ≤ if b = true then 105 else 101`. Run `cases b` (R7) first.
- `simp [cost, bondStock]` does the unfolding but may stop at a numeric goal over `ℝ` such as
  `100 ≤ 101`; `norm_num` finishes it.
- Asset order is frozen in every problem of this topic: the bond first, then the stock, then any
  derivatives. Entry `i` of a portfolio vector is the holding of asset `i`.
- The one-line route `norm_num [IsArbitrage, cost, value, bondStock]` exists, but it picks no witness
  for you to read; the split route shows which state makes the arbitrage.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| see the three conditions | `unfold IsArbitrage` | R1 |
| split, take the right side of `∨` at a state | `refine ⟨?_, ?_, Or.inr ⟨true, ?_⟩⟩` | R2 |
| unfold a function and the market | `simp only [cost, bondStock]` | R3 |
| `∑` over `Fin 2` → two terms | `rw [Fin.sum_univ_two]` | R4 |
| entries of `![a, b]` | `simp` | R5 |
| a goal `∀ ω` | `intro b` | R6 |
| one goal per state | `cases b` | R7 |
| `if` on a known state | `simp` | R8 |
| unfold and finish the numbers | `norm_num [value, bondStock]` | R9 |
| prove `¬ A` | `intro h` | R10 |
| use `h : ∀ θ, ¬ A θ` against a known `hθ : A θ₀` | `exact h θ₀ hθ` | R11 |
| see the state | infoview | |
