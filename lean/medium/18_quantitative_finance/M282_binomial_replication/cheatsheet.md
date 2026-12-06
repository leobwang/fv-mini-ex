# M282 · Replicating a claim in the binomial model: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033);
[E155](../../../easy/E155_risk_neutral_probability/problem.lean): the binomial conventions (`u`, `d`, `r`,
`d < u`), the risk-neutral `q r u d = (1 + r - d) / (u - d)`, and `field_simp` after a nonzero fact;
[M277](../M277_no_arbitrage_dominance/problem.lean): the one-period market block (`Market`, `cost`, `value`,
`IsArbitrage`, `NoArbitrage`, first met in
[E156](../../../easy/E156_spot_an_arbitrage/problem.lean)) and the "this portfolio would be an arbitrage"
contradiction (R15–R19 repeat it).

**New here:** the binomial market as a `Market Bool 2`, `∃!` (exactly one), solving two linear
equations with `field_simp` and `linear_combination`, comparing functions on `Fin 2` entry by entry, sums
over `Fin 3`, and using an earlier theorem of the same file. The finance:

- **Claim** (or *derivative*, *contingent claim*): a contract that pays `V b` tomorrow in state `b`. A
  call option on the stock with strike `K` is the claim `V b = max (stock payoff in b - K) 0`.
- **Replicating portfolio**: a portfolio of bond and stock that pays exactly `V b` in every state `b`. In
  the binomial market there is exactly one (Part 1): the market is **complete**.
- **Delta hedge** `Δ = (V true - V false) / ((u - d) * S0)`: the stock holding of the replicating
  portfolio, the change in the claim's payoff per unit change in the stock's payoff. The bond holding
  `(u * V false - d * V true) / ((u - d) * (1 + r))` finances the rest.
- **Risk-neutral price**: `(q * V true + (1 - q) * V false) / (1 + r)`, the claim's payoffs weighted by
  `q` and `1 - q` and discounted by `1 + r`. Part 2: it is what replication costs, whether or not
  `0 < q < 1`.
- **Law of one price**: two things with the same payoff in every state must have the same price, or
  "buy the cheap one, sell the dear one" is an arbitrage. Part 3: the claim's price must be its
  replication cost.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℝ → Prop`). The step changes only the part inside `P (…)`, wherever
  it sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type; `Q : Bool → Prop` is any statement
  about a Boolean.
- The guide's own objects are a two-item `Stall` (`tag i` = price of item `i` today, `worth i w` = its worth
  tomorrow in weather `w`), the stall `rainStall p a b` (water at 1, umbrellas at `p` worth `a` in rain and
  `b` otherwise), `basket s k w` (what `k i` units of each item are worth) and `Bargain c v` (a free
  lunch). They are not the exercise's objects.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `binom S0 u d r : Market Bool 2` | the binomial market: asset 0 the bond, asset 1 the stock; states `true` (up), `false` (down) |
| `![1, S0]`, `![a, b] 0`, `![a, b] 1` | the vector with entries `1`, `S0`; its entry `0` is `a`, its entry `1` is `b` (R2) |
| `(binom S0 u d r).payoff 1 false` | what the stock pays in the down state; `simp [binom]` turns it into `d * S0` (R3) |
| `θ 0 * (1 + r) + θ 1 * (u * S0)` | what `θ` pays in the up state: `θ 0` bonds and `θ 1` shares |
| `∃! θ, P θ` | exactly one `θ` has `P θ` (R8) |
| `(fun θ => …) y` | the function `fun θ => …` applied to `y`: `…` with `y` for `θ`; `intro` and `simp` do the substitution |
| `binomClaim S0 u d r c V : Market Bool 3` | the same market with the claim added as asset 2, price `c` |
| `![θ 0, θ 1, -1]` | hold `θ 0` bonds and `θ 1` shares (the replica), and sell one claim |
| `case false`, `case true` | the two goals that `cases b` made (R4) |
| `(fun i => i) ⟨0, ⋯⟩` | the index `0 : Fin 2` as `fin_cases` prints it; `simp` turns it into `0` (R9) |
| `case a` | the goals that `apply le_antisymm` made (R14) |
| `¬A` | `A → False` |

---

## Part 1 · `replication_exists_unique`

Statement: for every claim `V` there is exactly one portfolio `θ : Fin 2 → ℝ` of bond and stock with
`value (binom S0 u d r) θ b = V b` for both states `b`. In equations, with `x = θ 0` and `y = θ 1`:
`x * (1 + r) + y * (u * S0) = V true` and `x * (1 + r) + y * (d * S0) = V false`. Two linear equations in two
unknowns, with exactly one solution because `u ≠ d`, `S0 ≠ 0` and `1 + r ≠ 0`.

### Reading off a two-asset market

**R1 · `Fin.sum_univ_two`** changes the **goal**: `∑ i, f i = f 0 + f 1` for `f : Fin 2 → ℝ`. `simp`
applies it by itself. Placeholders: `(f : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1)` |

**R2 · `Matrix.cons_val_zero`, `Matrix.cons_val_one`** change the **goal**: `![a, b] 0 = a` and
`![a, b] 1 = b`. `simp` applies both by itself. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (![a, b] 0 + ![a, b] 1)` | `⊢ P (a + b)` |

**R3 · `simp [d]`** changes the **goal**: a field of a `def` built with `where` (here `tag` of `rainStall`)
becomes the value written in the `def`, and R2 reads off the entry. `simp` does not look inside the `def`
unless you name it. In the exercise, name `binom` (and `binomClaim` in Part 3). Placeholders:
`(p a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((rainStall p a b).tag 1)` | `⊢ P p` |

**W1: what a basket is worth if it rains.** `simp [basket, rainStall]` proves
`basket (rainStall p a b) k true = k 0 + k 1 * a`: it unfolds `basket`, expands the sum (R1), reads the
fields (R3) and the entries (R2), and simplifies `if true then a else b`. Without `rainStall` it stops at

```lean-goal
⊢ k 0 * (rainStall p a b).worth 0 true + k 1 * (rainStall p a b).worth 1 true = k 0 + k 1 * a
```

**R4 · `cases b`** changes the **goal list**: for `b : Bool`, the goal becomes one goal with `false` for
`b` and one with `true`, in that order. Placeholders: `(Q : Bool → Prop) (b : Bool)`.

| Before | After |
|---|---|
| `b : Bool ⊢ Q b` | `⊢ Q false`, `⊢ Q true` |

### Nonzero denominators

**R5 · `h.ne'`** proves `b ≠ a` from `h : a < b` (the lemma `LT.lt.ne'`). So `hdu.ne' : u ≠ d` (and
`hS0.ne' : S0 ≠ 0`). Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `h : a < b ⊢ b ≠ a` | no goal (`exact h.ne'`) |

**R6 · `sub_ne_zero`** changes the **goal**: `sub_ne_zero : a - b ≠ 0 ↔ a ≠ b`. As a term,
`sub_ne_zero.2 h : a - b ≠ 0` for `h : a ≠ b`, so `sub_ne_zero.2 hdu.ne' : u - d ≠ 0`. Placeholders:
`(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ a - b ≠ 0` | `⊢ a ≠ b` |

**R7 · `linarith`** **closes** a goal `x ≠ y` when `x = y` contradicts linear hypotheses: `1 + r ≠ 0`
from `hr : -1 < r`. Placeholders: `(a x : ℝ)`.

| Before | After |
|---|---|
| `h : a < x ⊢ x - a ≠ 0` | no goal |

### Exactly one

**R8 · `refine ⟨x, ?_, ?_⟩`** changes the **goal list**: `∃! y, P y` means "`P x` for some `x`, and every
`y` with `P y` is that `x`". Give the `x`; two goals remain. They show `P` as `fun y => P y` applied to the
argument: `intro` (or `simp`) does the substitution. Placeholders: `{α : Type} (P : α → Prop) (x : α)`.

| Before | After |
|---|---|
| `⊢ ∃! y, P y` | `⊢ (fun y => P y) x`, `⊢ ∀ (y : α), (fun y => P y) y → y = x` |

**R9 · `funext i`, then `fin_cases i`, then `simp`** change the **goal list**: two functions on `Fin 2` are
equal when their entries at `0` and `1` are. `funext i` asks for an arbitrary entry, `fin_cases i` splits
it into `0` and `1` (printed `(fun i => i) ⟨0, ⋯⟩`), and `simp` cleans up and reads off `![a, b]` (R2).
Placeholders: `(f : Fin 2 → ℝ) (a b : ℝ)`.

| Before | After `funext i` | After `fin_cases i` | After `all_goals simp` |
|---|---|---|---|
| `⊢ f = ![a, b]` | `i : Fin 2 ⊢ f i = ![a, b] i` | `⊢ f ((fun i => i) ⟨0, ⋯⟩) = ![a, b] ((fun i => i) ⟨0, ⋯⟩)`, `⊢ f ((fun i => i) ⟨1, ⋯⟩) = ![a, b] ((fun i => i) ⟨1, ⋯⟩)` | `⊢ f 0 = a`, `⊢ f 1 = b` |

**R10 · `field_simp`** changes the **goal**: it multiplies out every denominator it can prove nonzero
from the context, leaving an equation without division. Put the nonzero facts in the context first
(R5–R7); a denominator it cannot see is nonzero stays, and the `ring` or `linear_combination` after it
fails. Placeholders: `(a b x : ℝ) (hb : b ≠ 0)`.

| Before | After |
|---|---|
| `hb : b ≠ 0 ⊢ x = a / b` | `hb : b ≠ 0 ⊢ x * b = a` |

**R11 · `linear_combination e`** **closes** an equation that follows from equation hypotheses by adding
multiples of them: with `e = c₁ * h₁ - c₂ * h₂` it checks, by `ring`, that (left side − right side of the
goal) equals `c₁ * (left − right of h₁) - c₂ * (left − right of h₂)`. The coefficients may be expressions
such as `u` and `d`. To find them, ask which multiples make the unwanted unknown cancel. Placeholders:
`(x y a b : ℝ)`.

| Before | After |
|---|---|
| `h₁ : x + y = a, h₂ : x - y = b ⊢ 2 * x = a + b` | no goal (`linear_combination h₁ + h₂`) |

**W2: a 2×2 system with exactly one solution.** In the guide, `x 0 + x 1 = a` and `s * x 1 = b` with
`hs : s ≠ 0` have the one solution `![a - b / s, b / s]`. The proof is R8, then `simp` and `field_simp` for
the first goal; for the second, `intro x hx`, `obtain ⟨h₁, h₂⟩ := hx`, R9, and in each entry `simp`,
R10 and R11 (`linear_combination s * h₁ - h₂` for entry 0, `linear_combination h₂` for entry 1). After R8
the first goal is

```lean-goal
⊢ (fun x => x 0 + x 1 = a ∧ s * x 1 = b) ![a - b / s, b / s]
```

---

## Part 2 · `replication_cost`

Statement: any `θ` that replicates `V` costs `(q r u d * V true + (1 - q r u d) * V false) / (1 + r)`. No
new entries: rewrite `V true` and `V false` backwards with `hθ` (`rw [← hθ true, ← hθ false]`, a
generic `rw [← h]`), so that the goal speaks only about `θ`; then `simp` with `cost`, `value`, `binom`
and `q` (R1–R3), R10 with `hud` and `hr1` in the context, and `ring`. The identity behind the `ring` is
E155's `q * u + (1 - q) * d = 1 + r`: the price is `θ 0 + θ 1 * S0` because weighting the two payoffs by
`q` and `1 - q` turns `u * S0` and `d * S0` into `(1 + r) * S0`.

---

## Part 3 · `law_of_one_price`

Statement: if the claim also trades, at price `c` (asset 2 of `binomClaim S0 u d r c V`), and that market
has no arbitrage, then `c` is the price of Part 2. Take the replica `θ` of Part 1. If `c` were above
its cost, "sell the claim, buy the replica" (`![θ 0, θ 1, -1]`) would earn money today and pay
`V b - V b = 0` tomorrow; if below, the opposite trade `![-θ 0, -θ 1, 1]` would.

### Using an earlier theorem; three assets

**R12 · `obtain ⟨x, hx, -⟩ := h`** changes the **context**: `h : ∃! x, P x` gives the witness `x` and
`hx : P x`; the `-` drops the uniqueness part. `h` may be an earlier theorem applied to its arguments:
`obtain ⟨θ, hθ, -⟩ := replication_exists_unique S0 u d r hS0 hr hdu V`. Placeholders:
`{α : Type} (P : α → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `h : ∃! x, P x ⊢ G` | `x : α, hx : P x ⊢ G` |

**R13 · `Fin.sum_univ_three`** changes the **goal**: `∑ i, f i = f 0 + f 1 + f 2` for `f : Fin 3 → ℝ`.
Unlike R1, `simp` does **not** apply it by itself: name it in the `simp` call. Placeholders:
`(f : Fin 3 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1 + f 2)` |

### Two inequalities, each by contradiction

**R14 · `apply le_antisymm`** changes the **goal list**: `le_antisymm : a ≤ b → b ≤ a → a = b`, so `a = b`
becomes `a ≤ b` and `b ≤ a`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `⊢ a = b` | `⊢ a ≤ b`, `⊢ b ≤ a` |

**R15 · `by_contra h`** changes the **goal and the context**: assume `h : ¬G`, prove `False`.
Placeholders: `(G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ¬G ⊢ False` |

**R16 · `rw [not_le] at h`** changes the **context**: `not_le : ¬a ≤ b ↔ b < a`. Only for readability:
`linarith` reads `¬a ≤ b` too. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `h : ¬a ≤ b ⊢ b < a` | `h : b < a ⊢ b < a` |

**R17 · `apply hN x`** changes the **goal**: with `hN : ∀ x, ¬A x`, the goal `False` becomes `A x`.
`hM : NoArbitrage (binomClaim S0 u d r c V)` has this shape once unfolded, and `apply` unfolds it.
Placeholders: `{α : Type} (A : α → Prop) (x : α)`.

| Before | After |
|---|---|
| `⊢ False` | `⊢ A x` |

**R18 · `refine ⟨?_, fun ω => ?_, Or.inl ?_⟩`** changes the **goal list**: the three parts of
`A ∧ (∀ ω, B ω) ∧ (C ∨ D)` become three goals, taking the left side `C` of the `∨`. `refine` sees through
`IsArbitrage`. Placeholders: `{Ω : Type} (A C D : Prop) (B : Ω → Prop)`.

| Before | After |
|---|---|
| `⊢ A ∧ (∀ (ω : Ω), B ω) ∧ (C ∨ D)` | `⊢ A`, `ω : Ω ⊢ B ω`, `⊢ C` |

**R19 · `linarith`** **closes** a goal `<`, `≤` or `=` that follows linearly from the hypotheses. It treats
`cost (binom S0 u d r) θ`, `V b` and the like as unknowns. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `h : a < b, hc : c = b - a ⊢ 0 < c` | no goal |

**W3: both ways round a mispricing gives a bargain.** From `hN : ∀ k, ¬Bargain (k * (a - b)) 0`, prove
`a = b`: R14, then in each goal R15, R16, `apply hN (-1)` (first goal) or `apply hN 1` (second), R18 and
R19. The trade that profits changes sign with the direction of the mispricing, exactly as in Part 3.

---

## Traps

- `simp [value]` alone stops at `(binom S0 u d r).payoff 1 false`: name `binom` (R3, W1). In Part 3 name
  `binomClaim` and `binom`, and add `Fin.sum_univ_three` (R13), which `simp` does not use by itself.
- `field_simp` needs every denominator's nonzero fact in the context: `hud : u - d ≠ 0` and
  `hr1 : 1 + r ≠ 0`. Without one, it leaves that division and `ring` fails. (It reads `S0 ≠ 0` off
  `hS0 : 0 < S0` by itself, but not `u - d ≠ 0` off `hdu : d < u`.)
- `field_simp` cannot read `![p, s] 0`: run `simp` first, so that it sees the entries (R2).
- After R8, the goals show `(fun θ => …) y`; `intro` removes the `fun` (step 4 and step 5 start with it).
- `cases b` puts the `false` goal first: there `rw [hdown]`, then `rw [hup]` in the `true` goal.
- In `hval'` the two `if`s of the stock payoff are different terms (one has `-θ 1`), so `ring` alone cannot
  match them: run `cases b` before `simp`, as the SKELETON says.
- A `have` belongs to one proof. Part 3 can use Parts 1 and 2 because they are theorems, applied to
  arguments: `replication_cost S0 u d r hr hdu V θ hθ`.
- Nothing assumes `d < 1 + r < u`: Parts 1 and 2 hold for any `d < u`. Part 3 assumes no arbitrage in the
  3-asset market instead.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| what a portfolio pays in a state | `intro θ; simp [value, binom]` | R1–R3, W1 |
| one goal per state | `cases b` | R4 |
| `u - d ≠ 0`, `1 + r ≠ 0` (and `S0 ≠ 0` if needed) | `sub_ne_zero.2 hdu.ne'`, `by linarith`, `hS0.ne'` | R5–R7 |
| prove `∃! θ, P θ` | `refine ⟨θ₀, ?_, ?_⟩` | R8 |
| prove `θ = ![a, b]` | `funext i; fin_cases i`, then `simp` in each goal | R9 |
| clear denominators | `field_simp` (nonzero facts in context) | R10 |
| solve with the two state equations | `linear_combination c₁ * h₁ - c₂ * h₂` | R11, W2 |
| use an `∃!` theorem | `obtain ⟨θ, hθ, -⟩ := thm args` | R12 |
| cost/value in the 3-asset market | `simp [cost, binomClaim, binom, Fin.sum_univ_three]`, then `ring` | R13 |
| prove `a = b` by two `≤` | `apply le_antisymm` | R14 |
| each `≤`: build an arbitrage | `by_contra h; rw [not_le] at h; apply hM φ; refine ⟨?_, fun b => ?_, Or.inl ?_⟩` | R15–R18, W3 |
| finish a linear goal | `linarith` | R19 |
| see the state | infoview | |
