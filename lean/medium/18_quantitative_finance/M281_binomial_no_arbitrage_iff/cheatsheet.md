# M281 · The one-step binomial model is arbitrage-free iff d < 1 + r < u: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033);
[E156](../../../easy/E156_spot_an_arbitrage/problem.lean): the one-period market of topic 18 (`Market`,
`cost`, `value`, `IsArbitrage`, `NoArbitrage`), vectors `![a, b]`, `cases` on a `Bool`; and
[M277](../M277_no_arbitrage_dominance/problem.lean): proof by contradiction that builds an arbitrage
(`by_contra`, `rw [not_le] at h` / `rw [not_lt] at h`, `apply hM θ`, `refine ⟨?_, fun ω => ?_, …⟩`).

**New here:** an `↔` proved in two directions, `nlinarith` for inequalities with products, naming many
hypotheses at once with `rintro`/`rcases`, and a *certificate*: an identity with positive weights that
rules out every portfolio at once. Finance notions:

- **One-step binomial model.** Tomorrow the stock goes up or down. One unit costs `S0` today and is
  worth `u * S0` (up) or `d * S0` (down). `u` and `d` are *gross factors*: `u = 1.1` means +10 %.
- **Bond, riskless rate.** One bond costs 1 today and pays `1 + r` tomorrow in every state. `1 + r` is
  its *gross return*; `-1 < r` says the bond pays a positive amount (`0 < 1 + r`). At `r = -1` the bond
  costs 1 and pays 0, and shorting it (`![-1, 0]`) is an arbitrage.
- **Borrowing and lending.** Holding `θ 0 > 0` bonds is lending `θ 0`; `θ 0 < 0` is borrowing.
- **Short sale.** Holding `θ 1 < 0` shares: you receive `|θ 1| * S0` today and owe the stock's value
  tomorrow.
- **The two arbitrages.** If `1 + r ≤ d`, the stock never does worse than the bond, and does strictly
  better in the up state (`d < u`): borrow `S0`, buy one share (`![-S0, 1]`). If `u ≤ 1 + r`, the bond
  never does worse than the stock, and does strictly better in the down state: short one share, lend
  `S0` (`![S0, -1]`). At the boundary (`1 + r = d` or `u = 1 + r`) the two tie in one state, so the
  arbitrage's strict gain comes from the other state: that state is the witness in `Or.inr ⟨ω, …⟩`.
- **Risk-neutral probability.** `q = (1 + r - d) / (u - d)` (the frozen `q` of topic 18, E155). Given
  `d < u` (the hypothesis `hdu`), it lies strictly between 0 and 1 exactly when `d < 1 + r < u`. The
  exercise uses the weights `q * (u - d) = 1 + r - d` and `(1 - q) * (u - d) = u - (1 + r)`: the same
  weights without the division.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`.
- Placeholders are written as Lean binders. `{α : Type}` is any type; `(A B : Prop)` are any statements.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `binom S0 u d r : Market Bool 2` | the binomial market: states `true` (up) and `false` (down); asset 0 the bond, asset 1 the stock |
| `![-S0, 1]` | the portfolio with `-S0` bonds (borrow `S0`) and 1 share; `![a, b] 0 = a`, `![a, b] 1 = b` |
| `θ 0`, `θ 1` | the bond and stock holdings of the portfolio `θ : Fin 2 → ℝ` |
| `cost (binom S0 u d r) θ` | `θ 0 * 1 + θ 1 * S0`; `simp` writes it `θ 0 + θ 1 * S0` |
| `value (binom S0 u d r) θ true` | `θ 0 * (1 + r) + θ 1 * (u * S0)`, the payoff in the up state |
| `A ↔ B` | `A` if and only if `B`: both `A → B` and `B → A` |
| `case mp`, `case mpr` | the `→` and `←` directions after `constructor` on `↔` (R1) |
| `case refine_3`, `case false`, `case inl` | the third goal of `refine`, the `false` case of `cases`, the left case of `rcases` |
| `¬A` | `A → False` |

---

## Part 1 · `binomial_no_arbitrage_iff`

Statement: with `0 < S0`, `-1 < r` and `d < u`, the binomial market has no arbitrage iff
`d < 1 + r ∧ 1 + r < u`. (→): if `1 + r ≤ d` or `u ≤ 1 + r`, one of the two arbitrages above exists.
(←): for any portfolio θ,
`(1 + r - d) * value θ true + (u - (1 + r)) * value θ false = (u - d) * (1 + r) * cost θ`.
Both weights and the multiple `(u - d) * (1 + r)` are positive, so a cost `≤ 0` and payoffs `≥ 0`
force the cost and both payoffs to be 0: no arbitrage.

### An `↔`: two directions

**R1 · `constructor` on `A ↔ B`** changes the **goal list**: an `↔` becomes its two directions, named
`mp` (`→`) and `mpr` (`←`). Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R2 · `intro h`** changes the **goal and the context**: a goal `A → B` loses its premise, which joins the
context as `h`. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A → B` | `h : A ⊢ B` |

### Contradiction: building an arbitrage

**R3 · `by_contra h`** changes the **goal and the context**: to prove `G`, assume `h : ¬G` and prove
`False`. Placeholders: `(G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : ¬G ⊢ False` |

**R4 · `rw [not_lt] at h`** changes the **context**: `not_lt : ¬a < b ↔ b ≤ a`, so `h : ¬d < 1 + r`
reads `h : 1 + r ≤ d`. For readability only: `nlinarith` (R9) reads the `¬` form as it is.
Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `h : ¬a < b ⊢ b ≤ a` | `h : b ≤ a ⊢ b ≤ a` |

**R5 · `apply hN ![x, y]`** changes the **goal**: with `hN : ∀ v, ¬A v`, the goal `False` becomes `A` at
the vector `![x, y]`. `hM : NoArbitrage (binom S0 u d r)` has this shape once unfolded, and `apply`
unfolds it. Placeholders: `(A : (Fin 2 → ℝ) → Prop) (x y : ℝ)`.

| Before | After |
|---|---|
| `⊢ False` | `⊢ A ![x, y]` |

**R6 · `refine ⟨?_, fun ω => ?_, Or.inr ⟨w, ?_⟩⟩`** changes the **goal list**: the three parts of
`A ∧ (∀ ω, B ω) ∧ (C ∨ ∃ ω, D ω)` become three goals. `fun ω => ?_` puts a new `ω` into the second
goal's context; `Or.inr ⟨w, ?_⟩` takes the right side of `∨` at the witness `w`. Both arbitrages cost
exactly 0, so the right side is the one to take. Placeholders:
`{Ω : Type} (A C : Prop) (B D : Ω → Prop) (w : Ω)`.

| Before | After |
|---|---|
| `⊢ A ∧ (∀ (ω : Ω), B ω) ∧ (C ∨ ∃ ω, D ω)` | `⊢ A`, `ω : Ω ⊢ B ω`, `⊢ D w` |

### Computing a two-asset sum

**R7 · `simp [spend, kiosk]`, `simp [resell, kiosk]`** changes the **goal**: naming the definitions unfolds them, and `simp`
then evaluates the sum over `Fin 2` by itself (`Fin.sum_univ_two : ∑ i, f i = f 0 + f 1`), reads the
entries of `![…]`, picks the branch of `if true …`/`if false …` and tidies the arithmetic. In the
guide, `spend s w = ∑ i, w i * s.tag i` and `resell s w t = ∑ i, w i * s.resale i t` play the roles
of `cost` and `value`, and `kiosk a k` the role of `binom`. In the exercise write `simp [cost, binom]`
and `simp [value, binom]`. When the result is an equation that holds, `simp` closes it.
Placeholders: `(a k : ℝ) (w : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ spend (kiosk a k) w = w 0 + w 1 * a` | no goal |
| `⊢ 0 ≤ resell (kiosk a k) ![-1, 1] true` | `⊢ 2 ≤ k * a` |

**R8 · `cases b`** changes the **goal list**: a `b : Bool` in the goal is replaced by each of its values,
`false` first. Placeholders: `(P : Bool → Prop) (b : Bool)`.

| Before | After |
|---|---|
| `b : Bool ⊢ P b` | `⊢ P false`, `⊢ P true` |

### Inequalities with products

**R9 · `nlinarith`** **closes** a goal `<`, `≤` or `=` (or `False`) that follows linearly from the
hypotheses and their pairwise products. `linarith` treats `a * b` as an unknown of its own and fails on
`a * b ≤ c * a`; `nlinarith` multiplies `0 < a` by `b ≤ c` and succeeds. It does not instantiate a `∀`
(see R12), and it multiplies only two hypotheses at a time, so a product it needs as one factor must
be in the context first (R11). Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `ha : 0 < a, h : b ≤ c ⊢ a * b ≤ c * a` | no goal |

**W1: a deal that never loses, weather by weather.** In the guide, `kiosk a k`'s item 0 costs 1 and
resells for 2, item 1 costs `a` and resells for `k * a` (sunny) or `a` (rainy). With `2 ≤ a` and
`1 ≤ k`, prove `∀ t, 0 ≤ resell (kiosk a k) ![-1, 1] t`: `intro t`, then `cases t <;> simp [resell, kiosk]`
(R8, R7) leaves

```lean-goal
⊢ 2 ≤ a
⊢ 2 ≤ k * a
```

The first is linear (`linarith`); the second needs the product of `2 ≤ a` and `1 ≤ k` (`nlinarith`, R9).

### Naming many hypotheses at once

**R10 · `rintro ⟨h₁, h₂⟩ x ⟨ha, hb, hc⟩`** changes the **goal and the context**: it introduces the
premise `A ∧ B` split into its two parts, then `x`, then takes the `¬(…)` apart (`¬X` is `X → False`),
naming each conjunct. It sees through `NoArbitrage` and `IsArbitrage`. Placeholders:
`{α : Type} (A B : Prop) (C D E : α → Prop)`.

| Before | After |
|---|---|
| `⊢ A ∧ B → ∀ (x : α), ¬(C x ∧ D x ∧ E x)` | `h₁ : A, h₂ : B, x : α, ha : C x, hb : D x, hc : E x ⊢ False` |

**W2: the certificate identity.** One `simp` that names all the definitions computes every sum (R7);
`ring` finishes. In the guide: `resell (kiosk a k) w true + (k - 2) * resell (kiosk a k) w false =
2 * (k - 1) * spend (kiosk a k) w`. After `simp [spend, resell, kiosk]` the goal is a ring identity:

```lean-goal
⊢ w 0 * 2 + w 1 * (k * a) + (k - 2) * (w 0 * 2 + w 1 * a) = 2 * (k - 1) * (w 0 + w 1 * a)
```

**R11 · `mul_pos`** changes the **context** (used in a `have`): `mul_pos : 0 < a → 0 < b → 0 < a * b`.
Write `have hk : 0 < x * y := mul_pos (by linarith) (by linarith)`; each `by linarith` proves one
factor positive. Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `hab : b < a, hc : 0 < c ⊢ 0 < (a - b) * c` | `hk : 0 < (a - b) * c ⊢ 0 < (a - b) * c` |

**R12 · `have h := hv x`** changes the **context**: it adds the instance at `x` of `hv : ∀ y, Q y`.
`nlinarith` cannot use `hv` itself. Placeholders: `{α : Type} (Q : α → Prop) (x : α)`.

| Before | After |
|---|---|
| `hv : ∀ (y : α), Q y ⊢ Q x` | `h : Q x ⊢ Q x` |

**R13 · `rcases h with h | ⟨w, hw⟩`** changes the **goal list and the context**: `h : C ∨ ∃ x, D x`
gives two goals, `inl` with `h : C` and `inr` with a witness `w` and `hw : D w`. Placeholders:
`{α : Type} (C G : Prop) (D : α → Prop)`.

| Before | After |
|---|---|
| `h : C ∨ ∃ x, D x ⊢ G` | `h : C ⊢ G`, `w : α, hw : D w ⊢ G` |

**W3: positive weights leave no room.** With two payoffs `x, y`, a cost `c`, weights `0 < p`, `0 < p'`,
a multiple `0 < m` and `key : p * x + p' * y = m * c`, the hypotheses `c ≤ 0`, `0 ≤ x`, `0 ≤ y` and
`c < 0 ∨ 0 < x` are contradictory. `rcases` (R13) gives the two cases; `nlinarith` (R9) closes each,
using the products `p * x`, `p' * y` and `m * c`:

```lean-goal
⊢ False
```

In the exercise the multiple is `(u - d) * (1 + r)`: name its positivity `hk` (R11), since `nlinarith`
would need a product of three factors to find it on its own.

---

## Traps

- `nlinarith` in the (←) direction fails unless all four facts are in the context: `key`, `hk`, `h1`
  and `h2`. It treats `cost …` and each `value …` as unknowns of their own, so `key` is its only link
  between them. It does not instantiate `hv : ∀ ω, …` (R12), and it does not find
  `0 < (u - d) * (1 + r)` by itself (R11).
- Prove `key` with `simp [cost, value, binom]` inside its own `by`. If you instead keep the computed
  sums as `have`s (`hcost : cost … = θ 0 + θ 1 * S0` and the like) in the context, `nlinarith` finds the
  weighted sum from them by itself and `key` is no longer needed: that also works, but it hides the
  certificate.
- Both arbitrage portfolios cost exactly 0. Take `Or.inr` with a state (`true` for `![-S0, 1]`, `false`
  for `![S0, -1]`), not `Or.inl` (cost `< 0`).
- `cases ω` lists the `false` case first.
- `simp [value, binom]` rewrites `-S0 * (1 + r) + 1 * (u * S0)` and moves terms across: the goal you get
  is `S0 * (1 + r) ≤ u * S0`, not `0 ≤ …`. Read it in the infoview before calling `nlinarith`.
- `hS0`, `hr` and `hdu` are all needed: `hS0` and `hdu` in (→), `hr` for `hk` in (←).
- Do not divide by `u - d`: the division-free weights `1 + r - d` and `u - (1 + r)` avoid `field_simp`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `A ↔ B` | `constructor`, then one proof per direction | R1 |
| goal `A → B` | `intro h` | R2 |
| proof by contradiction | `by_contra h`, then `rw [not_lt] at h` | R3, R4 |
| `False` from `hM : NoArbitrage M` | `apply hM ![x, y]` | R5 |
| build a zero-cost arbitrage | `refine ⟨?_, fun ω => ?_, Or.inr ⟨true, ?_⟩⟩` | R6 |
| evaluate `cost`/`value` in `binom` | `simp [cost, binom]`, `simp [value, binom]` | R7 |
| split on the state `ω : Bool` | `cases ω` (`false` first) | R8 |
| inequality with products | `nlinarith` | R9 |
| take apart `A ∧ B → NoArbitrage M` | `rintro ⟨hd, hu⟩ θ ⟨hc, hv, hpos⟩` | R10 |
| the certificate identity | `have key : … := by simp [cost, value, binom]; ring` | R7, W2 |
| positive product | `have hk : 0 < x * y := mul_pos (by linarith) (by linarith)` | R11 |
| instance of `hv : ∀ ω, …` | `have h1 := hv true` | R12 |
| split `C ∨ ∃ ω, D ω` | `rcases hpos with hneg \| ⟨ω, hω⟩` | R13 |
| see the state | infoview | |
