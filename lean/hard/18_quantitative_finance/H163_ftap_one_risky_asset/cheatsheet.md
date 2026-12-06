# H163 · Fundamental theorem for one risky asset over n states: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033);
[E156](../../../easy/E156_spot_an_arbitrage/problem.lean): the one-period market of topic 18 (`Market`,
`cost`, `value`, `IsArbitrage`, `NoArbitrage`); and
[M277](../../../medium/18_quantitative_finance/M277_no_arbitrage_dominance/problem.lean): building an
arbitrage by contradiction (`apply hM θ`, then `refine ⟨?_, fun ω => ?_, Or.inr ⟨ω₀, ?_⟩⟩`).
[M281](../../../medium/18_quantitative_finance/M281_binomial_no_arbitrage_iff/problem.lean) is the
two-state case of this theorem; it is not needed, but its arbitrage portfolios are the ones used here.

**New here:** sums `∑ ω, …` over a finite state space of any size `Fintype.card Ω`, and the algebra of such
sums (pulling constants out, splitting, sums of constants, sums of `if`s); signs of sums; the number of
states as a real number; weights built from an `if`; and these finance notions:

| Term | Meaning |
|---|---|
| bond | asset 0: costs 1 today, pays `1 + r` in every state; `r > -1` is the riskless interest rate per period |
| stock | asset 1: costs `S0` today, pays `S ω` in state `ω` |
| probability on `Ω` | weights `q ω` (one per state) that add up to 1; `Ω` is finite, so no measure theory |
| equivalent probability | every weight is strictly positive: no state of the world is ruled out |
| risk-neutral probability | an equivalent probability under which the stock's expected payoff `∑ ω, q ω * S ω` is `(1 + r) * S0`: on average the stock grows like the bond, so `S0` is its discounted expected payoff |
| fundamental theorem of asset pricing | no arbitrage ⟺ a risk-neutral probability exists; here for one stock and any finite number of states |
| straddle | (here) the stock pays less than `(1 + r) * S0` in some state and more in another |

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`/`exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (usually `P : ℝ → Prop`; R2 uses `P : α → α → Prop`, one slot per entry of
  the vector). The step changes only the part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{ι : Type}` is any type. A bracket such as `[Fintype ι]` is a
  requirement on `ι` (a *type class*): `[Fintype ι]` says `ι` is finite, so `∑ x, …` over it makes sense;
  `[Nonempty ι]` says it has an element; `[DecidableEq ι]` says `x = b` can be decided, so `if x = b` is
  allowed.
- The guide's own objects are not the exercise's: `IsWeights w` (positive weights adding up to 1),
  `Bargain c v` (a deal costing `c` now and paying `v x` in case `x` is free money) and `NoBargain c v`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `stockMarket r S S0` | the bond and the stock as a `Market Ω 2` (MODEL) |
| `IsRiskNeutral r S S0 q` | `(∀ ω, 0 < q ω) ∧ ∑ ω, q ω = 1 ∧ ∑ ω, q ω * S ω = (1 + r) * S0` |
| `∑ ω, f ω`, `∑ x, f x` | the sum of `f` over every state; the bound name may change (`x`, `i`) from step to step |
| `![a, b]` | the vector with entries `a` (index 0) and `b` (index 1); `![S0, -1]` is a portfolio (R2) |
| `θ 0`, `θ 1` | the bond and stock holdings of the portfolio `θ` |
| `Fintype.card Ω` | the number of states, a natural number |
| `↑(Fintype.card Ω)` | that number cast to `ℝ` (R22) |
| `Finset.univ`, `x ∈ Finset.univ` | the set of all states; every state is in it |
| `∀ x ∈ Finset.univ, 0 ≤ f x` | the form of "every term is `≥ 0`" that R8 and R9 take |
| `(fun ω => e) ω` | a function applied to `ω` that has not been simplified yet (R24) |
| `if ω = ω₀ then t else 0` | `t` in state `ω₀`, `0` elsewhere |
| `h✝` | a hypothesis with no name you can type (made by `split_ifs`, R25) |
| `Finset.univ.card • c`, `n • c` | `c` added to itself that many times (R27) |
| `case mp`, `case mpr` | the `→` and `←` goals of an `↔` (R32) |
| `case pos`, `case neg` | the two goals of `by_cases` or `split_ifs` |

---

## Part 1 · `pricing_identity` (milestone 1)

Statement: if `∑ ω, q ω = 1` and `∑ ω, q ω * S ω = (1 + r) * S0`, then for every portfolio `θ`,
`∑ ω, q ω * value (stockMarket r S S0) θ ω = (1 + r) * cost (stockMarket r S S0) θ`. Weighting the payoffs
by `q` prices every portfolio.

### Sums over `Fin 2` and two-entry vectors

**R1 · `Fin.sum_univ_two`** changes the **goal**: a sum over the two assets becomes two terms. `simp` needs
it named. Placeholders: `(f : Fin 2 → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ i, f i)` | `⊢ P (f 0 + f 1)` |

**R2 · entries of `![a, b]`** change the **goal**: `![a, b] 0` is `a` and `![a, b] 1` is `b`. `simp` does this
by itself (`Matrix.cons_val_zero`, `Matrix.cons_val_one`). So `simp [value, stockMarket, Fin.sum_univ_two]`
turns `value (stockMarket r S S0) θ ω` into `θ 0 * (1 + r) + θ 1 * S ω`. Placeholders: `{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `⊢ P (![a, b] 0) (![a, b] 1)` | `⊢ P a b` |

### Rewriting inside a sum

**R3 · `simp only [h]`** with `h : ∀ x, f x = g x` changes the **goal**: every term of the sum is rewritten.
`rw [h]` fails here with "did not find an occurrence of the pattern": the `x` of the sum is bound, and `rw`
cannot rewrite under a binder. Placeholders: `{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `hfg : ∀ (x : ι), f x = g x ⊢ P (∑ x, f x)` | `⊢ P (∑ x, g x)` |

**R4 · `Finset.sum_add_distrib`** changes the **goal**: `∑ x, (f x + g x) = ∑ x, f x + ∑ x, g x`. `simp`
uses it only when it is named. Placeholders: `{ι : Type} [Fintype ι] (f g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x, (f x + g x))` | `⊢ P (∑ x, f x + ∑ x, g x)` |

**R5 · `rw [← Finset.mul_sum]`** changes the **goal**. The lemma is `a * ∑ x, f x = ∑ x, a * f x`; right to
left it pulls the constant factor `a` out of the sum. The constant must be the **left** factor of each term,
so write the terms that way first (in `hv`). Each `rw [← Finset.mul_sum]` does one sum. Placeholders:
`{ι : Type} [Fintype ι] (a : ℝ) (f : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x, a * f x)` | `⊢ P (a * ∑ i, f i)` |

**W1: the whole route on another sum.** In the guide, `IsWeights w` says the weights `w x` are positive and
add up to 1. To prove `∑ x, w x * (a + b * g x) = a + b * ∑ x, w x * g x`: a `have hterm` that puts each term
in the form `a * w x + b * (w x * g x)` (proof `intro x; ring`), then R3, R4, R5 twice and the sum of the
weights:

```lean-goal
⊢ ∑ x, w x * (a + b * g x) = a + b * ∑ x, w x * g x
⊢ ∑ x, (a * w x + b * (w x * g x)) = a + b * ∑ x, w x * g x
⊢ a * 1 + b * ∑ i, w i * g i = a + b * ∑ x, w x * g x
```

and `ring` closes the last goal.

---

## Part 2 · `no_arbitrage_of_risk_neutral` (milestone 2)

Statement: with `-1 < r`, a risk-neutral probability `q` rules out arbitrage. By milestone 1 the
`q`-weighted payoff of a portfolio is `(1 + r)` times its cost. Payoffs `≥ 0` make the weighted sum `≥ 0`,
so the cost cannot be negative; and one positive payoff makes the sum `> 0`, so the cost would be `> 0`.

### Unpacking definitions

**R6 · `obtain ⟨h1, h2⟩ := hw`** changes the **context**: a hypothesis whose type is a `def` that unfolds to a
conjunction is replaced by its parts. Use three names for three parts. On an `∃`, `obtain ⟨x, hx⟩ := h` names
the witness and its fact (milestone 3: `obtain ⟨ω₁, hω₁⟩ := hlo`). Placeholders:
`{ι : Type} [Fintype ι] (w : ι → ℝ) (f : ι → ℝ) (a : ℝ)`, `hw : IsWeights w` (a guide `def`).

| Before | After |
|---|---|
| `hw : IsWeights w ⊢ G` | `hpos : ∀ (x : ι), 0 < w x, h1 : ∑ x, w x = 1 ⊢ G` |
| `h : ∃ x, f x < a ⊢ G` | `x : ι, hx : f x < a ⊢ G` |

**R7 · `rintro a ⟨hc, hv, hs⟩`** changes the **goal and the context**. The goal `NoBargain c v` unfolds to
`∀ a, ¬Bargain (c a) (v a)`, and `¬X` means `X → False`: `rintro` introduces `a`, then splits the assumed
`Bargain` into its three parts. The goal becomes `False`. `rintro ⟨q, hq⟩` likewise introduces an `∃`.
Placeholders: `{α ι : Type} (c : α → ℝ) (v : α → ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ NoBargain c v` | `a : α, hc : c a ≤ 0, hv : ∀ (x : ι), 0 ≤ v a x, hs : c a < 0 ∨ ∃ x, 0 < v a x ⊢ False` |

### Signs of sums and products

**R8 · `Finset.sum_nonneg`** **closes** `0 ≤ ∑ x, f x` from `hf : ∀ x ∈ Finset.univ, 0 ≤ f x`, or, as
`have hsum := Finset.sum_nonneg hf`, adds that fact. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ)`.

| Before | After |
|---|---|
| `hf : ∀ x ∈ Finset.univ, 0 ≤ f x ⊢ 0 ≤ ∑ x, f x` | no goal |

**R9 · `Finset.sum_pos' hf ⟨b, Finset.mem_univ b, hb⟩`** **closes** `0 < ∑ x, f x`: every term is `≥ 0`
and the term at `b` is `> 0`. Placeholders: `{ι : Type} [Fintype ι] (f : ι → ℝ) (b : ι)`.

| Before | After |
|---|---|
| `hf : ∀ x ∈ Finset.univ, 0 ≤ f x, hb : 0 < f b ⊢ 0 < ∑ x, f x` | no goal |

**R10 · `mul_nonneg`, `mul_pos`, `h.le`** **close** sign goals of a product: `mul_nonneg : 0 ≤ a → 0 ≤ b →
0 ≤ a * b` and `mul_pos : 0 < a → 0 < b → 0 < a * b`. `ha.le` turns `ha : 0 < a` into `0 ≤ a`. To build the
`∀ x ∈ Finset.univ, …` that R8 and R9 need, write `fun x _ => mul_nonneg (hpos x).le (hv x)`. Placeholders:
`(a b : ℝ)`.

| Before | After |
|---|---|
| `ha : 0 < a, hb : 0 ≤ b ⊢ 0 ≤ a * b` | no goal |
| `ha : 0 < a, hb : 0 < b ⊢ 0 < a * b` | no goal |

**R11 · `rcases h with hC | ⟨x, hx⟩`** changes the **goal list and the context**: one goal per side of
`h : C ∨ ∃ x, D x`, and in the right one the witness and its fact. Placeholders:
`{ι : Type} (C : Prop) (D : ι → Prop)`.

| Before | After |
|---|---|
| `h : C ∨ ∃ x, D x ⊢ G` | `hC : C ⊢ G`, `x : ι, hx : D x ⊢ G` |

**R12 · `nlinarith`** **closes** a goal like `linarith`, but it also multiplies pairs of hypotheses. Here
it needs the product of `0 < 1 + r` (from `hr`) with the sign of the cost. It uses the hypotheses in the
context, so `key` and `hsum` must be there. Placeholders: `(a c s : ℝ)`.

| Before | After |
|---|---|
| `ha : 0 < a, hc : c < 0, hs : s = a * c, h0 : 0 ≤ s ⊢ False` | no goal |

**W2: positive weights and payoffs `≥ 0`, one of them `> 0`.** `obtain ⟨hpos, -⟩ := hw` (the `-` drops a
part), then R9 with R10 for each term:

```lean-goal
⊢ 0 < ∑ x, w x * v x
```

---

## Part 3 · `straddle_or_flat` (milestone 3)

Statement: with no arbitrage, write `c = (1 + r) * S0`. Either the stock pays below `c` in some state and
above `c` in another, or it pays exactly `c` in every state. If it pays `≤ c` everywhere and `< c`
somewhere, "short one share, lend `S0`" (`![S0, -1]`) costs 0 and pays `S0 * (1 + r) - S ω ≥ 0`, `> 0`
somewhere: an arbitrage. The mirror case uses "borrow `S0`, buy one share" (`![-S0, 1]`).

### Case splits and contradictions

**R13 · `by_cases h : p`** changes the **goal list and the context**: one goal with `h : p`, one with
`h : ¬p`. Placeholders: `(p G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hp : p ⊢ G`, `hp : ¬p ⊢ G` |

**R14 · `push Not at h`** changes the **context**: it moves `¬` inward, through `∃` (it becomes `∀`) down to
the inequality (`¬a < b` becomes `b ≤ a`). Placeholders: `{ι : Type} (f : ι → ℝ) (a : ℝ)`.

| Before | After |
|---|---|
| `h : ¬∃ x, a < f x ⊢ ∀ (x : ι), f x ≤ a` | `h : ∀ (x : ι), f x ≤ a ⊢ ∀ (x : ι), f x ≤ a` |

**R15 · `exact Or.inl ⟨ha, hb⟩`** **closes** `(A ∧ B) ∨ C` by its left side; `exact Or.inr hC` closes it by
the right side. Placeholders: `(A B C : Prop)`.

| Before | After |
|---|---|
| `ha : A, hb : B ⊢ A ∧ B ∨ C` | no goal |

**R16 · `exfalso`** changes the **goal** to `False`: needed before R17, whose result is `False`, when the
goal is something else (here the `∨` of the milestone). Placeholders: `(G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `⊢ False` |

**R17 · `apply hN a`** changes the **goal**: with `hN : NoBargain c v`, `hN a : ¬Bargain (c a) (v a)` turns
a proof of the bargain into `False`. `apply` unfolds the `def`. In the exercise, `apply hM ![S0, -1]` leaves
`IsArbitrage (stockMarket r S S0) ![S0, -1]`. Placeholders: `{α ι : Type} (c : α → ℝ) (v : α → ι → ℝ) (a : α)`.

| Before | After |
|---|---|
| `hN : NoBargain c v ⊢ False` | `⊢ Bargain (c a) (v a)` |

**R18 · `refine ⟨?_, fun x => ?_, Or.inr ⟨b, ?_⟩⟩`** changes the **goal list**: the three parts of
`A ∧ (∀ x, B x) ∧ (C ∨ ∃ x, D x)` become three goals, the second with `x` in the context, the third taking
the right side of the `∨` with witness `b`. `refine ⟨fun ω => ?_, ?_, ?_⟩` splits `IsRiskNeutral` the same
way. `refine` sees through `def`s. Placeholders: `{ι : Type} (A C : Prop) (B D : ι → Prop) (b : ι)`.

| Before | After |
|---|---|
| `⊢ A ∧ (∀ (x : ι), B x) ∧ (C ∨ ∃ x, D x)` | `⊢ A`, `x : ι ⊢ B x`, `⊢ D b` |

**R19 · `linarith [h x]`** **closes** a linear goal from the context. It does not instantiate a `∀`
hypothesis: pass the instance you need. It treats `S ω`, `S0 * (1 + r)` and the like as unknowns, and
multiplies out products of a number and an unknown, so `S0 * (1 + r)` and `(1 + r) * S0` match.
Placeholders: `{ι : Type} (f : ι → ℝ) (a : ℝ) (h : ∀ x, f x ≤ a) (x : ι)`.

| Before | After |
|---|---|
| `h : ∀ (x : ι), f x ≤ a ⊢ f x ≤ a + 1` | no goal |

**R20 · `le_antisymm`** **closes** `a = b` from `a ≤ b` and `b ≤ a`. For the flat case write
`exact Or.inr fun ω => le_antisymm (hhi ω) (hlo ω)`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `h1 : a ≤ b, h2 : b ≤ a ⊢ a = b` | no goal |

---

## Part 4 · `mix_is_risk_neutral` (milestone 4)

Statement: let `m` be the average payoff (`hm : ∑ ω, S ω = ↑(Fintype.card Ω) * m`), `ω₀` a state, and
`0 ≤ t < 1` with `t * (S ω₀ - m) = (1 + r) * S0 - m`. Then the weights
`(1 - t) / ↑(Fintype.card Ω) + if ω = ω₀ then t else 0` form a risk-neutral probability: a share `1 - t` of
the uniform probability plus a point mass `t` on `ω₀`. Every weight is `> 0` because `1 - t > 0`; they add up
to `(1 - t) + t = 1`; and the stock's average under them is `(1 - t) * m + t * S ω₀ = m + (c - m) = c`.

### The number of states

**R21 · `Fintype.card_pos`** **closes** `0 < Fintype.card ι` (in `ℕ`) when `ι` is finite and nonempty.
`ι` is an implicit argument, read off the goal: write `Fintype.card_pos`, not `Fintype.card_pos ι`.
Placeholders: `{ι : Type} [Fintype ι] [Nonempty ι]`.

| Before | After |
|---|---|
| `⊢ 0 < Fintype.card ι` | no goal |

**R22 · `exact_mod_cast e`** **closes** a goal about a cast `↑n : ℝ` from a fact `e` about `n : ℕ` (or the
reverse). So `hN : (0 : ℝ) < Fintype.card Ω` is `by exact_mod_cast Fintype.card_pos`. Placeholders:
`(n : ℕ) (hn : 0 < n)`.

| Before | After |
|---|---|
| `hn : 0 < n ⊢ 0 < ↑n` | no goal |

**R23 · `div_pos`** **closes** `0 < a / b` from `0 < a` and `0 < b`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `ha : 0 < a, hb : 0 < b ⊢ 0 < a / b` | no goal |

### `if`-weights

**R24 · `dsimp only`** changes the **goal**: a function written as `fun x => …` and applied to an argument is
replaced by its body at that argument (beta reduction). After R18 splits `IsRiskNeutral`, the positivity goal
is `0 < (fun ω => …) ω`, and `split_ifs` cannot see the `if` until this step. Placeholders:
`(g : ℝ → ℝ) (b : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((fun x => g x + 1) b)` | `⊢ P (g b + 1)` |

**R25 · `split_ifs`** changes the **goal list and the context**: one goal per branch of the `if` in the goal,
each with the branch's condition as an unnamed hypothesis `h✝` (write `split_ifs with hx` to name it).
Placeholders: `{ι : Type} [DecidableEq ι] (x b : ι) (s : ℝ)`.

| Before | After |
|---|---|
| `⊢ 0 ≤ if x = b then s else 0` | `h✝ : x = b ⊢ 0 ≤ s`, `h✝ : ¬x = b ⊢ 0 ≤ 0` |

**R26 · `add_mul`** changes the **goal**: `(a + b) * c = a * c + b * c`. `simp` does **not** use it by itself:
name it, or the sum `∑ x, (… + if …) * S x` stays as it is (W3). Placeholders: `(a b c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P ((a + b) * c)` | `⊢ P (a * c + b * c)` |

**R27 · `Finset.sum_const`, `Finset.card_univ`, `nsmul_eq_mul`** change the **goal**: a sum of a constant is
the number of terms times it. `simp` does all three by itself. Placeholders: `{ι : Type} [Fintype ι] (c : ℝ)`.

| Before | After `rw [Finset.sum_const]` | After `rw [Finset.card_univ]` | After `rw [nsmul_eq_mul]` |
|---|---|---|---|
| `⊢ P (∑ _x, c)` | `⊢ P (Finset.univ.card • c)` | `⊢ P (Fintype.card ι • c)` | `⊢ P (↑(Fintype.card ι) * c)` |

**R28 · `ite_mul`, `Finset.sum_ite_eq'`** change the **goal**: `(if p then s else 0) * g x` becomes
`if p then s * g x else 0` (and `0 * g x = 0`), and in a sum of `if x = b then f x else 0` only the term at `b`
survives (as in M277). `simp` does both by itself. Placeholders:
`{ι : Type} [Fintype ι] [DecidableEq ι] (b : ι) (s : ℝ) (g : ι → ℝ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x, (if x = b then s else 0) * g x)` | `⊢ P (s * g b)` |

**R29 · `field_simp`** changes the **goal**: it multiplies out every denominator it can show is nonzero. For
`↑(Fintype.card ι)` it finds that by itself from `[Nonempty ι]`; for a variable denominator `d` it needs
`hd : d ≠ 0` in the context, or it leaves the division in place. Placeholders:
`{ι : Type} [Fintype ι] [Nonempty ι] (c : ℝ)`.

| Before | After |
|---|---|
| `⊢ P (↑(Fintype.card ι) * (c / ↑(Fintype.card ι)))` | `⊢ P c` |

**R30 · `linear_combination h`** **closes** an equation `L = R` when `L - R` equals `lhs - rhs` of `h`
(times a constant you may give, `linear_combination 2 * h`), as checked by `ring`. Use it when `linarith`
would need to treat a product such as `t * S ω₀` as one unknown on both sides. Placeholders: `(a b x y : ℝ)`.

| Before | After |
|---|---|
| `h : a * x = y - b ⊢ b + a * x = y` | no goal |

**W3: one `simp` call for a sum of `(c + if …) * g x`.**
`simp [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]` proves
`∑ x, (c + if x = b then s else 0) * g x = c * ∑ x, g x + s * g b` (R26, R4, R5, R28). Without `add_mul` in
the list it makes no progress on this goal. In the exercise the constant is `(1 - t) / ↑(Fintype.card Ω)`;
give `simp` also `hm`, so that `∑ ω, S ω` becomes `↑(Fintype.card Ω) * m`.

```lean-goal
⊢ ∑ x, (c + if x = b then s else 0) * g x = c * ∑ x, g x + s * g b
```

---

## Part 5 · `ftap_one_risky_asset`

Statement: for finite nonempty `Ω` and `-1 < r`,
`NoArbitrage (stockMarket r S S0) ↔ ∃ q, IsRiskNeutral r S S0 q`. (←) is milestone 2. (→): name the
average payoff `m`; milestone 3 gives a straddle or a flat stock. In a straddle with `m ≤ c`, put the point
mass on the state above `c`, with `t = (c - m) / (S ωu - m)`; with `c < m`, on the state below `c`, with
`t = (c - m) / (S ωd - m)` (both numerator and denominator negative). Flat: `m = c` and `t = 0`.

### Assembling the theorem

**R31 · `classical`** changes nothing you can see, but from here on every proposition is decidable, so an
`if x = b` over any type elaborates and lemmas that ask for `[DecidableEq Ω]` (milestone 4) apply.
Placeholders: `{ι : Type} [Fintype ι] (b : ι)`.

| Before | After |
|---|---|
| `⊢ ∃ f, ∑ x, f x = 1` | `⊢ ∃ f, ∑ x, f x = 1` |

**R32 · `constructor`** on `↔` changes the **goal list**: `A ↔ B` becomes `A → B` (case `mp`) and `B → A`
(case `mpr`). Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R33 · `obtain ⟨m, hm⟩ : ∃ m, Q m := ⟨e, proof⟩`** changes the **context**: it adds a new name `m` and the
fact `hm : Q m`, and forgets that `m` was `e`. That keeps the division `e = (∑ ω, S ω) / ↑(Fintype.card Ω)`
out of all later goals. The proof of `Q e` here is `by field_simp` (R29). Placeholders: `(a b : ℝ)`,
`hb : b ≠ 0`.

| Before | After |
|---|---|
| `hb : b ≠ 0 ⊢ G` | `m : ℝ, hm : a = b * m ⊢ G` |

**R34 · `rcases h with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ | hC`** changes the **goal list and the context**: patterns nest,
so one line splits the `∨`, the `∧` and both `∃` of milestone 3's conclusion. Placeholders:
`{ι : Type} (A B C : ι → Prop)`.

| Before | After |
|---|---|
| `h : ((∃ x, A x) ∧ ∃ y, B y) ∨ ∀ (z : ι), C z ⊢ G` | `x : ι, hx : A x, y : ι, hy : B y ⊢ G`, `hC : ∀ (z : ι), C z ⊢ G` |

**R35 · `refine ⟨_, f t ?_ ?_⟩`** changes the **goal list**: to prove `∃ x, P x` with a lemma `f` whose
conclusion is `P (…)`, the witness `_` is read off `f t`'s conclusion, and each `?_` (a hypothesis of `f`)
becomes a goal. In the exercise, `f` is milestone 4 and its weights become the `q`. Placeholders:
`(P : ℝ → Prop) (f : ∀ t, 0 ≤ t → t < 1 → P (2 * t))`.

| Before | After |
|---|---|
| `⊢ ∃ x, P x` | `⊢ 0 ≤ 1 / 2`, `⊢ 1 / 2 < 1` |

### Choosing a weight: division facts

**R36 · `div_nonneg`, `div_nonneg_of_nonpos`** **close** `0 ≤ a / b`: from `0 ≤ a` and `0 ≤ b`, or from
`a ≤ 0` and `b ≤ 0`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `ha : 0 ≤ a, hb : 0 ≤ b ⊢ 0 ≤ a / b` | no goal |
| `ha : a ≤ 0, hb : b ≤ 0 ⊢ 0 ≤ a / b` | no goal |

**R37 · `rw [div_lt_one hb]`, `rw [div_lt_one_of_neg hb]`** change the **goal**:
`div_lt_one : 0 < b → (a / b < 1 ↔ a < b)` and `div_lt_one_of_neg : b < 0 → (a / b < 1 ↔ b < a)`. The sign
of the denominator decides which way the inequality turns. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `hb : 0 < b ⊢ a / b < 1` | `⊢ a < b` |
| `hb : b < 0 ⊢ a / b < 1` | `⊢ b < a` |

**R38 · `div_mul_cancel₀`** **closes** `a / b * b = a` given `b ≠ 0`: `div_mul_cancel₀ a hb`. `h.ne'` turns
`h : 0 < b` into `b ≠ 0`, and `h.ne` turns `h : b < 0` into `b ≠ 0`. Placeholders: `(a b : ℝ)`.

| Before | After |
|---|---|
| `hb : 0 < b ⊢ a / b * b = a` | no goal |

**R39 · `Classical.arbitrary ι`** is some element of a nonempty type `ι`: use it when any state will do (the
flat case). Placeholders: `{ι : Type} [Nonempty ι] (Q : ι → Prop)`.

| Before | After |
|---|---|
| `h : ∀ (x : ι), Q x ⊢ ∃ x, Q x` | no goal |

**W4: a weight `t` in `[0, 1)` with `t * (b - a) = y - a`, for `a ≤ y < b`.** `hba : 0 < b - a` by R19, then
`refine ⟨(y - a) / (b - a), ?_, ?_, ?_⟩` and R36, R37 (then R19), R38:

```lean-goal
⊢ 0 ≤ (y - a) / (b - a)
⊢ (y - a) / (b - a) < 1
⊢ y - a < b - a
⊢ (y - a) / (b - a) * (b - a) = y - a
```

---

## Traps

- `rw [hv]` with `hv : ∀ ω, …` cannot rewrite the terms of a `∑ ω, …`: the `ω` there is bound. Use
  `simp only [hv]` (R3).
- `rw [← Finset.mul_sum]` needs the constant as the **left** factor of every term. State `hv` with
  `θ 0 * (1 + r) * q ω` and `θ 1 * (q ω * S ω)`, not `q ω * θ 0 * (1 + r)`.
- `simp` does not distribute `(a + b) * c` by itself: name `add_mul` (R26), or the weighted sum stays stuck.
- `Fintype.card Ω` is a natural number. Divide by `(Fintype.card Ω : ℝ)` (Lean writes `↑(Fintype.card Ω)`),
  and get its positivity in `ℝ` with `exact_mod_cast Fintype.card_pos` (R21, R22). That needs `[Nonempty Ω]`:
  on an empty `Ω` no weights add up to 1.
- `field_simp` clears `↑(Fintype.card Ω)` by itself under `[Nonempty Ω]`, but a variable denominator such as
  `S ωu - m` needs a `≠ 0` fact in the context. In the main proof, avoid it: R38 with `hpos.ne'` is direct.
- After `refine ⟨fun ω => ?_, ?_, ?_⟩` on `IsRiskNeutral` the first goal is `0 < (fun ω => …) ω`; run
  `dsimp only` (R24) before `split_ifs` (R25), or `split_ifs` finds no `if`. State
  `hu : 0 < (1 - t) / ↑(Fintype.card Ω)` before `split_ifs`: `linarith` treats that division as an
  unknown, so both branches need its sign in the context.
- In milestone 4, `field_simp` (R29) does not finish the goals: after it, the sum-1 goal is `1 - t + t = 1`
  (then `ring`) and the stock goal is `(1 - t) * m + t * S ω₀ = S0 * (1 + r)` (then `linear_combination ht`).
- In the main theorem, `constructor` (R32) puts the `→` goal (`mp`) first: write its bullet before the `←`
  bullet.
- Milestone 4's `if ω = ω₀` needs `[DecidableEq Ω]`. The theorem does not give one: start its proof with
  `classical` (R31).
- In the down case both `(1 + r) * S0 - m` and `S ωd - m` are negative: use `div_nonneg_of_nonpos` and
  `div_lt_one_of_neg` (R36, R37), not the positive versions.
- Milestone 3: after `push Not at hhi` the goal is still the `∨`, not `False`; `exfalso` (R16) comes before
  `apply hM …` (R17).
- `nlinarith` (R12) and `linarith` (R19) read only the context and the terms in brackets: have `key` and
  `hsum` in the context first.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| sum over the two assets, entries of `![a, b]` | `simp [value, stockMarket, Fin.sum_univ_two]` | R1, R2 |
| rewrite every term of a sum | `simp only [hv]` | R3 |
| split a sum of sums | `rw [Finset.sum_add_distrib]` | R4 |
| pull a constant out of a sum | `rw [← Finset.mul_sum]` | R5 |
| split a `def` that is a conjunction | `obtain ⟨h1, h2, h3⟩ := hq` | R6 |
| name the witness of an `∃` | `obtain ⟨ω₁, hω₁⟩ := hlo` | R6 |
| goal `NoArbitrage M` | `rintro θ ⟨hc, hv, hstrict⟩` | R7 |
| sum `≥ 0` / `> 0` | `Finset.sum_nonneg hnn` / `Finset.sum_pos' hnn ⟨ω₀, Finset.mem_univ _, h⟩` | R8, R9 |
| product `≥ 0` / `> 0` | `mul_nonneg (h.le) h'` / `mul_pos h h'` | R10 |
| case on `C ∨ ∃ x, D x` | `rcases h with hC \| ⟨x, hx⟩` | R11 |
| linear facts times a positive factor | `nlinarith` | R12 |
| case on a proposition | `by_cases h : p` | R13 |
| `¬∃ x, a < f x` → `∀ x, f x ≤ a` | `push Not at h` | R14 |
| pick a side of `∨` | `exact Or.inl ⟨ha, hb⟩` / `Or.inr …` | R15 |
| goal → `False` | `exfalso` | R16 |
| use no-arbitrage at a portfolio | `apply hM ![S0, -1]` | R17 |
| build an arbitrage / split `IsRiskNeutral` | `refine ⟨?_, fun ω => ?_, Or.inr ⟨ω₁, ?_⟩⟩` / `refine ⟨fun ω => ?_, ?_, ?_⟩` | R18 |
| linear (in)equality | `linarith [h ω]` | R19 |
| `a = b` from both `≤` | `le_antisymm h1 h2` | R20 |
| `(0 : ℝ) < Fintype.card Ω` | `by exact_mod_cast Fintype.card_pos` | R21, R22 |
| `0 < a / b` | `div_pos ha hb` | R23 |
| `(fun ω => …) ω` → body | `dsimp only` | R24 |
| split an `if` | `split_ifs` | R25 |
| distribute `(a + b) * c` in `simp` | `simp [add_mul, …]` | R26 |
| sum of a constant, sum of an `if` | `simp` | R27, R28 |
| clear denominators | `field_simp` | R29 |
| goal is a multiple of `h` | `linear_combination h` | R30 |
| decidable `ω = ω₀` | `classical` | R31 |
| split `↔` | `constructor` | R32 |
| name an expression by its equation | `obtain ⟨m, hm⟩ : ∃ m, … := ⟨e, by field_simp⟩` | R33 |
| split `(∃ ∧ ∃) ∨ ∀` | `rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ \| h'` | R34 |
| `∃ q, …` from milestone 4 | `refine ⟨_, mix_is_risk_neutral … t ?_ ?_ ?_⟩` | R35 |
| `0 ≤ a / b` | `div_nonneg` / `div_nonneg_of_nonpos` | R36 |
| `a / b < 1` | `rw [div_lt_one hb]` / `rw [div_lt_one_of_neg hb]` | R37 |
| `a / b * b = a` | `div_mul_cancel₀ _ hb.ne'` | R38 |
| any state | `Classical.arbitrary Ω` | R39 |
| see the state | infoview | |
