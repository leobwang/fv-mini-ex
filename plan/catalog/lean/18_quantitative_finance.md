# Lean 18 · Quantitative finance (pricing and portfolios)

Catalog section for `lean/medium|hard/18_quantitative_finance/` (warm-ups in `lean/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../lean.md`](../lean.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (written by the topic pilot, BUILD_SPEC §8.1; pilot E154, E155, E156, M277)

- **Files and header.** Each problem has four files. Every `.lean` file starts with plain `import Mathlib` and has no `open` (the pilot needed none; `∑ x, …` works without one). Write lemma names in full (`Finset.sum_ite_eq'`). If a later problem needs `open Matrix`/`open Finset`, put it right after `namespace`. The header is `/- ID | Title | time | tags…, mathlib`, then `GOAL`, an optional `BANNED: grind, try?` (use it wherever `grind` closes the goal: it closed E154 and E155), then `GUIDE` (`Entries R1–Rn …`). The namespace is `<ID>` and the guide's is `<ID>Guide`. HINTS H1–H3 go after `end <ID>` (H1 a nudge, H2 names the entries, H3 near-code). Solutions use `-- WHY:` comments.
- **Frozen market block (byte-identical, inside each problem's own `-- BEGIN SPEC`).** Copy it from M277/E156 together with their docstrings: `structure Market (Ω : Type) (n : ℕ) where price : Fin n → ℝ; payoff : Fin n → Ω → ℝ`, then `cost`, `value`, `IsArbitrage`, `NoArbitrage`, each with its own `{Ω : Type} {n : ℕ}` binders. The block has no `[Fintype Ω]`. Add `[Fintype Ω]` only to the defs and theorems that sum over Ω (e.g. `IsStatePrice M ψ`). Mediums and hards put a `/- MODEL: … -/` bullet block before the SPEC (copy M277's and add the problem-specific rules). Easies restate the block in GOAL prose.
- **Other frozen names.**
  - `callPayoff K S := max (S - K) 0` and `putPayoff K S := max (K - S) 0`. The strike comes first; a call on a stock is `fun ω => callPayoff K (stock ω)`.
  - `noncomputable def q (r u d : ℝ) : ℝ := (1 + r - d) / (u - d)`. Keep the argument order `r u d`, and keep the name `q` for the binomial and CRR problems.
  - Concrete market: `def bondStock : Market Bool 2 where price := ![1, 100]; payoff := ![fun _ => 1, fun b => if b then 105 else 101]`, with `true` = up. Assets go bond first (index 0), then stock, then derivatives.
  - A one-asset portfolio is `Pi.single j 1`. Long j / short i is `Pi.single j 1 - Pi.single i 1`.
- **Proof pattern later mediums reuse (M277).** Start with `have hcost : cost M θ = …` and `have hval : ∀ ω, value M θ ω = …`, written out in the SKELETON with their full types. Then `by_contra h`, `rw [not_le/not_lt] at h`, `apply hM θ` (it unfolds `NoArbitrage`), `refine ⟨?_, fun ω => ?_, Or.inl ?_⟩` or `Or.inr ⟨ω₀, ?_⟩` (`refine` sees through `IsArbitrage`), and in each goal `rw [hcost|hval]; linarith [hdom ω]`. If the contradiction only gives `≤`, the cost may be 0: use `Or.inr` with an explicit state, as in E156 and the strict part of M277.
- **Measured automation facts.**
  - `simp [cost, Pi.single_apply, sub_mul]` closes hcost; `intro ω; simp [value, Pi.single_apply, sub_mul]` closes hval. `simp` does **not** use `Pi.single_apply` or `sub_mul` on its own. It does apply `Pi.sub_apply`, `Finset.sum_sub_distrib`, `ite_mul` and `Finset.sum_ite_eq'` + `mem_univ`.
  - `norm_num [cost, bondStock]` needs the market's name too, or it stops at `bondStock.price 1 ≤ …`. Run `cases b` before `norm_num [value, bondStock]` on a `∀ ω`. Plain `simp` can stop at `100 ≤ 101` over ℝ.
  - `field_simp` needs `h : u - d ≠ 0` (`sub_ne_zero.2 hdu.ne'`) in context. Without it, it silently leaves the division and `ring` fails.
  - `linarith` never instantiates a `∀` (pass `[hdom ω]`). It reads `¬a ≤ b` directly.
  - E154: `ring` before removing the `max` fails, and `rw [max_eq_left]` hits the *first* `max`. `exact le_max_left _ _` sees through `callPayoff`.
  - M277: grind, aesop and simp_all fail.
- **SKELETON and checkpoints.**
  - Header: `/- SKELETON · thm   (replace \`sorry\` with \`by\`, then these steps)` (E154–E156 lack the parenthetical; later problems include it).
  - Numbered steps, with entry refs right-aligned (`R1, R2, R4`; `R3 → R4 → R5 → R9`), or a bare tactic name where no entry exists.
  - Checkpoints read `Checkpoint: the goal is then \`…\`.` or `Checkpoint: without R4 it stops at \`…\`.`, and every one must be an exact state.
  - **Learner fix:** after a `refine` that makes several goals, say which rewrite goes in which goal, e.g. "goals: `rw [hcost]`, `rw [hval]`, `rw [hval]`". Never write "`rw [hcost]` or `rw [hval]`".
- **Guide placeholder objects** (never the problem's objects; list them in the guide header under "The guide's own objects, which are NOT the exercise's"):
  - `floored L x := max x L` (E154)
  - `half`, `disc r x := x / (1 + r)` and the interpolation weight `w a b x` (E155)
  - `Both`, `Pair`/`total`/`ex` and the payoff table `pay : Fin 2 → Bool → ℝ` (E156)
  - `bill q w := ∑ x, w x * q x` and `FreeLunch c v` (M277)
  - Later guides pick new names (e.g. `Shop`, `Coupon`, `Deal`).
  - Avoid `q` as a price-vector name in binomial-topic guides (it shadows the frozen risk-neutral `q`). Never name a guide object `Market`/`cost`/`value`.
  - The `P` "rest of goal" convention and typed placeholders as in the pilot. "Assumed" cites E156 for the market block.
- **Cheatsheet layout.**
  - Sections in order: `Assumed` / `New here` (with a finance glossary for each new notion), "How to read an entry", the "Reading the goals" table, one Part per theorem (R entries as Before/After tables, W entries with `lean-goal` blocks), `Traps`, and `## Cheatsheet` (Need | Write | Entry).
  - Show a "library shortcut" (e.g. `max_zero_sub_max_neg_zero_eq_self`) after the taught route, never instead of it.
- **Known layout risk (repo-wide, not fixed here).** HINTS sit at the end of the file, so `tail` shows H3. Keep H3 free of anything that is not already in the SKELETON or the cheatsheet. M277's learner time (10–15 min, 2 runs, no hints) matched the stated estimate.


**Scope:** Topic 18 teaches no-arbitrage pricing and portfolio choice: one-period finite markets (arbitrage, dominance, law of one price, state prices, complete vs incomplete markets and the finite fundamental theorem), binomial models (replication, risk-neutral probability, CRR backward induction, American vs European calls), fixed-income sensitivity (duration), log-optimal betting (Kelly optimum and the overbetting threshold), and mean-variance optimisation (two-asset and n-asset minimum variance, maximum Sharpe ratio). Measure-theoretic probability stays in topic 06: here every probability space is a finite type with weights. Market microstructure, order books and trading systems belong to topic 24.

**Libraries and features:** Mathlib only (`import Mathlib`, `open Finset Matrix`). Used: Finset sums over a Fintype (`∑ ω, …`, `Finset.sum_le_sum`, `Finset.sum_eq_zero_iff_of_nonneg`, `Finset.sum_pos`, `Finset.sum_lt_sum_of_nonempty`, `Finset.exists_max_image`/`exists_min_image`, `Finset.sum_range_succ`/`sum_range_succ'`, `Finset.sum_pi_single'`, `Finset.sum_ite_eq'`, `Nat.choose_succ_succ`, `Fin.sum_univ_two/three/four`); `![…]` vectors and `Pi.single`; `max` (`max_zero_sub_max_neg_zero_eq_self`); `Real.log` (`Real.log_le_sub_one_of_pos`, `Real.log_lt_sub_one_of_pos`, `Real.log_le_log`, `Real.log_mul`, `Real.log_div`, `Real.exp_log`, `Real.log_exp`); `Real.sqrt` (`Real.le_sqrt`, `Real.sqrt_sq`, `Real.sqrt_mul_self`, `Real.div_sqrt`); derivatives and monotonicity (`HasDerivAt.fun_sum`, `HasDerivAt.log`, `HasDerivAt.pow`, `HasDerivAt.inv`, `HasDerivAt.const_mul`, `HasDerivAt.const_add`, `HasDerivAt.const_sub`, `hasDerivAt_id`, `HasDerivAt.deriv`, `HasDerivAt.continuousAt`, `strictMonoOn_of_deriv_pos`, `strictAntiOn_of_deriv_neg`, `StrictAntiOn.injOn`, `intermediate_value_Icc'`); matrices (`⬝ᵥ`, `*ᵥ`, `ᵥ*`, `Matrix.PosDef`, `PosDef.inv`, `PosDef.isUnit`, `PosDef.dotProduct_mulVec_pos`, `PosDef.posSemidef`, `PosSemidef.dotProduct_mulVec_nonneg`, `PosDef.isHermitian`, `IsHermitian.eq`, `conjTranspose_eq_transpose_of_trivial`, `mul_nonsing_inv`, `nonsing_inv_mul`, `mulVec_mulVec`, `vecMul_vecMul`, `dotProduct_mulVec`, `vecMul_transpose`, `mulVec_transpose`, root-namespace `dotProduct_comm`, `dotProduct_single`); convex separation for the general FTAP (`stdSimplex`, `convex_stdSimplex`, `isCompact_stdSimplex`, `single_mem_stdSimplex`, `geometric_hahn_banach_compact_closed`, `Submodule.closed_of_finiteDimensional`, `StrongDual`; `ProperCone.hyperplane_separation` as an alternative). No physlib.

**Modeling rules** (every problem in this topic states these):

- One-period frictionless market, frozen block (re-declared byte-identically inside each problem's own namespace): `structure Market (Ω : Type) (n : ℕ) where price : Fin n → ℝ; payoff : Fin n → Ω → ℝ`, with `[Fintype Ω]` where sums over Ω occur; `cost M θ := ∑ i, θ i * M.price i`; `value M θ ω := ∑ i, θ i * M.payoff i ω`. Holdings θ : Fin n → ℝ are real (fractional), short sales allowed, no transaction costs, no bid-ask, no portfolio constraints.
- Arbitrage is frozen as `IsArbitrage M θ := cost M θ ≤ 0 ∧ (∀ ω, 0 ≤ value M θ ω) ∧ (cost M θ < 0 ∨ ∃ ω, 0 < value M θ ω)` (the strong, Dybvig-Ross notion); `NoArbitrage M := ∀ θ, ¬ IsArbitrage M θ`. A state-price vector is `IsStatePrice M ψ := (∀ ω, 0 < ψ ω) ∧ ∀ i, M.price i = ∑ ω, ψ ω * M.payoff i ω`.
- Probability is finite: a state space is a Fintype Ω and a probability is a weight vector q : Ω → ℝ with Σ q = 1. An 'equivalent (risk-neutral) measure' means every weight is strictly positive. No σ-algebras, `Measure` or `PMF` in this topic (topic 06 owns those).
- The riskless asset (bond) costs 1 at time 0 and pays 1 + r in every state, with hypothesis -1 < r. Discounting divides by (1 + r) per period. Rates are per period, simple compounding. Asset order in concrete markets is frozen: bond first, then stock, then derivatives.
- Multi-period models are recombining binomial trees. Time is a natural number m = periods remaining. The node state is the current stock price s : ℝ (any real; no positivity assumed unless stated). The up factor is u and the down factor is d, with d < u. Risk-neutral q := (1 + r - d) / (u - d). Values are defined by backward-induction recursion on m (`| 0, s => payoff s | m+1, s => (q * V m (u*s) + (1-q) * V m (d*s)) / (1+r)`).
- All prices, rates and returns are in ℝ, never Float. Logs are `Real.log` (natural log). Prices are not assumed positive unless a hypothesis says so.
- Betting: wealth is multiplicative and the bettor stakes a fraction f ∈ [0,1) of current wealth at net odds b > 0 with win probability p ∈ (0,1). A win multiplies wealth by 1 + b f, a loss by 1 - f. The objective is expected log growth per round, frozen as `growth p b f := p * Real.log (1 + b * f) + (1 - p) * Real.log (1 - f)`. The Kelly fraction is f* := p - (1 - p) / b; the edge condition is 1 - p < p * b.
- Mean-variance: either finite weights p ω ≥ 0 with Σ p = 1 and `E p X := ∑ ω, p ω * X ω`, `Var p X := E p (fun ω => (X ω - E p X)^2)`, `Cov p X Y := E p (fun ω => (X ω - E p X) * (Y ω - E p Y))`; or a covariance matrix `S : Matrix (Fin k) (Fin k) ℝ` with hypothesis `S.PosDef`, variance `w ⬝ᵥ (S *ᵥ w)`. The budget constraint is Σ w = 1, and weights may be negative (shorting allowed).
- Bonds: cash flows c : ℕ → ℝ at integer times t = 0..T (values of c beyond T are ignored), yield y with -1 < y, price `∑ t ∈ range (T+1), c t / (1+y)^t`.
- Fixed concrete instances come first (2-asset arbitrage over Bool, one-step binomial over Bool, 3-state trinomial with S0 = 100, S1 = (120,100,80), r = 0; 2 assets for mean-variance). General versions (n states, n assets, m periods) are hard problems.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E154 | Call minus put is a forward | easy | 2-3 min |  |
| E155 | The risk-neutral probability of a binomial step | easy | 2-3 min |  |
| E156 | Spot an arbitrage | easy | 3 min |  |
| M277 | Dominance pricing | medium | 10-15 min |  |
| M278 | Put-call parity from no-arbitrage | medium | 15-20 min |  |
| M279 | Call prices are convex in the strike | medium | 15-20 min |  |
| M280 | State prices rule out arbitrage | medium | 15-20 min |  |
| M281 | The one-step binomial model is arbitrage-free iff d < 1 + r < u | medium | 15-20 min |  |
| M282 | Replicating a claim in the binomial model | medium | 15-20 min |  |
| M283 | Complete markets: unique state prices and Arrow securities | medium | 15-20 min |  |
| M284 | Trinomial model: many risk-neutral measures, an interval of prices | medium | 15 min |  |
| M285 | Bond price, yield and Macaulay duration | medium | 15-20 min |  |
| M286 | The Kelly criterion for a two-outcome bet | medium | 15-20 min |  |
| M287 | The two-asset minimum-variance portfolio | medium | 15-20 min |  |
| M288 | No-arbitrage band for the futures basis with a borrow/lend spread | medium | 20 min |  |
| H163 | Fundamental theorem for one risky asset over n states | hard | 1-1.5 h |  |
| H164 | The Cox-Ross-Rubinstein formula | hard | 1-1.5 h |  |
| H165 | Never exercise an American call early | hard | 45-75 min |  |
| H166 | Overbetting: the critical Kelly fraction | hard | 1-1.5 h |  |
| H167 | The global minimum-variance portfolio | hard | 1-1.5 h |  |
| H168 | The tangency portfolio maximises the Sharpe ratio | hard | 1-1.5 h |  |
| H169 | The fundamental theorem of asset pricing (finite, one period) | hard | 1.5-2 h |  |

#### E154 · Call minus put is a forward

`call_put_payoff_identity` · easy · 2-3 min

- **Spec:** For reals S (terminal stock price) and K (strike), with call payoff `max (S - K) 0` and put payoff `max (K - S) 0`, prove `max (S - K) 0 - max (K - S) 0 = S - K`, and `S - K ≤ max (S - K) 0 ∧ 0 ≤ max (S - K) 0` (the call is worth at least its intrinsic value and is never negative).
- **Constructs:** max, le_total case split, max_eq_left/max_eq_right, le_max_left/le_max_right
- **Notes:** BANNED: grind (it closes the identity, review1). simp, aesop, norm_num and linarith fail. `max_zero_sub_max_neg_zero_eq_self` closes it after rewriting K - S as -(S - K); that is acceptable for an easy, and the card may show it as the library alternative after the case split. Introduces the option-payoff notation used by the parity and butterfly mediums.

#### E155 · The risk-neutral probability of a binomial step

`risk_neutral_probability` · easy · 2-3 min

- **Spec:** With d < u and `q := (1 + r - d) / (u - d)` (a frozen noncomputable def), prove the martingale condition `q * u + (1 - q) * d = 1 + r`: under q the expected gross stock return equals the riskless gross return 1 + r.
- **Constructs:** noncomputable def, unfold, field_simp with a ≠ 0 side fact, ring
- **Notes:** Trap: field_simp needs `h : u - d ≠ 0` (from `sub_ne_zero.2 hdu.ne'`) in context, otherwise ring fails (probe5). The card defines q exactly as the frozen binomial-tree rule.

#### E156 · Spot an arbitrage

`spot_an_arbitrage` · easy · 3 min

- **Spec:** Introduce the frozen Market/cost/value/IsArbitrage block. In the 2-asset market over Ω = Bool with prices `![1, 100]` and payoffs `![fun _ => 1, fun b => if b then 105 else 101]` (bond with r = 0, stock), prove the portfolio `![-100, 1]` (borrow 100, buy one share) satisfies `IsArbitrage`.
- **Constructs:** unfolding definitions, Fin.sum_univ_two, ![..] evaluation, Bool cases, norm_num, Or.inr with an explicit state
- **Notes:** The topic's API warm-up for the frozen market block. Cost is 0, so the learner must take the `∃ ω, 0 < value` branch: a trap for anyone who tries `cost < 0`. `norm_num [IsArbitrage, cost, value, Fin.sum_univ_two]` may close most of it; acceptable at easy.

#### M277 · Dominance pricing

`no_arbitrage_dominance` · medium · 10-15 min

- **Spec:** In any `M : Market Ω n` with `NoArbitrage M`, for assets i j with `∀ ω, M.payoff i ω ≤ M.payoff j ω`, prove `M.price i ≤ M.price j`. If moreover `∃ ω, M.payoff i ω < M.payoff j ω`, prove `M.price i < M.price j`.
- **Constructs:** Pi.single portfolios, by_contra / not_lt, Finset.sum over Pi.single (Finset.sum_pi_single'), IsArbitrage witness construction
- **Notes:** Portfolio θ = Pi.single j 1 - Pi.single i 1 (long j, short i). If i = j the strict hypothesis is contradictory, so no `i ≠ j` assumption is needed. grind/aesop/simp_all fail (review1). Teaches the 'build an arbitrage from a violated inequality' pattern that later problems reuse.

#### M278 · Put-call parity from no-arbitrage

`put_call_parity` · medium · 15-20 min

- **Spec:** For the 4-asset market over a Fintype Ω with prices `![1, S0, C, P]` and payoffs bond `fun _ => 1 + r`, stock `S`, call `fun ω => max (S ω - K) 0`, put `fun ω => max (K - S ω) 0`, with -1 < r, prove `NoArbitrage M → C - P = S0 - K / (1 + r)`.
- **Constructs:** lt_trichotomy, explicit 4-asset portfolio ![K/(1+r), -1, 1, -1] and its negative, Fin.sum_univ_four, payoff identity (from the call-put easy), field_simp
- **Notes:** Corrected portfolio (bond, stock, call, put) = ![K/(1+r), -1, 1, -1]: long call, short put, short stock, lend K/(1+r). Its value is 0 in every state (review1) and its cost is C - P - S0 + K/(1+r); use it or its negative, whichever has negative cost. No Nonempty Ω needed. The battery fails (probe4 t1). Trap: K/(1+r) bond units, not K.

#### M279 · Call prices are convex in the strike

`butterfly_spread_convexity` · medium · 15-20 min

- **Spec:** Market of three calls on the same stock S : Ω → ℝ with strikes K1 K2 K3, prices `![C1, C2, C3]` and payoffs `fun ω => max (S ω - Ki) 0`, and λ with 0 < λ < 1 and K2 = λ * K1 + (1 - λ) * K3. Prove `NoArbitrage M → C2 ≤ λ * C1 + (1 - λ) * C3`.
- **Constructs:** pointwise convexity of max(· - K, 0) in K (case analysis), butterfly portfolio ![λ, -1, 1-λ], by_contra, nlinarith
- **Notes:** The real content is the payoff inequality `max (S-K2) 0 ≤ λ max (S-K1) 0 + (1-λ) max (S-K3) 0`, which holds without ordering the strikes: `rcases le_total` on each max, then nlinarith (λ multiplies terms). Distinct from dominance (convexity, not monotonicity).

#### M280 · State prices rule out arbitrage

`state_prices_imply_no_arbitrage` · medium · 15-20 min

- **Spec:** For any `M : Market Ω n` and ψ with `IsStatePrice M ψ`, prove (a) `∀ θ, cost M θ = ∑ ω, ψ ω * value M θ ω` (pricing is linear in payoffs) and (b) `NoArbitrage M`.
- **Constructs:** Finset.sum_comm, Finset.mul_sum, Finset.sum_eq_zero_iff_of_nonneg, Finset.sum_pos / mul_pos, rcases on the arbitrage disjunction
- **Notes:** Easy direction of the finite FTAP; ftap_finite_general reuses it as a milestone. Empty Ω needs no special case (all prices are then 0). aesop and the full battery fail (probe2, probe4 t2). Trap: the sum swap ∑ i ∑ ω ↔ ∑ ω ∑ i.

#### M281 · The one-step binomial model is arbitrage-free iff d < 1 + r < u

`binomial_no_arbitrage_iff` · medium · 15-20 min

- **Spec:** For `binom S0 u d r : Market Bool 2` with prices `![1, S0]` and payoffs bond `fun _ => 1 + r`, stock `fun b => if b then u * S0 else d * S0`, assuming 0 < S0, -1 < r, d < u, prove `NoArbitrage (binom S0 u d r) ↔ d < 1 + r ∧ 1 + r < u`.
- **Constructs:** Iff with two directions, Fin.sum_univ_two, Bool cases, explicit arbitrage portfolios (buy stock/borrow, short stock/lend), the risk-neutral weights q and 1-q as a certificate, nlinarith
- **Notes:** (→) by contraposition: 1+r ≤ d gives arbitrage ![-S0, 1]; u ≤ 1+r gives ![S0, -1]. (←) for any θ, q·V(true) + (1-q)·V(false) = (1+r)·cost with q ∈ (0,1), which forces V = 0 and cost = 0. The battery fails (probe4 t3).

#### M282 · Replicating a claim in the binomial model

`binomial_replication` · medium · 15-20 min

- **Spec:** In the binomial market (0 < S0, -1 < r, d < u) with claim payoff V : Bool → ℝ, prove (a) `∃! θ : Fin 2 → ℝ, ∀ b, value binom θ b = V b`; (b) the replicating portfolio's cost equals `(q * V true + (1 - q) * V false) / (1 + r)` with q := (1+r-d)/(u-d); (c) in the 3-asset market `⟨![1, S0, c], ![bond, stock, V]⟩`, `NoArbitrage → c = (q * V true + (1 - q) * V false) / (1 + r)` (law of one price).
- **Constructs:** ExistsUnique (refine ⟨_, _, _⟩), solving a 2×2 linear system (delta hedge Δ = (V true - V false)/((u - d) S0)), field_simp, law of one price via a long-claim/short-replica portfolio
- **Notes:** (c) extends a Fin 2 portfolio to Fin 3 (`![θ 0, θ 1, -1]` and its negative; payoff 0, cost ≠ 0). Do not assume d < 1+r < u in (a)/(b): replication holds regardless. Different from binomial_no_arbitrage_iff: completeness and pricing, not existence of arbitrage.

#### M283 · Complete markets: unique state prices and Arrow securities

`complete_market_arrow_securities` · medium · 15-20 min

- **Spec:** Square market `M : Market (Fin n) n` whose payoffs are given by A : Matrix (Fin n) (Fin n) ℝ (`M.payoff i ω = A i ω`) with `IsUnit A.det`. Prove (a) any two ψ, ψ' with `∀ i, M.price i = ∑ ω, ψ ω * A i ω` (and the same for ψ') are equal; (b) `NoArbitrage M → ∀ ω, 0 < (A⁻¹ *ᵥ M.price) ω`.
- **Constructs:** Matrix.mulVec, vecMul, mul_nonsing_inv / nonsing_inv_mul, Matrix.vecMul_vecMul, dotProduct_mulVec, injectivity of mulVec for invertible A, Pi.single
- **Notes:** Solution path for (b): the Arrow security θ := Pi.single ω 1 ᵥ* A⁻¹ pays 1 in state ω and 0 elsewhere; its cost is (A⁻¹ *ᵥ price) ω, so cost ≤ 0 would be an arbitrage. Trap: index orientation (price = A *ᵥ ψ, value of θ = θ ᵥ* A). The converse (positive state prices ⇒ NA) is state_prices_imply_no_arbitrage and is deliberately not asked.

#### M284 · Trinomial model: many risk-neutral measures, an interval of prices

`trinomial_incomplete_market` · medium · 15 min

- **Spec:** Over Ω = Fin 3 with r = 0, S0 = 100, S1 = ![120, 100, 80], with frozen `EMM q := (∀ i, 0 < q i) ∧ ∑ i, q i = 1 ∧ ∑ i, q i * S1 i = 100`: prove (a) `EMM q ↔ ∃ t, 0 < t ∧ t < 1/2 ∧ q = ![t, 1 - 2*t, t]`; (b) for the call with strike 100 (payoff ![20, 0, 0]), `{c | ∃ q, EMM q ∧ c = ∑ i, q i * payoff i} = Set.Ioo 0 10`.
- **Constructs:** funext over Fin 3 (fin_cases / Fin.forall_fin_succ), Fin.sum_univ_three, Set.ext, existential witnesses, linarith
- **Notes:** Teaches incompleteness: an EMM exists but is not unique, so no-arbitrage gives an interval of call prices, not one price. simp_all and aesop fail on (a) (review1). Pairs with complete_market_arrow_securities (unique vs non-unique state prices).

#### M285 · Bond price, yield and Macaulay duration

`bond_price_duration` · medium · 15-20 min

- **Spec:** With cash flows c : ℕ → ℝ at t = 0..T, `bondPrice T c y := ∑ t ∈ range (T+1), c t / (1+y)^t` and `duration T c y := (∑ t ∈ range (T+1), t * c t / (1+y)^t) / bondPrice T c y`, prove (a) for -1 < y and `bondPrice T c y ≠ 0`, `HasDerivAt (bondPrice T c) (- duration T c y * bondPrice T c y / (1 + y)) y`; (b) if `∀ t, 0 ≤ c t` and some t with 1 ≤ t ≤ T has 0 < c t, then `StrictAntiOn (bondPrice T c) (Set.Ioi (-1))`.
- **Constructs:** HasDerivAt.fun_sum, HasDerivAt.inv / HasDerivAt.pow, HasDerivAt.congr_deriv, Finset.sum_div, StrictAntiOn, Finset.sum_lt_sum, pow_lt_pow_left₀ / div_lt_div_of_pos_left
- **Notes:** fun_prop does not close (a) (probe7). `HasDerivAt.zpow` does not exist; write the term as `c t * ((1+y)^t)⁻¹` and use HasDerivAt.inv with pow, or hasDerivAt_zpow. Trap: the t = 0 term (derivative 0, cast `((0:ℕ):ℝ)`). For (b), compare the sums termwise rather than using the derivative. The positive cash flow must lie in 1..T (a flow at t = 0 or beyond T does not depend on y / is not in the sum).

#### M286 · The Kelly criterion for a two-outcome bet

`kelly_two_outcome` · medium · 15-20 min

- **Spec:** With frozen `growth p b f` (0 < p < 1, b > 0) and f* := p - (1 - p) / b: under the edge condition `1 - p < p * b` prove (a) 0 < f* ∧ f* < 1; (b) ∀ f, 0 ≤ f → f < 1 → growth p b f ≤ growth p b f*, and `growth p b f = growth p b f* → f = f*`; (c) 0 < growth p b f*. Without an edge (`p * b ≤ 1 - p`) prove (d) ∀ f, 0 ≤ f → f < 1 → growth p b f ≤ 0 = growth p b 0 (do not bet).
- **Constructs:** Real.log_le_sub_one_of_pos, Real.log_lt_sub_one_of_pos, Real.log_div, field_simp, identities 1 + b f* = p(1+b) and 1 - f* = (1-p)(1+b)/b, nlinarith with weighted bounds
- **Notes:** Solution path: growth f - growth f* = p log((1+bf)/(1+bf*)) + (1-p) log((1-f)/(1-f*)) ≤ p(·-1) + (1-p)(·-1) = 0 exactly; strictness from log_lt_sub_one_of_pos; (c) is (b) strict at f = 0; (d) by log(1+bf) ≤ bf, log(1-f) ≤ -f (compiled in review3). The battery fails (probe4 t5). Technique overlap: M098 (MLE for a coin) uses the same two-outcome log x ≤ x - 1 argument; the card should cite M098, and this problem adds the domain content (edge condition, Kelly formula, no-edge case). The calculus side of Kelly is in kelly_overbetting_threshold.

#### M287 · The two-asset minimum-variance portfolio

`two_asset_minimum_variance` · medium · 15-20 min

- **Spec:** On a Fintype Ω with weights p ≥ 0, Σ p = 1, and frozen E, Var, Cov (Finset sums), for returns X Y : Ω → ℝ prove (a) `Var p (fun ω => w * X ω + (1 - w) * Y ω) = w^2 * Var p X + (1-w)^2 * Var p Y + 2*w*(1-w) * Cov p X Y`; (b) if `0 < Var p X + Var p Y - 2 * Cov p X Y` then w* := (Var p Y - Cov p X Y) / (Var p X + Var p Y - 2 * Cov p X Y) satisfies `∀ w, Var p (mix w*) ≤ Var p (mix w)`.
- **Constructs:** Finset.sum_add_distrib, Finset.mul_sum, linearity of E (have-lemmas, E of a constant uses Σ p = 1), ring_nf under sums, completing the square, nlinarith with sq_nonneg (w - w*)
- **Notes:** (a) is the domain content (bilinearity of variance over finite weights); (b) completes the square and must use (a). The fixed 2-asset instance; the n-asset version is global_minimum_variance. Distinct from M091/M092 (independent sums, measure-theoretic variance).

#### M288 · No-arbitrage band for the futures basis with a borrow/lend spread

`futures_basis_band` · medium · 20 min, moved here from topic 24

- **Spec:** Spec over ℝ: spot S > 0, futures price F, simple per-period rates 0 ≤ rl ≤ rb. A zero-cost portfolio holds x spot units and y long futures and carries the cash c = -x*S, which grows as `grow c := if 0 ≤ c then c*(1+rl) else c*(1+rb)`. Its payoff is `payoff x y ST := x*ST + y*(ST - F) + grow (-x*S)`. `IsArb x y := (∀ ST ≥ 0, 0 ≤ payoff x y ST) ∧ ∃ ST ≥ 0, 0 < payoff x y ST`. Prove `(¬ ∃ x y, IsArb x y) ↔ S*(1+rl) ≤ F ∧ F ≤ S*(1+rb)`.
- **Constructs:** if-then-else financing, ∀/∃ over terminal prices, choosing witness portfolios (cash-and-carry x=1, y=-1; reverse x=-1, y=1), linear-in-ST argument at ST = 0 and at large ST, split_ifs + nlinarith
- **Notes:** Not arithmetic in disguise: any static portfolio that is riskless for every terminal price must have x + y = 0 and nonpositive payoff. Reviewer re-checked the ← direction: payoff = (x+y)·ST + K with K = -yF + grow(-xS); x+y < 0 fails at large ST; x+y > 0 forces K < 0 (split x ≥ 0 / x < 0, using the band and F > 0), so ST = 0 is a loss; x+y = 0 gives payoff = K ≤ 0. Trap: F > 0 must be derived from S(1+rl) ≤ F.

#### H163 · Fundamental theorem for one risky asset over n states

`ftap_one_risky_asset` · hard · 1-1.5 h

- **Spec:** For a Fintype, Nonempty Ω, bond price 1 paying 1 + r (-1 < r) and stock price S0 paying S : Ω → ℝ, the 2-asset market `⟨![1, S0], ![fun _ => 1 + r, S]⟩` satisfies `NoArbitrage ↔ ∃ q : Ω → ℝ, (∀ ω, 0 < q ω) ∧ ∑ ω, q ω = 1 ∧ ∑ ω, q ω * S ω = (1 + r) * S0`.
- **Constructs:** Finset.exists_min_image/exists_max_image, by_contra with push_neg, explicit arbitrage portfolios, constructing q as a mixture of uniform weights and a point mass (if-then-else), Finset.sum_ite_eq', Fintype.card casts, field_simp
- **Milestones:**
  1. EMM ⇒ NA: an equivalent martingale q gives NoArbitrage (cost = Σ q·value/(1+r)).
  2. NA ⇒ straddle: NoArbitrage → (∃ ω, S ω < (1+r)S0) ∧ (∃ ω, (1+r)S0 < S ω), or ∀ ω, S ω = (1+r)S0.
  3. Mixing: if S ωm < c < S ωM then ∃ q with all q ω > 0, Σ q = 1 and Σ q S = c (mix uniform with δ at ωM or ωm, weight t = (c - m)/(S ωM - m) where m is the uniform mean).
  4. Degenerate case: all S ω = (1+r)S0 gives q uniform.
- **Notes:** Solution path: milestone 2 by contradiction with portfolios ![-S0, 1] / ![S0, -1]; milestone 3 by a 3-way split on the uniform mean m vs c (probe6 compiled positivity and the degenerate case; finish the weighted-sum algebra with plain `have`, not `set`). Trap: `Fintype.card Ω : ℕ` must be cast to ℝ before dividing. Elementary constructive proof; the general n-asset case by separation is ftap_finite_general.

#### H164 · The Cox-Ross-Rubinstein formula

`crr_binomial_pricing_formula` · hard · 1-1.5 h

- **Spec:** With the frozen backward-induction value `euroV q r u d g : ℕ → ℝ → ℝ` (`| 0, s => g s | m+1, s => (q * euroV m (u*s) + (1-q) * euroV m (d*s)) / (1+r)`), prove for all m and s, with 0 < 1 + r: `euroV q r u d g m s = (∑ j ∈ range (m+1), (m.choose j : ℝ) * q^j * (1-q)^(m-j) * g (u^j * d^(m-j) * s)) / (1+r)^m`.
- **Constructs:** induction m generalizing s, Finset.sum_range_succ / sum_range_succ', Nat.choose_succ_succ, Finset.sum_add_distrib, pow_succ, natural subtraction m - j with j ≤ m (Finset.mem_range, Nat.sub_add_comm), mul_comm under g's argument
- **Milestones:**
  1. Node reindexing: for j ≤ m, `u * (u^j * d^(m-j) * s) = u^(j+1) * d^(m-j) * s` and `d * (u^j * d^(m-j) * s) = u^j * d^(m+1-j) * s`.
  2. Weighted Pascal step: for F : ℕ → ℝ, q * Σ_{j≤m} C(m,j) q^j (1-q)^(m-j) F(j+1) + (1-q) * Σ_{j≤m} C(m,j) q^j (1-q)^(m-j) F j = Σ_{j≤m+1} C(m+1,j) q^j (1-q)^(m+1-j) F j.
  3. Induction: plug the induction hypothesis at u*s and d*s, rewrite the nodes, apply the Pascal step, and fix the discount factor (1+r)^(m+1).
- **Notes:** Solution path: prove the Pascal step by the shift-and-merge argument of add_pow (split off j = 0 and j = m+1, combine the middle with choose_succ_succ), with F j := g (u^j * d^(m+1-j) * s). Automation fails (review3: simp_all with induction, grind). Main trap: ℕ subtraction in exponents; state the Pascal step with F applied to j, not to node prices. The formula holds for any real q; no no-arbitrage hypothesis.

#### H165 · Never exercise an American call early

`american_call_no_early_exercise` · hard · 45-75 min

- **Spec:** In the m-period binomial tree with q := (1+r-d)/(u-d), d < 1 + r < u, 0 ≤ r, 0 ≤ K, define frozen `euro` (`| 0, s => max (s - K) 0 | m+1, s => (q*euro m (u*s) + (1-q)*euro m (d*s))/(1+r)`) and `amer` (`| 0, s => max (s - K) 0 | m+1, s => max (s - K) ((q*amer m (u*s) + (1-q)*amer m (d*s))/(1+r))`). Prove `∀ m s, amer m s = euro m s`.
- **Constructs:** induction generalizing s, risk-neutral martingale identity, le_div_iff₀, linear_combination, max_eq_right, K/(1+r)^m ≤ K via one_le_pow₀
- **Milestones:**
  1. 0 < q < 1 and q*u + (1-q)*d = 1 + r.
  2. European lower bound: s - K/(1+r)^m ≤ euro m s (induction on m generalizing s).
  3. With r ≥ 0 and K ≥ 0: s - K ≤ euro m s, and 0 ≤ euro m s.
  4. Induction: amer m s = euro m s (the exercise value never beats continuation).
- **Notes:** Solution path: milestone 2 compiled in probe6 (induction, le_div_iff₀, linear_combination (-s)*hmart - hk, nlinarith); then amer (m+1) s = max (s-K) (euro (m+1) s) = euro (m+1) s by milestone 3 and the IH. Works for every real s (the recursion is linear in s). Trap: without 0 ≤ r the result is false; r ≥ 0 is used exactly in K/(1+r)^m ≤ K.

#### H166 · Overbetting: the critical Kelly fraction

`kelly_overbetting_threshold` · hard · 1-1.5 h

- **Spec:** With frozen `growth p b f`, 0 < p < 1, b > 0, edge `1 - p < p * b` and f* := p - (1 - p) / b, prove there is a unique critical fraction above Kelly where log growth turns negative: `∃! fc, fc ∈ Set.Ioo f* 1 ∧ growth p b fc = 0`, and for that fc, `(∀ f ∈ Set.Ioo 0 fc, 0 < growth p b f) ∧ (∀ f ∈ Set.Ioo fc 1, growth p b f < 0)`.
- **Constructs:** HasDerivAt.log, HasDerivAt.const_mul/add, HasDerivAt.deriv, ContinuousOn from HasDerivAt.continuousAt, strictMonoOn_of_deriv_pos, strictAntiOn_of_deriv_neg, interior of Icc/Ico, intermediate_value_Icc', StrictAntiOn.injOn, Real.log_le_log, Real.exp_log, min
- **Milestones:**
  1. Derivative: for f with 0 < 1 + b f and f < 1, `HasDerivAt (growth p b) (p * b / (1 + b * f) - (1 - p) / (1 - f)) f`, and this equals b (f* - f) / ((1 + b f)(1 - f)).
  2. Shape: growth is StrictMonoOn (Set.Icc 0 f*) and StrictAntiOn (Set.Ico f* 1).
  3. A losing bet exists: some f1 ∈ (f*, 1) has growth p b f1 < 0 (use growth f ≤ p log(1+b) + (1-p) log(1-f) and choose 1 - f1 = min((1 - f*)/2, exp(-(p log(1+b))/(1-p) - 1))).
  4. IVT: growth f* > 0 (from kelly_two_outcome or monotonicity from growth 0 = 0) and growth f1 < 0 give fc ∈ (f*, f1) with growth fc = 0.
- **Notes:** Solution path: milestone 1 compiled in review3; milestones 2 by the deriv-sign lemmas (the sign of f* - f), 3 by the compiled log bound, 4 by intermediate_value_Icc'; uniqueness and the sign claims follow from strict antitonicity on [f*, 1) and strict monotonicity on [0, f*] with growth 0 = 0. Domain fact: betting more than the critical fraction (about 2f* for small edges) makes wealth shrink almost surely. Teaches the calculus/IVT side that kelly_two_outcome (Gibbs-style) does not.

#### H167 · The global minimum-variance portfolio

`global_minimum_variance` · hard · 1-1.5 h

- **Spec:** For k ≥ 1 ([NeZero k]) assets with covariance `S : Matrix (Fin k) (Fin k) ℝ`, `S.PosDef`, let `w* := (1 ⬝ᵥ (S⁻¹ *ᵥ 1))⁻¹ • (S⁻¹ *ᵥ 1)`. Prove (a) ∑ i, w* i = 1; (b) ∀ w with ∑ i, w i = 1, `w* ⬝ᵥ (S *ᵥ w*) ≤ w ⬝ᵥ (S *ᵥ w)`; (c) `w* ⬝ᵥ (S *ᵥ w*) = (1 ⬝ᵥ (S⁻¹ *ᵥ 1))⁻¹`; (d) for w with ∑ i, w i = 1, equality in (b) implies w = w*.
- **Constructs:** Matrix.PosDef, PosDef.inv, PosDef.dotProduct_mulVec_pos (with star_trivial), PosDef.isUnit, mul_nonsing_inv, mulVec_mulVec, dotProduct_mulVec, symmetry via IsHermitian.eq + conjTranspose_eq_transpose_of_trivial + vecMul_transpose, dotProduct_smul, sum as 1 ⬝ᵥ w
- **Milestones:**
  1. 0 < 1 ⬝ᵥ (S⁻¹ *ᵥ 1) (PosDef.inv + dotProduct_mulVec_pos at the vector 1 ≠ 0).
  2. S *ᵥ w* = c • 1 with c = (1 ⬝ᵥ (S⁻¹ *ᵥ 1))⁻¹.
  3. For δ with 1 ⬝ᵥ δ = 0: δ ⬝ᵥ (S *ᵥ w*) = 0.
  4. Expansion: (w* + δ) ⬝ᵥ S *ᵥ (w* + δ) = w* ⬝ᵥ S *ᵥ w* + 2 δ ⬝ᵥ S *ᵥ w* + δ ⬝ᵥ S *ᵥ δ, using symmetry of S.
- **Notes:** Solution path: write w = w* + δ; milestones 3+4 give var(w) = var(w*) + δᵀSδ ≥ var(w*); equality forces δ = 0 by PosDef. Milestone 1 re-compiled in review2. Trap: `dotProduct_mulVec_pos` is stated with `star x`; on ℝ use simp/star_trivial. `∑ i, w i` must be rewritten as `1 ⬝ᵥ w` explicitly. Use root `dotProduct_comm` (`Matrix.dotProduct_comm` does not exist).

#### H168 · The tangency portfolio maximises the Sharpe ratio

`maximum_sharpe_tangency_portfolio` · hard · 1-1.5 h

- **Spec:** With covariance S (`S.PosDef`) and excess-return vector e ≠ 0 (e = μ - r·1), define `sharpe w := (w ⬝ᵥ e) / Real.sqrt (w ⬝ᵥ (S *ᵥ w))`. Prove (a) ∀ w ≠ 0, `sharpe w ≤ Real.sqrt (e ⬝ᵥ (S⁻¹ *ᵥ e))`; (b) `sharpe (S⁻¹ *ᵥ e) = Real.sqrt (e ⬝ᵥ (S⁻¹ *ᵥ e))`; (c) ∀ c > 0, `sharpe (c • w) = sharpe w` (leverage with the riskless asset does not change the Sharpe ratio).
- **Constructs:** S-weighted Cauchy-Schwarz by completing the square, PosDef.inv, PosSemidef.dotProduct_mulVec_nonneg, mul_nonsing_inv, symmetric bilinear algebra (dotProduct_mulVec, vecMul_transpose), Real.le_sqrt, Real.sqrt_le_sqrt, Real.div_sqrt, Real.sqrt_mul_self, div_le_iff₀
- **Milestones:**
  1. S *ᵥ (S⁻¹ *ᵥ e) = e, and x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ (S *ᵥ x) (symmetry).
  2. Cauchy-Schwarz in the S-metric: (w ⬝ᵥ e)^2 ≤ (w ⬝ᵥ S *ᵥ w) * (e ⬝ᵥ S⁻¹ *ᵥ e), from 0 ≤ (w - tS⁻¹e)ᵀS(w - tS⁻¹e) at t = (w ⬝ᵥ e)/(e ⬝ᵥ S⁻¹ e).
  3. 0 < w ⬝ᵥ S *ᵥ w for w ≠ 0, and 0 < e ⬝ᵥ S⁻¹ *ᵥ e.
  4. sqrt algebra: from x^2 ≤ a*b with a > 0, b ≥ 0 conclude x / √a ≤ √b (handle x < 0 separately).
- **Notes:** Solution path: milestone 2 then 4 give (a); (b) uses (S⁻¹e)ᵀS(S⁻¹e) = eᵀS⁻¹e, dotProduct_comm and `Real.div_sqrt`; (c) pulls c² out of the sqrt (Real.sqrt_mul_self). Technique overlap: M090 (Cauchy-Schwarz for expectations) uses the discriminant idea for integrals; here it is in the S⁻¹ metric with matrix algebra, and the domain result is the tangency portfolio. Shares the PosDef API with global_minimum_variance but a different optimisation (Cauchy-Schwarz instead of orthogonal decomposition).

#### H169 · The fundamental theorem of asset pricing (finite, one period)

`ftap_finite_general` · hard · 1.5-2 h

- **Spec:** For every `M : Market Ω n` over a Fintype Ω, prove `NoArbitrage M ↔ ∃ ψ, IsStatePrice M ψ` (Dybvig-Ross / Stiemke: no strong arbitrage iff a strictly positive state-price vector exists; with a bond paying 1 + r, q := (1+r)ψ is an equivalent martingale measure).
- **Constructs:** LinearMap construction (gain map θ ↦ (none ↦ -cost θ, some ω ↦ value θ ω) into Option Ω → ℝ), LinearMap.range, Submodule.closed_of_finiteDimensional, stdSimplex with convex_stdSimplex / isCompact_stdSimplex / single_mem_stdSimplex, geometric_hahn_banach_compact_closed, StrongDual, map_sum/map_smul coordinate decomposition, Set.disjoint_left, Option case analysis
- **Milestones:**
  1. (⇐) State prices ⇒ NoArbitrage (as in state_prices_imply_no_arbitrage).
  2. The gain map is linear and its range is closed in Option Ω → ℝ.
  3. NoArbitrage M → Disjoint (stdSimplex ℝ (Option Ω)) (range of the gain map).
  4. A continuous linear functional bounded below on a submodule vanishes on it.
  5. Coordinates: f x = ∑ j, x j * f (Pi.single j 1); f < 0 on simplex vertices; ψ ω := f (Pi.single (some ω) 1) / f (Pi.single none 1).
- **Notes:** Solution path: separate the compact simplex from the closed subspace L = range(gain) (instances on Option Ω → ℝ found automatically; separation call re-compiled in review2). From f < u < v < f on L and 0 ∈ L: f < 0 on the simplex, and f = 0 on L (milestone 4, compiled in probe4); evaluating f(gain(Pi.single i 1)) = 0 gives price i = Σ ψ payoff i. Alternative route: ProperCone.hyperplane_separation. Trap: parenthesise `((v - 1) / f b) • b`. Empty Ω needs no special handling (the simplex over Option Ω still contains `none`). Capstone, top of the hard band.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Market/cost/value/IsArbitrage/NoArbitrage block elaborates (re-verified by reviewer) | yes | review1.lean: the frozen structure and four defs compiled; `pcp` 4-asset market `⟨![1, S0, C, P], ![fun _ => 1 + r, S, fun ω => max (S ω - K) 0, fun ω => max (K - S ω) 0]⟩` compiled |
| Put-call parity portfolio sign (reviewer check) | yes | review1.lean: the draft's `![K/(1+r), 1, -1, 1]` has value K + S - call + put = 2K (not 0). The corrected `![K/(1+r), -1, 1, -1]` (bond, stock, call, put) has value 0 in every state: `simp [value, pcp, Fin.sum_univ_four]; field_simp; rcases le_total (S ω) K` then `max_eq_left/right` and ring compiled |
| Easy call-put identity automation (reviewer check) | yes | review1.lean: `grind` closes `max (S - K) 0 - max (K - S) 0 = S - K`; simp (no progress), aesop, norm_num and linarith fail. `rw [show K - S = -(S - K) by ring, max_zero_sub_max_neg_zero_eq_self]` also closes it, so exact?/apply? may find it after the rewrite. BANNED: grind on the card |
| Tier battery on trinomial (a) and dominance (reviewer re-run) | yes | review1.lean: `simp_all [EMM, Fin.sum_univ_three, Fin.forall_fin_succ]` leaves both mp/mpr goals; aesop fails exhaustively; grind on dominance fails ('grind failed', cutsat assignment n := 2) |
| Draft tier battery on parity, state prices, binomial NA, Kelly (probe4) | yes | draft probe4.lean: t1-t6 failed simp_all, aesop, grind, norm_num, linarith, nlinarith, positivity, decide, omega (not re-run by reviewer except as noted) |
| geometric_hahn_banach_compact_closed on Option Ω → ℝ (reviewer re-verified) | yes | review2.lean: `obtain ⟨f, u, v, hfu, huv, hfv⟩ := geometric_hahn_banach_compact_closed (convex_stdSimplex ℝ _) (isCompact_stdSimplex ℝ _) L.convex L.closed_of_finiteDimensional hd` compiled for `L : Submodule ℝ (Option Ω → ℝ)`; signature gives `(∀ a ∈ s, f a < u) ∧ u < v ∧ ∀ b ∈ t, v < f b` |
| range of the gain map θ ↦ (-cost, payoffs) is closed | yes | draft probe7.lean: `def gain (M) : (Fin n → ℝ) →ₗ[ℝ] (Option Ω → ℝ)` built; `(LinearMap.range (gain M)).closed_of_finiteDimensional : IsClosed …` compiled |
| continuous linear functional bounded below on a submodule vanishes | yes | draft probe4.lean: `by_contra hne; have := h (((v - 1) / f b) • b) (L.smul_mem _ hb); rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this; linarith` compiled (parenthesise `((v-1)/f b) • b`) |
| decompose a functional on Option Ω → ℝ over coordinate vectors | yes | draft probe3.lean: `f x = ∑ j, x j * f (Pi.single j 1)` proved by `conv_lhs => rw [show x = ∑ j, x j • Pi.single j (1:ℝ) by ext k; simp [Pi.single_apply]]; simp [map_sum, map_smul]` |
| stdSimplex API and ProperCone.hyperplane_separation | yes | draft #check: convex_stdSimplex, isCompact_stdSimplex, single_mem_stdSimplex; `ProperCone.hyperplane_separation : (C : ProperCone ℝ E) → Convex ℝ K → IsCompact K → Disjoint K ↑C → ∃ f, …` |
| PosDef inverse API and positivity of 1ᵀS⁻¹1 (reviewer re-verified) | yes | review2.lean: `#check @Matrix.PosDef.inv : M.PosDef → M⁻¹.PosDef`, `PosDef.dotProduct_mulVec_pos : M.PosDef → x ≠ 0 → 0 < star x ⬝ᵥ M *ᵥ x`, `PosDef.isUnit : M.PosDef → IsUnit M`; `example [NeZero k] (hS : S.PosDef) : 0 < (1 : Fin k → ℝ) ⬝ᵥ (S⁻¹ *ᵥ 1) := by have h := hS.inv.dotProduct_mulVec_pos (x := (1 : Fin k → ℝ)) (by simp); simpa using h` compiled |
| matrix-vector lemma names (reviewer re-verified the risky ones) | yes | review2/review4: `Matrix.dotProduct_mulVec : v ⬝ᵥ A *ᵥ w = v ᵥ* A ⬝ᵥ w`, root `dotProduct_comm` ok, `Matrix.dotProduct_comm` is an unknown constant, `Matrix.nonsing_inv_mul`, `Matrix.vecMul_vecMul` ok; draft also #checked mulVec_mulVec, vecMul_transpose, mulVec_transpose, dotProduct_single, PosDef.isHermitian, IsHermitian.eq, conjTranspose_eq_transpose_of_trivial, mul_nonsing_inv |
| log inequalities for Kelly (reviewer re-verified) | yes | review2.lean: `Real.log_le_sub_one_of_pos : 0 < x → log x ≤ x - 1`, `Real.log_lt_sub_one_of_pos : 0 < x → x ≠ 1 → log x < x - 1`; review4: `Real.log_le_log : 0 < x → x ≤ y → log x ≤ log y`, `Real.exp_log`, `Real.log_exp` |
| Real.sum_mul_log_le (packaged Gibbs inequality) | **no** | review2.lean: `Unknown constant Real.sum_mul_log_le` (confirms draft). Not needed after the horse-race problem was dropped |
| Kelly growth derivative and no-edge bound (reviewer probe) | yes | review3.lean: `HasDerivAt (growth p b) (p * b / (1 + b * f) - (1 - p) / (1 - f)) f` from `((ha.log h1.ne').const_mul p).add ((hc.log _).const_mul (1 - p))` after an `e : … := by ring` rewrite compiled; no-edge `growth p b f ≤ 0` by two `Real.log_le_sub_one_of_pos` and nlinarith compiled; `growth p b f ≤ p * log (1 + b) + (1 - p) * log (1 - f)` by `Real.log_le_log` compiled |
| monotonicity from derivative sign and IVT (for the Kelly overbetting hard) | yes | review2.lean: `strictAntiOn_of_deriv_neg : Convex ℝ D → ContinuousOn f D → (∀ x ∈ interior D, deriv f x < 0) → StrictAntiOn f D`, `strictMonoOn_of_deriv_pos` (same shape), `intermediate_value_Icc' : a ≤ b → ContinuousOn f (Icc a b) → Icc (f b) (f a) ⊆ f '' Icc a b`, `HasDerivAt.log`, `Real.tendsto_log_nhdsGT_zero`; review4: `HasDerivAt.deriv`, `HasDerivAt.continuousAt`, `StrictAntiOn.injOn` |
| Real.sqrt lemmas for Sharpe ratio | yes | review4: `Real.sqrt_mul_self : 0 ≤ x → √(x * x) = x`, `Real.div_sqrt : x / √x = √x`; draft #check: Real.le_sqrt, Real.sqrt_sq, Real.sqrt_le_sqrt, Real.sqrt_lt_sqrt |
| derivative lemmas for bond duration | yes | review2: `HasDerivAt.fun_sum : (∀ i ∈ u, HasDerivAt (A i) (A' i) x) → HasDerivAt (fun y => ∑ i ∈ u, A i y) (∑ i ∈ u, A' i) x`; draft #check: HasDerivAt.pow, HasDerivAt.inv, HasDerivAt.const_mul, HasDerivAt.div_const, hasDerivAt_zpow; `HasDerivAt.zpow` does NOT exist; the duration statement elaborates and fun_prop does not close it (probe7) |
| CRR backward-induction def, closed-form statement and battery (reviewer re-run) | yes | review3.lean: `noncomputable def euroV (q r u d : ℝ) (g : ℝ → ℝ) : ℕ → ℝ → ℝ \| 0, s => g s \| m+1, s => …` and the closed form with `(m.choose j : ℝ) * q^j * (1-q)^(m-j) * g (u^j * d^(m-j) * s)` elaborate; `induction m generalizing s <;> simp_all [euroV, Finset.sum_range_succ]` and `grind [euroV]` fail (fell through to sorry) |
| American-call milestone (European call ≥ s - K/(1+r)^m) has a short proof | yes | draft probe6.lean: induction on m generalizing s, `rw [le_div_iff₀ hr]`, `hk : K / (1+r)^(m+1) * (1+r) = K/(1+r)^m := by rw [pow_succ]; field_simp`, `linear_combination (-s) * hmart - hk`, then nlinarith compiled |
| FTAP one-asset mixing construction | yes | draft probe6.lean: positivity of `fun ω => (1 - t) / N + if ω = ωM then t else 0` (`dsimp only; split_ifs <;> positivity`) and the degenerate uniform case compiled; final weighted-sum algebra left unfinished (path sound: (1-t)m + tM = c at t = (c-m)/(M-m)) |
| Finset/order lemmas | yes | draft #check plus review4: Finset.sum_pi_single', Finset.sum_ite_eq', Fin.sum_univ_three : ∑ i, f i = f 0 + f 1 + f 2, Finset.sum_eq_zero_iff_of_nonneg, Finset.sum_pos, Finset.sum_le_sum, Finset.sum_lt_sum_of_nonempty, Finset.exists_max_image, Finset.exists_min_image, Finset.sum_comm, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_succ_succ, add_pow, Fin.sum_univ_two, Fin.sum_univ_four, div_le_div_iff₀ |
| risk-neutral identity needs u - d ≠ 0 in context | yes | draft probe5.lean: `(1+r-d)/(u-d)*u + (1-(1+r-d)/(u-d))*d = 1+r` is NOT closed by `field_simp; ring` from `d < u` alone; closes with `u - d ≠ 0` in context |

**Open questions for the topic pilot:**

- Easy IDs: the three warm-ups need E-IDs appended after E127 and after the warm-ups of topics 11-17. Who assigns the final numbering (and runs tools/lean_renumber.py)?
- Shared frozen block: each problem re-declares Market/cost/value/IsArbitrage/NoArbitrage/IsStatePrice in its own namespace. Should guide_sync's spoiler check exempt these shared definition lines in guide examples, or should guides use a differently named toy market?
- Bond convention: frozen as price 1 paying 1 + r (alternative: price 1/(1+r) paying 1). Confirm for consistency with later topic-24 problems.
- kelly_two_outcome repeats M098's two-outcome Gibbs technique (log x ≤ x - 1 weighted). It is kept because the brief names Kelly and it adds the edge/no-edge domain content; accept, or move parts (a)-(c) into kelly_overbetting_threshold as milestones and drop the medium?
- maximum_sharpe_tangency_portfolio reuses the discriminant/completing-square idea of M090 (Cauchy-Schwarz for expectations) in a matrix setting. Accept the overlap?
- ftap_finite_general is estimated at 1.5-2 h. If testing shows it runs longer, give the gain map and its closedness as frozen spec lemmas?
- The FTAP mixing step (ftap_one_risky_asset) was only partly compiled in probe6; the author should finish the weighted-sum algebra with plain `have`s when writing the solution.
- kelly_overbetting_threshold milestone 3 (explicit losing fraction) was only checked for the log bound; the min/exp choice of f1 should be compiled first when writing the solution (fallback: Real.tendsto_log_nhdsGT_zero composed with 1 - f).

<details><summary>Reviewer's changes to the draft</summary>

- put_call_parity: fixed the replicating portfolio. The draft's `![K/(1+r), 1, -1, 1]` has value 2K in every state, not 0. The correct one is `![K/(1+r), -1, 1, -1]` (bond, stock, call, put), and review1.lean checks that its value is 0. Also froze the asset order: bond, stock, call, put.
- Dropped proportional_betting_horse_race. W(b) ≤ W(p) is the n-outcome Gibbs inequality Σ p log b ≤ Σ p log p, which the existing M098 (two outcomes), M158 (maximum entropy) and H090 (Gibbs variational principle) already teach. The odds cancel, so nothing about finance is left in it. Mediums go from 12 to 11.
- Added hard kelly_overbetting_threshold: past f* there is a unique critical fraction fc where log growth reaches 0, and growth is negative beyond it. It teaches the calculus side (HasDerivAt.log, strictMono/AntiOn_of_deriv, intermediate_value_Icc'), which no other problem in the topic covers. Its derivative milestone and log bound compiled in review3, and every lemma name it needs was #checked in review2/review4.
- kelly_two_outcome: added part (d), the no-edge case: if p b ≤ 1 - p, every f in [0,1) gives growth ≤ 0, so do not bet (proof compiled in review3). Stated the equality case precisely as `growth f = growth f* → f = f*`. Added a note on the technique overlap with M098.
- bond_price_duration: the strict monotonicity hypothesis now needs the positive cash flow at some t with 1 ≤ t ≤ T (the draft said only t ≥ 1, but flows after T are not in the sum). Part (b) is now stated as `StrictAntiOn (bondPrice T c) (Set.Ioi (-1))`.
- call_put_payoff_identity: re-ran the battery. grind closes it; simp, aesop, norm_num and linarith fail. `max_zero_sub_max_neg_zero_eq_self` closes it after a rewrite, so BANNED: grind stays and the note mentions the library lemma.
- state_prices_imply_no_arbitrage: reordered so the linear-pricing identity is part (a) and NoArbitrage is part (b), since (b) follows from (a).
- trinomial_incomplete_market: wrote out the frozen EMM predicate in the statement and lowered the time to 15 min. simp_all and aesop fail (review1).
- complete_market_arrow_securities: stated the market type exactly (`Market (Fin n) n`, payoff i ω = A i ω) and moved the Arrow-security construction from the statement into the notes as the solution path.
- american_call_no_early_exercise: wrote out amer's base case and noted that the result holds for every real s, so no positivity of s is needed.
- global_minimum_variance (d): added the budget hypothesis ∑ w = 1 to the equality case. Noted that `Matrix.dotProduct_comm` does not exist (use the root `dotProduct_comm`).
- maximum_sharpe_tangency_portfolio: added a note on the technique overlap with M090.
- features_checked: re-verified at the pin geometric_hahn_banach_compact_closed (signature, and a call on Option Ω → ℝ), the PosDef inverse API with the 1ᵀS⁻¹1 > 0 example, Real.log_* lemmas, HasDerivAt.fun_sum, dotProduct_mulVec / dotProduct_comm (and the absence of Matrix.dotProduct_comm), Real.sum_mul_log_le (absent), the sqrt lemmas, and the automation results for the CRR statement, trinomial (a) and dominance. Added the new Kelly calculus and IVT names.
- Hard count is now 7 (6 drafted plus the Kelly hard), mediums 11, easy 3. Each entry was checked against lean/INDEX.md: no duplicates apart from the technique overlaps noted on Kelly (M098) and Sharpe (M090).

</details>
