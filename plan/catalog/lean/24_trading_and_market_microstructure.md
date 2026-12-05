# Lean 24 · Trading and market microstructure

Catalog section for `lean/medium|hard/24_trading_and_market_microstructure/` (warm-ups in `lean/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../lean.md`](../lean.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (written by the topic pilot, BUILD_SPEC §8.1)

- **Files and header.** Each problem has four files: `problem.lean`, `solution.lean`, `guide.lean`, `cheatsheet.md`. Every `.lean` file uses plain `import Mathlib`. The header line is `/- ID | Title | time | tags…, mathlib`, followed by `GOAL` and `GUIDE` (`Entries R1–Rn …`, plus the line saying each theorem has a SKELETON).
- **Problem file layout.** For mediums and hards, a `/- MODEL: … -/` bullet block comes before `-- BEGIN SPEC` and restates the modeling rules for that problem: units, sign convention, list order, adversarial fills, what the mark is. Each theorem statement sits inside its own `BEGIN/END SPEC` and ends in `:=`. The stub `sorry` goes on its own line after `END SPEC`. `HINTS` H1–H3 come after `end <ID>`: H1 is a nudge, H2 names the entries, H3 is near-code. Solutions explain non-obvious steps with `-- WHY:` comments.
- **Namespaces.** The problem uses namespace `<ID>` (e.g. `M348`) and the guide uses `<ID>Guide`. Spec structures are defined inside the spec region. Defs over ℝ that use `if` or division are `noncomputable`. A finite sample space is an `abbrev Ω := …`, so that `Fintype` is found.
- **Frozen names (repeat them exactly).**
  - E178: `Quote {bid ask : ℤ}`, `Quote.spread`, `cashChange qty px := -(qty * px)`.
  - E179: `Account {cash : ℚ, pos : ℤ}`, `Account.trade a qty px`, `wealth a m := a.cash + a.pos * m`.
  - M348 event-list machine: `Step {mid qty px : ℤ}`, `St {cash inv mid : ℤ}`, `exec s e := ⟨s.cash - e.qty * e.px, s.inv + e.qty, e.mid⟩`, `run s es := es.foldl exec s`, `wealth s := s.cash + s.inv * s.mid`. Sums over events are structural recursion on the list (`spreadCapture`, `inventoryPnl inv m`), not `List.sum ∘ map`.
  - Later state machines reuse `exec`/`run`/`foldl`. One event means "the mid moves, then the fill happens". Books are `Level {px : ℤ, qty : ℕ}` (catalog).
- **Semantics.**
  - Sign: `qty > 0` means the modelled agent buys; cash changes by `-qty*px`, position by `+qty`.
  - Prices are ℤ ticks. A mid inside a one-tick spread is handled with half-ticks (bid 200, ask 202, mid 201). The other option is a ℚ mark (E179). Each spec says which one it uses.
  - Fills are adversarial: any event list is allowed. Time is list position.
  - Probability uses model (a): a uniform `E f := 1/|Ω| * ∑ ω, f ω` over Bool tuples, with `sgn b := if b then 1 else -1`.
  - No theorem asserts profitability. Only identities, bounds and iff-characterisations (E180) are allowed.
- **Guide placeholder objects** (never the problem's own objects):
  - `Pair`/`bump` (record rebuilt with `⟨…⟩`)
  - `Tank`/`fill`/`fillAll`/`tariff` (foldl state machine and a recursive charge)
  - `slack` (sum over `ℤ × ℤ`)
  - `Pt`/`shift`/`total` (ℚ/ℤ cast record)
  - `avg`/`up` and two ±1 coins on `Bool × Bool`
  - a two-currency round trip
  - Caution: E178's guide uses `Level`, which collides with the catalog's book `Level`. Later guides must pick other names (e.g. `Bin`, `Slot`). Generic entries use `{α σ : Type}`, with `α` for events and `σ` for states.
  - Guide examples are written `induction l … with | nil => ?_ | cons x xs ih => ?_`.
- **SKELETON style.**
  - The header is `/- SKELETON · thm_name   (replace \`sorry\` with \`by\`, then these steps)`. Add this phrase to every theorem; E178–E181 lack it.
  - Numbered steps, with entry refs right-aligned (`R4`, `R1 → R3`, `R5, R6`). A plain tactic name (`ring`, `rfl`, `rw [earlier_thm]`) goes where no entry exists.
  - Key `have`s are written out with their full type, e.g. `h1 : wealth (exec s e) - wealth s = …`.
  - Checkpoints read `Checkpoint: the goal is then … with no \`∑\` and no \`if\` left.`
- **Cheatsheet layout.** Sections in order:
  - `Assumed`, `New here`, and a glossary of the trading notions (mid, fill, wealth, spread capture, …)
  - "How to read an entry" and a "Reading the goals" table
  - one Part per theorem with R and W entries
  - `Traps`, then `## Cheatsheet` (Need | Write | Entry)
  - Every `⊢` cell must be reachable, because `guide_sync.py` checks it.
- **Mandatory Traps bullets in every problem** (the learner lost time on both):
  - (1) "The proof starts with `by`": without it, the error is `Unknown identifier \`induction\``.
  - (2) "A FAIL with no Lean error in sight: run `./check -v lean <ID>`." The 25-line tail shows the checker's probe output (`#print axioms`, elaborated defs), and Lean's errors come before it. `tail()` only lifts lines that start with `error`, so it misses Lean's `file:l:c: error`. The README "Run" line should mention `-v` too.
- **Measured automation facts.**
  - `simp only [wealth, exec]` unfolds and reduces field reads of `⟨…⟩`, then `ring` closes. A one-step `have` + `ring` is the standard cons-case lemma.
  - `induction es generalizing s` is needed whenever `run` continues from `exec s e`.
  - `linarith` matches atoms literally:
    - State `ih (exec s e)` with a written-out type (`have h2 : … (s.inv + e.qty) e.mid … := ih (exec s e)`); Lean accepts it by unfolding.
    - `simp only [run, List.foldl_cons, defs] at h2 ⊢` must unfold the same names in both places.
    - `simp only [exec] at h2` alone breaks the match with `wealth`.
  - The nil case closes with `simp [run, defs]`. `spreadCapture [] = 0` closes with `rfl`.
  - "Every element" hypotheses: `rw [List.forall_mem_cons] at h; obtain ⟨he, hes⟩ := h`, then `simp only [defs, he, sub_self, mul_zero, ih hes, add_zero]`.
  - Casts:
    - ℤ→ℚ inside ring goals needs `push_cast` before `ring`.
    - ℕ→ℤ facts use `exact_mod_cast`.
    - `unfold` needs the full name `Quote.spread`, even though Lean prints `q.spread`.
  - Logs:
    - `rw [← Real.log_pos_iff (by positivity), Real.log_mul (by positivity) hc.ne', Real.log_mul ha.ne' hb.ne']` (outer product first), then `constructor <;> intro h <;> linarith`.
    - Bare `simp` does not close it.
  - Finite expectations:
    - `simp [E, all price defs, sgn, Fintype.sum_prod_type]` then `ring`.
    - Every def must be named. `rw [Fintype.sum_prod_type]` splits only the outer `×`.
    - `norm_num` leaves the polynomial unsolved and `decide` fails on ℝ.
    - After `refine ⟨?_, ?_⟩`, use `<;>`.
- **Calibration.** On M348 the learner used 4 verifier runs and no hints, in about 15–20 min against the card's 10–15. Of that, 5 or more minutes went on the `by` and `-v` issues above, not on the maths. Mediums that follow this shape fit their card time once those two traps are documented.


**Scope:** Market microstructure and trading mechanics as small, exact models. The topic covers order books and auctions (price-time priority, crossing, uncrossing), quoting and inventory control, optimal execution under linear impact, PnL accounting (mark-to-market, spread capture vs inventory, FIFO vs average cost), no-arbitrage bands and cycles, causality of backtests, and the classic microstructure models: Roll, Glosten-Milgrom, Kyle and Avellaneda-Stoikov. Boundary: general probability facts (Markov, variance of sums, LLN, martingales via condExp) belong to topic 06 and are only used here. Option pricing, continuous-time stochastic calculus, HJB uniqueness, risk-averse Almgren-Chriss and portfolio optimisation are out of scope. Order-book code is about trading semantics, not data-structure efficiency (that is topic 02).

**Libraries and features:** Mathlib only, no physlib. Specifically: ℤ/ℕ/ℚ/ℝ arithmetic with casts (push_cast, exact_mod_cast); List (foldl, take, filter, map, sum, Pairwise, IsPrefix `<+:`, pairwise_map); Finset and Fintype sums (Fintype.sum_bool, Fintype.sum_prod_type, Finset.sum_range_succ, Finset.sum_comm, Finset.sum_involution, Finset.sum_congr, Finset.sum_mul_sum, sq_sum_le_card_mul_sum_sq); Real.log, Real.exp, Real.sqrt (log_mul, log_pos_iff, exp_add, exp_eq_exp, add_one_le_exp, add_one_lt_exp, sqrt_eq_iff_mul_self_eq); Monotone/Antitone/StrictMonoOn; zpow (zpow_add₀); MeasureTheory/ProbabilityTheory covariance and variance (cov[X, Y; μ], Var[X; μ], MemLp, IndepFun ⟂ᵢ) for the general Roll hard only. Plain `import Mathlib` is fine everywhere; tag every header `mathlib`.

**Modeling rules** (every problem in this topic states these):

- Discrete prices are integer ticks (ℤ) and quantities are integer lots (ℕ unsigned, ℤ when signed). Average-cost accounting works over ℚ (it divides). The continuous models (Roll in the general version, Glosten-Milgrom, Kyle, Avellaneda-Stoikov, quote depth, futures band, execution schedules) work over ℝ. Never floats.
- Sign convention, frozen in every spec: a signed quantity qty > 0 means the modelled agent (market maker / trader) BUYS; cash changes by -qty*px and position by +qty. Rate r i j = units of currency j received for one unit of currency i.
- Time is a discrete step index: the position in an event List, or ℕ/Fin n for paths and execution slices. No wall clock and no latency unless a problem names it. Events are processed strictly in list order and there are no simultaneous events.
- An order book is a List in priority order. Bids are strictly descending in price and asks strictly ascending (List.Pairwise; List.Sorted does not exist at the pin). Within a price, list order is arrival order, so price-time priority means 'consume from the head'. Aggregated books use Level {px : ℤ, qty : ℕ} with every qty > 0. The sell side is defined from the buy side by mirroring (swap sides, negate prices, negate fill prices) wherever both sides are needed.
- Market makers' fills are adversarial: any event list is allowed, and a fill larger than the posted size is clipped to the posted size by the frozen step function.
- Probability uses one of two models, and the spec names which. (a) Finite: an explicit Fintype sample space with uniform average E f = (1/|Ω|) * ∑ ω, f ω (Bool coordinates for trade signs and shocks), or the plain sum ∑ ω over all 2^n paths. (b) Mathlib: (Ω, μ) with IsProbabilityMeasure μ, MemLp X 2 μ for every variable, and pairwise independence given as explicit IndepFun hypotheses. No hidden iid assumptions.
- Results that rest on distribution theory outside the problem are frozen as named definitions, never as axioms. Example: Kyle's market-maker efficiency lam = β*S0/(β^2*S0 + σu^2) from the Gaussian projection theorem, and E[u] = 0 folded into the frozen expected-profit formula. The card says which fact is frozen.
- Equilibria and optimality are explicit conditions. 'x is optimal' is ∀ x', f x' ≤ f x. 'Competitive' is a zero-expected-profit equation. No existence or uniqueness theorem is assumed. HJB optimality is never claimed: Avellaneda-Stoikov problems only check what the stated value-function ansatz implies.
- Frictions (borrow/lend rates, fees, half-spread, impact coefficients) are named parameters with stated sign constraints (e.g. 0 ≤ rl ≤ rb, 0 < S, g/2 < e). Interest is simple, per period.
- Non-anticipation is either built into the type (a strategy at step t receives only the prefix Fin t → E or Fin (t+1) → E), or stated as the property NonAnticipating σ := ∀ ω ω' t, (∀ s ≤ t, ω s = ω' s) → σ ω t = σ ω' t. Every spec says which.
- Fixed small instances come first: 3 currencies, a 3-step Roll model on 32 outcomes, a single price level. General versions (n-step Roll, n-step paths, arbitrary books) are hard problems.
- Each problem lives in its own namespace <ID>. Spec structures (Quote, Account, Level, Book, Resting, Order, Step, St, Fill, Trade) are defined inside the spec region so they are frozen.
- Reserved tokens: `λ` is lambda syntax and `Σ` is the sigma-type token at the pin, so Kyle's price impact is named `lam` and the prior variance `S0`. Defs that divide over ℝ are marked `noncomputable`.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E178 | Quotes in ticks: the spread is the round-trip cost | easy | 2-3 min |  |
| E179 | Trading at the mark does not change marked wealth | easy | 2-3 min |  |
| E180 | Triangular arbitrage as a negative log-cycle | easy | 3 min |  |
| E181 | Bid-ask bounce on a 32-outcome model | easy | 3 min |  |
| M348 | Market-maker PnL = spread capture + inventory mark-to-market | medium | 10-15 min |  |
| M349 | A market order consumes the book in price-time priority | medium | 15-20 min |  |
| M350 | The crossing tick maximises call-auction volume | medium | 15-20 min |  |
| M351 | Inventory-capped quoting keeps inventory bounded | medium | 10-15 min |  |
| M352 | No look-ahead: non-anticipating strategies and backtest PnL | medium | 15-20 min |  |
| M353 | Arbitrage cycles, -log weights and consistent prices | medium | 15-20 min |  |
| M354 | Optimal execution under linear impact: TWAP minimises cost | medium | 10-15 min |  |
| M355 | Glosten-Milgrom: the competitive ask breaks even | medium | 10-15 min |  |
| M356 | Kyle: the insider's best response to linear pricing | medium | 10-15 min |  |
| M357 | Avellaneda-Stoikov: reservation prices from the exponential ansatz | medium | 15-20 min |  |
| M358 | Optimal quote depth under exponential fill intensity | medium | 15-20 min |  |
| H205 | FIFO vs average-cost lots: same total PnL, different realized PnL | hard | 1-1.5 h |  |
| H206 | A limit order book never crosses | hard | 1.5-2 h |  |
| H207 | Call-auction uncross: maximal volume and a feasible allocation | hard | 1-1.5 h |  |
| H208 | Causal strategies earn nothing on a fair coin (and the discrete Ito isometry) | hard | 1.5-2 h |  |
| H209 | Roll's estimator: the full autocovariance structure | hard | 1-1.5 h |  |
| H210 | Glosten-Milgrom: the spread widens with informed trading, and prices learn from order flow | hard | 1.5-2 h |  |
| H211 | Kyle's one-period linear equilibrium | hard | 1-1.5 h |  |

#### E178 · Quotes in ticks: the spread is the round-trip cost

`quote_spread_round_trip` · easy · 2-3 min

- **Spec:** Spec: `structure Quote where bid : ℤ; ask : ℤ` (prices in ticks), `Quote.spread q := q.ask - q.bid`, and `roundTrip q (n : ℤ) : ℤ := n * q.bid - n * q.ask`, the cash change from buying n lots at the ask and then selling them at the bid. Prove (1) `roundTrip q n = -(n * q.spread)` and (2) `q.bid < q.ask → 0 < n → roundTrip q n < 0`: crossing the spread always loses money.
- **Constructs:** structure with ℤ fields, field projection, unfold, ring, mul_pos
- **Notes:** Introduces the topic's tick/lot convention and Quote. Easy, so no ban is needed.

#### E179 · Trading at the mark does not change marked wealth

`trade_at_mark_is_wealth_neutral` · easy · 2-3 min

- **Spec:** Spec: `structure Account where cash : ℚ; pos : ℤ`, `Account.trade a (qty : ℤ) (px : ℚ) := ⟨a.cash - qty * px, a.pos + qty⟩` (qty > 0 = buy), and `wealth a m := a.cash + a.pos * m` (mark-to-market at mark m : ℚ). Prove `wealth (a.trade q px) m = wealth a m + q * (m - px)`, and as a corollary `wealth (a.trade q m) m = wealth a m`.
- **Constructs:** structure over ℚ with an ℤ field, ↑ casts, push_cast, ring
- **Notes:** Introduces the sign convention and mark-to-market wealth used by the PnL medium and the FIFO hard. Trap: the ℤ→ℚ casts on pos and qty; push_cast before ring.

#### E180 · Triangular arbitrage as a negative log-cycle

`log_rates_triangle` · easy · 3 min

- **Spec:** For three positive exchange rates a b c : ℝ (around the cycle USD→EUR→JPY→USD), prove `1 < a * b * c ↔ -Real.log a + -Real.log b + -Real.log c < 0`: a round trip is profitable exactly when the cycle has negative weight in the -log(rate) graph.
- **Constructs:** Real.log_mul, Real.log_pos_iff, positivity side conditions
- **Notes:** Introduces the -log(rate) weight used in the cycle medium. Checked: rw [← Real.log_pos_iff, Real.log_mul, Real.log_mul] then linarith; bare simp does not close it.

#### E181 · Bid-ask bounce on a 32-outcome model

`roll_bounce_finite` · easy · 3 min

- **Spec:** Spec: Ω := (Bool × Bool × Bool) × (Bool × Bool), holding trade signs q₀ q₁ q₂ and efficient-price shocks u₁ u₂, with `sgn b := if b then 1 else -1 : ℝ`. Prices p₀ = (s/2) sgn q₀, p₁ = σ sgn u₁ + (s/2) sgn q₁, p₂ = σ sgn u₁ + σ sgn u₂ + (s/2) sgn q₂; dp₁ = p₁ - p₀, dp₂ = p₂ - p₁; `E f := (1/32) * ∑ ω, f ω` (all noncomputable). Prove E dp₁ = 0, E dp₂ = 0 and `E (fun ω => dp₁ ω * dp₂ ω) = -s^2/4`: the bounce alone makes consecutive price changes negatively correlated.
- **Constructs:** uniform expectation on an explicit Fintype, Fintype.sum_prod_type (with Fintype.sum_bool, a simp lemma), simp with the defs, ring
- **Notes:** Moved from medium: reviewer probe shows `simp [E, dp1, dp2, price, sgn, Fintype.sum_prod_type]; ring` closes every claim, so it is one construct. Without Fintype.sum_prod_type simp leaves the ∑ over the product unexpanded, which is the lesson. Warm-up for the general Roll hard, which also carries the variance, the lag ≥ 2 terms and the √ estimator.

#### M348 · Market-maker PnL = spread capture + inventory mark-to-market

`market_maker_pnl_decomposition` · medium · 10-15 min

- **Spec:** Spec (all ℤ ticks/lots): `structure Step where mid qty px : ℤ` (the mid moves to `mid`, then the MM trades signed `qty` at `px`), `structure St where cash inv mid : ℤ`, `apply s e := ⟨s.cash - e.qty*e.px, s.inv + e.qty, e.mid⟩`, `run s es := es.foldl apply s`, `wealth s := s.cash + s.inv*s.mid`, `spreadCapture : List Step → ℤ` with spreadCapture (e :: es) = e.qty*(e.mid - e.px) + spreadCapture es, and `inventoryPnl inv m : List Step → ℤ` with inventoryPnl inv m (e :: es) = inv*(e.mid - m) + inventoryPnl (inv + e.qty) e.mid es (both 0 on []). Prove `wealth (run s es) - wealth s = spreadCapture es + inventoryPnl s.inv s.mid es` for every s and es, and the corollary that if every fill is at the mid (∀ e ∈ es, e.px = e.mid) then the wealth change equals inventoryPnl alone.
- **Constructs:** List.foldl over a structure state, induction ... generalizing s, one-step identity lemma, linarith/ring
- **Notes:** Trap: the IH is about `run (apply s e) es`, so you need the one-step identity `wealth (apply s e) - wealth s = e.qty*(e.mid - e.px) + s.inv*(e.mid - s.mid)` and then linarith, not rw. Tier check (reviewer probe): `induction es generalizing s <;> simp_all [defs] <;> ring_nf` leaves goals open.

#### M349 · A market order consumes the book in price-time priority

`market_order_price_time_priority` · medium · 15-20 min

- **Spec:** Spec: `structure Resting where px : ℤ; id : ℕ; qty : ℕ` and an ask book `book : List Resting` in priority order. The frozen `fill : ℕ → List Resting → List (ℕ × ℤ × ℕ) × List Resting` is: fill 0 bk = ([], bk); fill n [] = ([], []); fill (n+1) (r :: rs) = if n+1 < r.qty then ([(r.id, r.px, n+1)], {r with qty := r.qty - (n+1)} :: rs) else let (f, rem) := fill (n+1 - r.qty) rs; ((r.id, r.px, r.qty) :: f, rem). Let depth bk := (bk.map Resting.qty).sum. Assuming ∀ r ∈ book, 0 < r.qty, prove: (1) the filled quantities sum to `min n (depth book)`; (2) `depth remaining + filled = depth book`; (3) time priority: `(fills.map (·.1)) <+: book.map Resting.id`; (4) price priority: if `book.Pairwise (·.px ≤ ·.px)` then every fill price is ≤ every remaining order's px.
- **Constructs:** structure records, recursion on List with a partial-fill case, List.IsPrefix (<+:), List.Pairwise, induction generalizing n
- **Notes:** Price and time priority both mean 'consume from the head of a correctly ordered list'; (3) and (4) make that explicit. Trap: ℕ subtraction in `n+1 - r.qty`; split on `n+1 < r.qty` with omega. Recursive frozen defs defeat automation, so no ban is needed. Four claims: at the top of the medium band.

#### M350 · The crossing tick maximises call-auction volume

`call_auction_crossing_price` · medium · 15-20 min

- **Spec:** Spec: `structure Order where limit : ℤ; qty : ℕ`. `demand bids p := ((bids.filter (fun o => decide (p ≤ o.limit))).map Order.qty).sum`, `supply asks p` the same with `o.limit ≤ p`, `exec bids asks p := min (demand bids p) (supply asks p)`. Prove `Antitone (demand bids)`, `Monotone (supply asks)`, and the crossing theorem: if `supply asks p ≤ demand bids p` and `demand bids (p+1) ≤ supply asks (p+1)`, then `∀ p', exec bids asks p' ≤ max (exec bids asks p) (exec bids asks (p+1))`.
- **Constructs:** List.filter/map/sum curves, induction with List.filter_cons and by_cases, Antitone/Monotone, case split p' ≤ p vs p+1 ≤ p'
- **Notes:** Executed volume is unimodal because demand falls and supply rises; the max sits where excess demand changes sign. The uncross hard builds the full algorithm on these curves. Checked: Antitone by induction + simp + omega compiles; `grind [demand]` fails. Reviewer verified the crossing theorem by hand (p' ≤ p: exec p' ≤ supply p' ≤ supply p = exec p; p' ≥ p+1: exec p' ≤ demand p' ≤ demand (p+1) = exec (p+1)).

#### M351 · Inventory-capped quoting keeps inventory bounded

`inventory_capped_quoting` · medium · 10-15 min

- **Spec:** Spec: limit Q : ℕ; `inductive Fill | buy (n : ℕ) | sell (n : ℕ)` (a counterparty hits the MM's bid / lifts its ask for n lots); posted sizes `bidSize Q q := ((Q:ℤ) - q).toNat` and `askSize Q q := ((Q:ℤ) + q).toNat` (skewed by inventory q : ℤ); `step Q q (.buy n) := q + min n (bidSize Q q)`, `step Q q (.sell n) := q - min n (askSize Q q)`; `run Q q evs := evs.foldl (step Q) q`. Prove (1) for every event list evs, `-Q ≤ q → q ≤ Q → -Q ≤ run Q q evs ∧ run Q q evs ≤ Q` (adversarial fills); (2) the bound is tight: `run Q 0 [.buy Q] = Q`; (3) the clipping is necessary: with the frozen unclipped step (q + n / q - n), `[.buy (Q+1)]` from 0 ends at Q+1 > Q; (4) inside the band the MM never stops quoting: `-Q ≤ q → q ≤ Q → bidSize Q q + askSize Q q = 2*Q`.
- **Constructs:** inductive event type, foldl trace, invariant by induction generalizing q, Int.toNat and min with omega, a concrete counterexample
- **Notes:** Since evs is arbitrary, (1) already covers every prefix of a trace (instantiate with evs.take k), so the draft's take-k formulation was dropped as redundant. Tier check (reviewer probe): `induction evs generalizing q <;> simp_all [run, step, bidSize, askSize] <;> omega` fails; the manual route (simp only [run, List.foldl_cons]; apply ih; cases e; omega) works.

#### M352 · No look-ahead: non-anticipating strategies and backtest PnL

`non_anticipating_strategies` · medium · 15-20 min

- **Spec:** Spec: event paths ω : ℕ → E; `NonAnticipating σ := ∀ ω ω' t, (∀ s ≤ t, ω s = ω' s) → σ ω t = σ ω' t` for σ : (ℕ → E) → ℕ → A. Prove (1) for [Inhabited E], `NonAnticipating σ ↔ ∃ f : (t : ℕ) → (Fin (t+1) → E) → A, ∀ ω t, σ ω t = f t (fun i => ω i)`; (2) with price : E → ℤ, a position strategy σ : (ℕ → E) → ℕ → ℤ and `pnl σ ω T := ∑ t ∈ Finset.range T, σ ω t * (price (ω (t+1)) - price (ω t))`, if σ is non-anticipating then `(∀ s ≤ T, ω s = ω' s) → pnl σ ω T = pnl σ ω' T`; (3) the peeking strategy `σ ω t := ω (t+1) - ω t` with E = ℤ is not NonAnticipating.
- **Constructs:** dependent prefix types Fin (t+1) → E, dite extension with default, funext/congr, Finset.sum_congr, an explicit counterexample
- **Notes:** Model choice: the property version is how backtest engines are audited; the type version is what the causal hard uses. Checked: (1) compiles with the extension `fun s => if hs : s ≤ t then p ⟨s, by omega⟩ else default`. For (3), the witness paths are ω = fun _ => 0 and ω' = Function.update ω 1 1 at t = 0.

#### M353 · Arbitrage cycles, -log weights and consistent prices

`arbitrage_cycles_log_weights` · medium · 15-20 min

- **Spec:** Spec: n currencies, rates r : Fin n → Fin n → ℝ with ∀ i j, 0 < r i j; `walkRate r i : List (Fin n) → ℝ` with walkRate r i [] = 1 and walkRate r i (j :: js) = r i j * walkRate r j js; `walkCost w i js` is the same recursion with + and w. Prove (1) for every closed walk, `1 < walkRate r i (js ++ [i]) ↔ walkCost (fun a b => -Real.log (r a b)) i (js ++ [i]) < 0`; (2) if there is a consistent price vector π (∀ a, 0 < π a, and ∀ a b, r a b * π b ≤ π a), then every closed walk has `walkRate r i (js ++ [i]) ≤ 1` (no arbitrage).
- **Constructs:** own recursive product/sum along a walk, induction generalizing the start vertex, Real.log_mul with positivity of walk products, telescoping inequality with the walk's last vertex
- **Notes:** Uses its own recursion so that Real.log_list_prod (which exists at the pin) does not apply directly. (1) is really `walkCost = -log walkRate` for any walk; the closed-walk form is the domain reading. For (2) the learner must state the generalised lemma `walkRate r i js * π (js.getLast?.getD i) ≤ π i`. The converse (no arbitrage ⇒ a consistent π exists) is left out, see open questions.

#### M354 · Optimal execution under linear impact: TWAP minimises cost

`linear_impact_twap` · medium · 10-15 min

- **Spec:** Spec over ℝ: a trader buys X shares in N slices v : ℕ → ℝ with `∑ t ∈ Finset.range N, v t = X`. Slice t executes at `p0 + g * (∑ s ∈ Finset.range t, v s) + e * v t` (permanent impact g ≥ 0 from earlier slices, temporary impact e), so `cost p0 g e v N := ∑ t ∈ Finset.range N, v t * (p0 + g * (∑ s ∈ Finset.range t, v s) + e * v t)`. Prove (1) `cost p0 g e v N = p0 * X' + g * (X'^2 - ∑ t ∈ range N, v t^2)/2 + e * ∑ t ∈ range N, v t^2` where X' = ∑ t ∈ range N, v t; (2) for 0 < N and g/2 < e, the TWAP schedule `fun _ => X / N` costs no more than any schedule with total X.
- **Constructs:** Finset.sum_range_succ induction for a double sum over s < t, Cauchy-Schwarz on a Finset (sq_sum_le_card_mul_sum_sq), ℕ→ℝ casts, field_simp, div_le_iff₀
- **Notes:** New (reviewer): optimal execution was missing from the topic. Risk-neutral Almgren-Chriss core: permanent impact costs the same for every schedule up to the -g/2·∑v² term, and the effective temporary cost (e - g/2)·∑v² is minimised by equal slices. Checked (probe r3.lean): both parts compile. Tier: `induction N <;> simp_all [cost, Finset.sum_range_succ] <;> ring` closes (1) by itself, so (1) is a stepping stone; (2) needs the Cauchy-Schwarz step and is not closed by automation.

#### M355 · Glosten-Milgrom: the competitive ask breaks even

`glosten_milgrom_break_even` · medium · 10-15 min

- **Spec:** Spec over ℝ: the asset value is VH with prior probability θ and VL otherwise (VL ≤ VH, 0 < θ < 1). A fraction μ ∈ [0,1] of traders is informed and buys iff the value is VH; uninformed traders buy with probability 1/2. `pBuyH := θ*(μ + (1-μ)/2)`, `pBuyL := (1-θ)*((1-μ)/2)`, `ask := (VH*pBuyH + VL*pBuyL)/(pBuyH + pBuyL)` (= E[V | buy]), `EV := θ*VH + (1-θ)*VL` (all noncomputable). Prove (1) zero expected profit on a buy: `pBuyH*(ask - VH) + pBuyL*(ask - VL) = 0`; (2) the uninformed pay for the informed: `(1-μ)/2 * (ask - EV) = μ*θ*(VH - ask)`; (3) `EV ≤ ask ∧ ask ≤ VH`.
- **Constructs:** noncomputable defs with division, positivity of the denominator via nlinarith, field_simp then ring, deriving (2) from (1) by linarith after unfolding
- **Notes:** (2) is the economic content: the market maker's gain from uninformed buyers exactly offsets its loss to informed ones. Checked (p14.lean): (1) by field_simp; ring after 0 < pBuyH + pBuyL; grind fails. Trap in (3): at μ = 1 the left side of (2) is 0, so EV ≤ ask needs ask = VH directly (or a different route). The spread hard adds the bid, the closed form, monotonicity in μ and learning.

#### M356 · Kyle: the insider's best response to linear pricing

`kyle_insider_best_response` · medium · 10-15 min

- **Spec:** Spec over ℝ: pricing rule p = p0 + lam*(x + u) with lam > 0, and noise u = ±σ with probability 1/2 each. `expProfit lam p0 σ v x := (1/2)*(x*(v - (p0 + lam*(x + σ)))) + (1/2)*(x*(v - (p0 + lam*(x - σ))))` (noncomputable) is the insider's expected profit from ordering x when the true value is v. Prove (1) `expProfit lam p0 σ v x = x*((v - p0) - lam*x)` (the noise averages out); (2) `∀ x, expProfit lam p0 σ v x ≤ expProfit lam p0 σ v ((v - p0)/(2*lam))`; (3) uniqueness: equality in (2) forces `x = (v - p0)/(2*lam)`.
- **Constructs:** averaging over an explicit 2-point noise, ring, completing the square with nlinarith [sq_nonneg (2*lam*x - (v - p0))], field_simp/le_div_iff₀
- **Notes:** `λ` is a reserved token at the pin (reviewer probe), so the impact coefficient is `lam`. Insider optimality is the first half of the Kyle equilibrium in the Kyle hard. Checked (reviewer probe r3.lean): after unfold, bare nlinarith and grind fail on (2). For (3), use equality in the square: (2*lam*x - a)^2 = 0.

#### M357 · Avellaneda-Stoikov: reservation prices from the exponential ansatz

`avellaneda_stoikov_reservation_price` · medium · 15-20 min

- **Spec:** Spec over ℝ (γ > 0 risk aversion, σ volatility, τ = T - t ≥ 0, q : ℤ inventory): the frozen-inventory ansatz `u x s q := -Real.exp (-γ*(x + q*s)) * Real.exp (γ^2*q^2*σ^2*τ/2)`. Prove (1) bid indifference: `u (x - r) s (q+1) = u x s q ↔ r = s - (1 + 2*q)*γ*σ^2*τ/2`; (2) ask indifference: `u (x + r) s (q-1) = u x s q ↔ r = s + (1 - 2*q)*γ*σ^2*τ/2`; (3) with r_b, r_a the values from (1)-(2), the reservation price (r_a + r_b)/2 equals `s - q*γ*σ^2*τ`, and r_a - r_b = γ*σ^2*τ.
- **Constructs:** Real.exp_add, Real.exp_eq_exp, neg_inj, push_cast of ℤ inventory, linear_combination, cancelling γ via mul_eq_zero
- **Notes:** This checks what the stated ansatz implies, not HJB optimality. Reviewer re-derived the closed forms by hand. Checked: `simp only [neg_mul, neg_inj, ← Real.exp_add, Real.exp_eq_exp]; push_cast` then linear_combination. Trap: plain `rw [neg_mul]` rewrites the inner `-γ * _` first and the pattern fails. Tier check: grind fails; unfold; simp leaves the goal.

#### M358 · Optimal quote depth under exponential fill intensity

`optimal_quote_depth` · medium · 15-20 min

- **Spec:** Spec over ℝ: a quote at depth δ from the mid fills with intensity A*exp(-k*δ), so the expected spread revenue rate is `rev A k δ := A * Real.exp (-(k*δ)) * δ`. For 0 ≤ A and 0 < k prove (1) `∀ δ, rev A k δ ≤ rev A k (1/k)`; (2) `rev A k (1/k) = A * Real.exp (-1) / k`; (3) strictness: `0 < A → δ ≠ 1/k → rev A k δ < rev A k (1/k)`.
- **Constructs:** Real.add_one_le_exp at k*δ - 1, Real.add_one_lt_exp for strictness, exp_add with exp(x)*exp(-x) = 1, mul_le_mul_of_nonneg_left/right, div_le_iff₀
- **Notes:** The risk-neutral core of Avellaneda-Stoikov's optimal spread (δ* = 1/k, the γ → 0 limit of (1/γ)ln(1+γ/k)). Checked (p6.lean, re-run by reviewer): (1) via kδ ≤ exp(kδ-1) = e⁻¹·exp(kδ), then multiply by exp(-kδ). nlinarith fails even with the two exp hints, so the manual chain is the lesson. For (3), δ ≠ 1/k gives k*δ - 1 ≠ 0 (Real.add_one_lt_exp takes that hypothesis).

#### H205 · FIFO vs average-cost lots: same total PnL, different realized PnL

`fifo_vs_average_cost` · hard · 1-1.5 h

- **Spec:** Spec: long-only trading, `inductive Trade | buy (n : ℕ) (px : ℤ) | sell (n : ℕ) (px : ℤ)`, where every sell is clipped to the processor's current position. FIFO state {lots : List (ℕ × ℤ), realized : ℤ, cash : ℤ}: a buy appends (n, px) at the tail, a sell consumes lots from the head (partial lots allowed) and realizes Σ q*(px - p) over the consumed pieces. Average-cost state {pos : ℕ, avg : ℚ, realized : ℚ, cash : ℤ}: a buy sets avg := (pos*avg + n*px)/(pos + n), a sell of k realizes k*(px - avg). Both are frozen foldl processors started from zero. Prove for every trade list and mark m : ℤ: (1) the FIFO total lot qty equals the average-cost pos, and the two cash fields agree; (2) `fifo.realized + Σ lots q*(m - p) = cash + pos*m`; (3) `avg.realized + pos*(m - avg) = cash + pos*m` (in ℚ); hence (4) total PnL agrees; and (5) realized PnL differs: on `[buy 1 10, buy 1 20, sell 1 30]` FIFO realizes 20 and average cost realizes 15.
- **Constructs:** FIFO queue recursion with partial lots, invariants through foldl, ℤ→ℚ casts, field_simp when pos + n ≠ 0, the pos + n = 0 case, norm_num/decide witness
- **Milestones:**
  1. consume lemma: removing k ≤ total lots from the queue head returns removed qty = k, and removedCost + remainingCost = originalCost (Σ q*p)
  2. FIFO invariant: cash + Σ lots q*p = fifo.realized, by induction on the trades generalizing the state
  3. average-cost invariant: (avg*pos : ℚ) + cash = avg.realized, with the pos + n = 0 buy case handled separately
  4. the witness: evaluate both processors on [buy 1 10, buy 1 20, sell 1 30] with norm_num/decide
- **Notes:** Solution path: prove the cost-basis invariants (milestones 2-3); unrealized = pos*m - costBasis gives (2)/(3) by ring; (1) comes from the consume lemma's qty part, which makes both processors clip identically and so keeps the cash fields equal. Long-only with clipped sells avoids short lots. Use a plain List, not Std.Queue. Reviewer clarified the draft's 'common cash' into explicit per-processor cash fields plus the agreement claim in (1).

#### H206 · A limit order book never crosses

`limit_order_book_never_crosses` · hard · 1.5-2 h

- **Spec:** Spec: `structure Level where px : ℤ; qty : ℕ`, `structure Book where bids asks : List Level`. `Inv b` := bids Pairwise (·.px > ·.px) ∧ asks Pairwise (·.px < ·.px) ∧ every qty > 0 ∧ ∀ x ∈ bids, ∀ y ∈ asks, x.px < y.px (not crossed). Frozen operations: `limitBuy px n b : List (ℤ × ℕ) × Book` matches asks with price ≤ px from the head (partial fills, returning (price, qty) fills) and rests any leftover as a bid level at px (merging into an existing level at px); `mirror` swaps sides and negates prices; `limitSell px n b` := mirror the book, run limitBuy (-px) n, negate the fill prices and mirror back; `cancelBid px n` reduces the bid level at px by n and drops it at zero; `cancelAsk px n := mirror ∘ cancelBid (-px) n ∘ mirror`. Prove (1) `Inv b → Inv (op b)` for all four operations; (2) every book reachable from the empty book (foldl over any op list) satisfies Inv; (3) no trade-through: every fill price of `limitBuy px n` is ≤ px and every fill price of `limitSell px n` is ≥ px; (4) conservation: filled qty + rested qty = n for limitBuy.
- **Constructs:** List.Pairwise invariants, recursive matching and sorted insertion with merge, mirror involution and List.pairwise_map, invariant preservation over foldl
- **Milestones:**
  1. matchAsks lemma: the remaining asks are the old asks minus a prefix, possibly with a reduced head; they stay sorted and positive, and either the leftover is 0 or every remaining ask has px > limit
  2. insertBid lemma: inserting ⟨px, k⟩ with k > 0 into strictly descending positive bids keeps them strictly descending and positive, and every price in the result is px or an old bid price
  3. not-crossed after limitBuy: case leftover = 0 (bids unchanged, asks only shrink) and case leftover > 0 (px < every remaining ask)
  4. mirror lemmas: mirror (mirror b) = b and Inv (mirror b) ↔ Inv b, so limitSell and cancelAsk inherit (1) from limitBuy and cancelBid
  5. cancelBid lemma: reducing or removing one level keeps the bids a sublist-with-reduced-entry of the old bids, so Inv is preserved
- **Notes:** Solution path: milestones in order; (1) for limitBuy combines matchAsks + insertBid + the crossing case split, the sell side and cancelAsk follow by mirroring, and (2) is a foldl induction. Reviewer changes: cancelAsk is now also defined by mirroring (halves the cancel work and keeps the problem under 2 h), limitBuy returns its fills explicitly so (3) and (4) are statable, and the sell-side no-trade-through claim was added. Aggregated levels only: time priority is taught in the market-order medium.

#### H207 · Call-auction uncross: maximal volume and a feasible allocation

`call_auction_uncross` · hard · 1-1.5 h

- **Spec:** Spec: Orders, demand, supply and exec as in the crossing-price medium, and lo ≤ hi : ℤ with every order limit in [lo, hi]. The frozen `uncross lo hi` scans ticks lo..hi (recursion on (hi - lo).toNat) and replaces its current best tick only on a strictly larger exec, so it keeps the lowest tick of maximal exec. `allocate V os` greedily fills orders in list order up to V (each fill min of its qty and what is left), and is applied to the eligible bids (limit ≥ p*) and the eligible asks (limit ≤ p*), where p* := uncross lo hi. Prove (1) `lo ≤ p* ∧ p* ≤ hi`; (2) `∀ p : ℤ, exec p ≤ exec p*` (including p outside [lo, hi]); (3) lowest-price tie-break: `∀ p, lo ≤ p → p < p* → exec p < exec p*`; (4) with V := exec p*, the bid allocation and the ask allocation each sum to exactly V, no fill exceeds its order's qty, and every filled bid has limit ≥ p* and every filled ask has limit ≤ p*.
- **Constructs:** argmax scan by recursion with its invariant, out-of-range curve lemmas (demand = 0 above hi, supply = 0 below lo), greedy allocation with min, sums over filtered lists
- **Milestones:**
  1. scan lemma: for every k, the scan over lo..lo+k returns a tick t in range with exec t ≥ exec at every tick in range and exec t > exec at every earlier tick in range
  2. outside lemma: p > hi → demand bids p = 0 and p < lo → supply asks p = 0, so exec p = 0
  3. greedy lemma: V ≤ total qty of os → the allocations sum to V and each is ≤ its order's qty
  4. assembly: V ≤ demand p* and V ≤ supply p*, which give the eligibility and volume claims
- **Notes:** Builds on the crossing-price medium's curves but uses a scan, not the crossing theorem. Solution path: the scan invariant by induction on k (it yields (1)-(3) at once), the outside lemma by filter-empty, then the greedy lemma by list induction. Reviewer added (3) so the frozen tie-break is part of what is proved. Imbalance-minimising tie-breaks are not modelled.

#### H208 · Causal strategies earn nothing on a fair coin (and the discrete Ito isometry)

`causal_strategies_no_free_lunch` · hard · 1.5-2 h

- **Spec:** Spec: paths ω : Fin n → Bool, all 2^n counted equally (plain sums ∑ ω); price increments `X ω t := if ω t then 1 else -1 : ℤ`; prefix `pre ω t : Fin t → Bool := fun i => ω ⟨i, _⟩`. A causal strategy is `pos : (t : Fin n) → (Fin t → Bool) → ℤ`, so non-anticipation is in the type, and `pnl pos ω := ∑ t, pos t (pre ω t) * X ω t`. Prove (1) `∑ ω, pnl pos ω = 0`; (2) the discrete Ito isometry `∑ ω, (pnl pos ω)^2 = ∑ ω, ∑ t, (pos t (pre ω t))^2`; (3) look-ahead wins: the peeking position X ω t (not causal) earns exactly n on every path, so `∑ ω, ∑ t, X ω t * X ω t = n * 2^n`.
- **Constructs:** dependent prefix types, Function.update flip involution, Finset.sum_involution, Finset.sum_comm, Finset.sum_mul_sum expansion of a square, cross-term cancellation for s < t
- **Milestones:**
  1. flip lemmas: with flip t ω := Function.update ω t (!ω t), pre (flip t ω) s = pre ω s for s ≤ t, X (flip t ω) t = -X ω t, and X (flip t ω) s = X ω s for s ≠ t
  2. one-step zero: ∑ ω, g (pre ω t) * X ω t = 0 for any g, via Finset.sum_involution
  3. cross terms: for s < t, ∑ ω, pos s (pre ω s) * X ω s * pos t (pre ω t) * X ω t = 0 (flip at t)
  4. assembly: expand (∑ t, a t)^2 = ∑ s, ∑ t, a s * a t, keep the diagonal (X^2 = 1) and kill the off-diagonal terms with the cross-term lemma and its symmetric copy
- **Notes:** Checked (p8.lean re-run by reviewer): (1) compiles via flip + Finset.sum_involution + Finset.sum_comm; (3) via X*X = 1 per term. Solution path: (1) about 30 min, (2) reuses the flip lemmas for the off-diagonal terms and needs the s < t / s = t / s > t split, so the estimate was raised to 1.5-2 h. Not a duplicate of H060 (random-walk martingales via condExp on a measure space): this is the finite, combinatorial martingale-transform argument with type-level causality. Uses the type-level causality of the non-anticipation medium.

#### H209 · Roll's estimator: the full autocovariance structure

`roll_estimator_autocovariance` · hard · 1-1.5 h

- **Spec:** Spec (Mathlib probability): (Ω, μ) with IsProbabilityMeasure μ; families q u : ℕ → Ω → ℝ (trade signs, efficient-price shocks) with MemLp (q i) 2 μ, MemLp (u i) 2 μ, Var[q i; μ] = 1 and Var[u i; μ] = σ^2, and independence hypotheses ∀ i j, q i ⟂ᵢ[μ] u j; ∀ i ≠ j, q i ⟂ᵢ[μ] q j; ∀ i ≠ j, u i ⟂ᵢ[μ] u j. Price change `dp t := u (t+1) + (s/2) • (q (t+1) - q t)` (Pi form). Prove for all t: (1) `cov[dp t, dp (t+1); μ] = -s^2/4`; (2) `∀ k ≥ 2, cov[dp t, dp (t+k); μ] = 0`; (3) `Var[dp t; μ] = σ^2 + s^2/2`; (4) `0 ≤ s → s = 2 * Real.sqrt (-cov[dp t, dp (t+1); μ])`; (5) the lag-1 autocorrelation `cov[dp t, dp (t+1); μ] / Var[dp t; μ]` lies in [-1/2, 0].
- **Constructs:** covariance_add_left/right, covariance_sub_left/right, covariance_smul_left/right, IndepFun.covariance_eq_zero, covariance_self, MemLp closure (add, sub, const_smul), Real.sqrt, div bounds
- **Milestones:**
  1. memLp_dp : ∀ t, MemLp (dp t) 2 μ
  2. expansion lemma: cov[dp i, dp j] as the 9-term bilinear expansion in cov[q _, q _], cov[q _, u _], cov[u _, u _]
  3. index lemma: cov[q i, q j] = if i = j then 1 else 0, cov[u i, u j] = if i = j then σ^2 else 0 (covariance_self and the independence hypotheses), and cov[q i, u j] = 0
  4. assembly of (1)-(3) by index arithmetic, then (4) and (5) from them
- **Notes:** General version of the finite Roll easy. Checked (p7.lean re-run by reviewer): the lag-1 case for one fixed instance compiles by one rw chain plus ring. The general version adds the index bookkeeping, the k ≥ 2 case, the variance (via covariance_self on dp, not the deprecated variance_mul), the estimator and the autocorrelation. In (5) the case σ = s = 0 gives 0/0 = 0, inside the interval. Trap: Pi-form `(s/2) • (f - g)` versus fun-form; keep the spec in Pi form so the covariance lemmas match.

#### H210 · Glosten-Milgrom: the spread widens with informed trading, and prices learn from order flow

`glosten_milgrom_spread_and_learning` · hard · 1.5-2 h

- **Spec:** Spec as in the break-even medium, plus `bid := (VH*pSellH + VL*pSellL)/(pSellH + pSellL)` (= E[V | sell]) with pSellH := θ*((1-μ)/2), pSellL := (1-θ)*(μ + (1-μ)/2), and `spread θ μ := ask - bid`, with 0 < θ < 1 and VL < VH. Prove (1) closed form: for μ ∈ [0,1], `spread = (VH - VL) * (4*θ*(1-θ)*μ) / (1 - μ^2*(2*θ-1)^2)`; (2) bid ≤ EV ≤ ask; (3) `StrictMonoOn (fun μ => spread θ μ) (Set.Icc 0 1)` and (for μ ∈ [0,1]) spread = 0 ↔ μ = 0; (4) learning: with the frozen Bayes updates `postBuy μ θ := θ*(1+μ)/(θ*(1+μ) + (1-θ)*(1-μ))` and `postSell μ θ := θ*(1-μ)/(θ*(1-μ) + (1-θ)*(1+μ))` folded over a trade list ts : List Bool, for 0 ≤ μ < 1 the posterior odds equal `θ/(1-θ) * ((1+μ)/(1-μ)) ^ (#buys - #sells : ℤ)`, so beliefs depend only on net order flow.
- **Constructs:** field_simp/ring for the closed forms, positivity of 1 - μ²c² from |2θ-1| < 1, strict monotonicity via a cross-multiplied nlinarith, zpow_add₀ for odds composition, list induction with a 0 < θ < 1 invariant
- **Milestones:**
  1. denominators: 0 < 1 + μ*(2θ-1), 0 < 1 - μ*(2θ-1) and 0 < 1 - μ^2*(2θ-1)^2 for θ ∈ (0,1), μ ∈ [0,1]
  2. closed forms: ask = VL + (VH - VL)*θ(1+μ)/(1 + μ(2θ-1)) and bid = VL + (VH - VL)*θ(1-μ)/(1 - μ(2θ-1))
  3. monotonicity: for 0 ≤ μ < μ' ≤ 1 and c² < 1, μ*(1 - c²μ'²) < μ'*(1 - c²μ²)
  4. odds step: postBuy keeps θ in (0,1) and multiplies the odds by (1+μ)/(1-μ); postSell multiplies them by (1-μ)/(1+μ); then induction on ts with zpow_add₀
- **Notes:** Reviewer re-derived the closed form by hand (numerator (1+μ)(1-μc) - (1-μ)(1+μc) = 4μ(1-θ) with c = 2θ-1). Solution path: milestone 1 unlocks all field_simp calls, (3) follows from milestone 3 with the positive constant (VH - VL)*4θ(1-θ), and (4) is a list induction over odds. μ = 1 (fully revealing) is excluded only in (4). Four substantial parts, so the estimate was raised to 1.5-2 h.

#### H211 · Kyle's one-period linear equilibrium

`kyle_linear_equilibrium` · hard · 1-1.5 h

- **Spec:** Spec over ℝ: prior variance S0 > 0 of the value v, noise standard deviation σu > 0, insider order x = β*(v - p0), price p0 + lam*(x + u). The insider's expected profit given v is frozen as `profit lam a x := x*(a - lam*x)` with a = v - p0 (E[u] = 0 folded in). Market-maker efficiency is frozen as the named Gaussian projection `mmEff β lam : Prop := lam = β*S0/(β^2*S0 + σu^2)`. `IsEq β lam := 0 < lam ∧ (∀ a x, profit lam a x ≤ profit lam a (β*a)) ∧ mmEff β lam`. Prove (1) `IsEq β lam ↔ β = σu / Real.sqrt S0 ∧ lam = Real.sqrt S0 / (2*σu)`; (2) at equilibrium the ex-ante insider profit `β*S0 - lam*β^2*S0 = σu*Real.sqrt S0/2`; (3) price informativeness: the posterior variance `S0 - lam*β*S0 = S0/2`; (4) the equilibrium lam = √S0/(2σu) is strictly increasing in S0 and strictly decreasing in σu (StrictMonoOn on (0, ∞)).
- **Constructs:** instantiating a ∀-optimality hypothesis at chosen points, uniqueness of the maximiser, field_simp at a fixed-point equation, Real.sqrt_eq_iff_mul_self_eq / Real.sq_sqrt, StrictMonoOn via Real.sqrt_lt_sqrt
- **Milestones:**
  1. best response forces β = 1/(2*lam): take a = 1 and compare at x = 1/(2*lam), using the uniqueness argument of the best-response medium
  2. fixed point: 0 < lam and lam = (1/(2*lam))*S0/((1/(2*lam))^2*S0 + σu^2) imply 4*lam^2*σu^2 = S0
  3. identification: 0 < lam and 4*lam^2*σu^2 = S0 imply lam = √S0/(2σu), and then β = σu/√S0
  4. converse: the closed-form pair satisfies optimality (completing the square) and mmEff
- **Notes:** Names: `lam`, not `λ` (reserved token, reviewer probe), and S0, not Σ0 (`Σ` is reserved). Checked (p14.lean re-run by reviewer): the fixed-point to closed-form step compiles with field_simp at h; nlinarith; Real.sqrt_eq_iff_mul_self_eq. Solution path: milestones 1-3 give →, milestone 4 gives ←, and (2)-(4) are algebra after rewriting (√S0)² = S0. The Gaussian projection theorem is frozen, not proved.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| ProbabilityTheory.covariance bilinearity (re-verified) | yes | #check: covariance_add_left : MemLp X 2 μ → MemLp Y 2 μ → MemLp Z 2 μ → cov[X + Y, Z; μ] = cov[X, Z; μ] + cov[Y, Z; μ] ([IsFiniteMeasure μ]); covariance_sub_right same shape; covariance_smul_left (c : ℝ) : cov[c • X, Y; μ] = c * cov[X, Y; μ] (no MemLp needed) |
| independence kills covariance; covariance_self (re-verified) | yes | #check IndepFun.covariance_eq_zero : X ⟂ᵢ[μ] Y → MemLp X 2 μ → MemLp Y 2 μ → cov[X, Y; μ] = 0; covariance_self : AEMeasurable X μ → cov[X, X; μ] = Var[X; μ] |
| Roll lag-1 covariance via Mathlib API (general Roll hard feasibility) | yes | draft probe p7.lean re-run by reviewer: compiles with no errors (cov[u1 + (s/2) • (q1 - q0), u2 + (s/2) • (q2 - q1); μ] = -(s^2/4) by a rw chain + 8 IndepFun.covariance_eq_zero + covariance_self, then ring) |
| variance lemmas | yes | #check variance_add : MemLp X 2 μ → MemLp Y 2 μ → Var[X + Y; μ] = Var[X; μ] + 2 * cov[X, Y; μ] + Var[Y; μ] (re-verified); variance_const_mul OK; variance_mul is deprecated, do not use it in cards |
| MemLp closure for dp t | yes | #check MemLp.add : MemLp f p μ → MemLp g p μ → MemLp (f + g) p μ; MemLp.sub; MemLp.const_smul : MemLp f p μ → ∀ c, MemLp (c • f) p μ |
| finite uniform Roll model: TIER FINDING | yes | Reviewer probe r2.lean: `simp [E, dp1, dp2, price, sgn, Fintype.sum_prod_type]; ring` CLOSES E (dp1*dp2) = -s^2/4 and E (dp1^2) = σ^2 + s^2/2 (Fintype.sum_bool is simp). Without Fintype.sum_prod_type, `simp [defs]` stops at an unexpanded ∑ x over the product. So the finite Roll model is one construct = easy tier, not medium |
| Fintype/Finset sum API | yes | #check Fintype.sum_bool (f : Bool → α) : ∑ b, f b = f true + f false; Fintype.sum_prod_type : ∑ x, f x = ∑ x, ∑ y, f (x, y); Finset.sum_range_succ; Finset.sum_involution (g : (a : ι) → a ∈ s → ι) with the 4 side conditions (re-verified); Finset.sum_comm, Finset.sum_mul_sum, Finset.sum_congr OK |
| causal strategies earn zero under fair coin (causal hard feasibility) | yes | draft probe p8.lean re-run by reviewer: compiles (pos : (t : Fin n) → (Fin t → Bool) → ℤ, pre ω t := fun i => ω ⟨i, by omega⟩, flip := Function.update ω t (!ω t); one_step via Finset.sum_involution, no_free_lunch via Finset.sum_comm; lookahead ∑ t, X*X = n) |
| Function.update lemmas | yes | #check Function.update_self (a v f) : Function.update f a v a = v; Function.update_of_ne : a ≠ a' → Function.update f a' v a = f a (re-verified) |
| Real.log API | yes | #check Real.log_pos_iff : 0 ≤ x → (0 < Real.log x ↔ 1 < x); Real.log_mul; Real.log_list_prod : (∀ x ∈ l, x ≠ 0) → Real.log l.prod = (l.map Real.log).sum (re-verified: it exists, so the cycle medium must use its own recursive walkRate) |
| 3-rate log arbitrage (log-triangle easy) | yes | p14.lean: rw [← Real.log_pos_iff (by positivity), Real.log_mul (by positivity) hc.ne', Real.log_mul ha.ne' hb.ne']; constructor <;> intro h <;> linarith compiles; bare `simp` fails |
| Real.exp API | yes | #check Real.exp_eq_exp : Real.exp x = Real.exp y ↔ x = y; Real.add_one_le_exp (x) : x + 1 ≤ Real.exp x; Real.add_one_lt_exp : x ≠ 0 → x + 1 < Real.exp x (re-verified; note add_one_lt_exp takes x implicitly); exp_add, exp_neg, exp_pos OK |
| Avellaneda-Stoikov indifference (AS medium feasibility) | yes | draft: simp only [neg_mul, neg_inj, ← Real.exp_add, Real.exp_eq_exp]; push_cast; linear_combination + mul_eq_zero. Trap: rw [neg_mul] hits the inner -γ * _ first. Reviewer re-derived the closed forms by hand: r_b = s - (1+2q)γσ²τ/2, r_a = s + (1-2q)γσ²τ/2, mean = s - qγσ²τ, r_a - r_b = γσ²τ |
| optimal quote depth (depth medium feasibility) | yes | draft probe p6.lean re-run by reviewer: compiles with no errors (chain via Real.add_one_le_exp (k*δ-1), exp_add, mul_le_mul_of_nonneg_left/right, div_le_iff₀) |
| Real.sqrt API and Kyle fixed point (Kyle hard feasibility) | yes | p14.lean re-run by reviewer: theorem kyle (lam = (1/(2*lam))*S0/((1/(2*lam))^2*S0 + σ^2) → lam = √S0/(2*σ)) compiles via field_simp at h; nlinarith; Real.sqrt_eq_iff_mul_self_eq hS.le _; the only errors in the file are the intended grind/simp tier checks. #check Real.sqrt_eq_iff_mul_self_eq : 0 ≤ x → 0 ≤ y → (√x = y ↔ x = y * y) |
| `λ` is not an identifier | **no** | reviewer probe r2.lean: `example (λ : ℝ) : λ = λ := rfl` gives error: unexpected token 'λ'; expected '_' or identifier. The draft's Kyle statements used λ as a variable; renamed to lam |
| Kyle best response tier (Kyle medium) | yes | reviewer probe r3.lean: after `unfold expProfit`, both bare `nlinarith` (linarith failed) and `grind` fail on ∀-optimality at (v - p0)/(2*lam); the def needs `noncomputable` (it divides over ℝ) |
| Glosten-Milgrom break-even (GM medium) | yes | p14.lean: theorem breakeven via positivity of the denominator by nlinarith, unfold ask; field_simp; ring compiles; theorem split (uninformed gain = informed loss) by linarith compiles; unfold + grind fails |
| linear-impact execution cost and TWAP optimality (new TWAP medium) | yes | reviewer probe r3.lean: cost identity by induction N + simp only [cost, Finset.sum_range_succ] + rw [ih]; ring compiles; twap_opt (g/2 < e, ∑ v = X → cost (fun _ => X/N) ≤ cost v) compiles via sq_sum_le_card_mul_sum_sq, Finset.card_range, field_simp, div_le_iff₀, nlinarith. #check sq_sum_le_card_mul_sum_sq : (∑ i ∈ s, f i) ^ 2 ≤ ↑s.card * ∑ i ∈ s, f i ^ 2. Tier: `induction N <;> simp_all [cost, Finset.sum_range_succ] <;> ring` closes the identity alone (so the identity is only a step), the optimality claim is not closed by automation |
| inner_mul_le_norm_mul_norm | **no** | Unknown identifier at the pin (root name). Not needed: use sq_sum_le_card_mul_sum_sq for Cauchy-Schwarz on Finset sums |
| List API for books and traces | yes | List.Pairwise, List.pairwise_cons, List.IsPrefix (<+:) #check OK; List.sum_take_add_sum_drop : (List.take i L).sum + (List.drop i L).sum = L.sum (re-verified). List.Sorted: reviewer probe r1.lean gives `Unknown constant List.Sorted`, so use List.Pairwise |
| inventory cap invariant (inventory medium) | yes | reviewer probe r4.lean: `induction evs generalizing q <;> simp_all [run, step, bidSize, askSize] <;> omega` FAILS (omega could not prove the goal); the manual proof induction evs generalizing q; simp only [run, List.foldl_cons]; apply ih <;> cases e <;> simp only [step, bidSize, askSize] <;> omega compiles |
| MM PnL decomposition (PnL medium) | yes | reviewer probe r4.lean: `induction es generalizing s <;> simp_all [run1, apply, wealth, spreadCapture, inventoryPnl] <;> ring_nf` leaves goals unsolved, so the one-liner fails (honest medium). The draft's earlier probe shows the manual route (one-step identity + linarith) works |
| non-anticipating factorisation (non-anticipation medium) | yes | draft probe p12.lean: NonAnticipating σ ↔ ∃ f : (t : ℕ) → (Fin (t+1) → E) → A, ... proved with [Inhabited E] and the dite extension; not re-run by reviewer (low risk) |
| call-auction demand curve antitone (crossing medium / uncross hard) | yes | draft probe: Antitone (demand bids) by induction + List.filter_cons + by_cases + omega; grind [demand] fails. Reviewer checked the crossing theorem by hand: p' ≤ p ⇒ exec p' ≤ supply p' ≤ supply p = exec p; p' ≥ p+1 ⇒ exec p' ≤ demand p' ≤ demand (p+1) = exec (p+1) |
| argmax helpers | yes | #check Finset.exists_max_image : s.Nonempty → ∃ x ∈ s, ∀ x' ∈ s, f x' ≤ f x (re-verified). Finset.argmax does not exist; the uncross hard uses its own scan |
| monotonicity and zpow | yes | #check zpow_add₀ : a ≠ 0 → ∀ (m n : ℤ), a ^ (m + n) = a ^ m * a ^ n (re-verified); Monotone, Antitone, StrictMonoOn OK; div_le_iff₀ / le_div_iff₀ : 0 < c → ... (re-verified) |
| casts / ℚ | yes | Rat.cast_le, Int.toNat_of_nonneg OK; norm_num closes ℚ literal goals; decide works on List ℕ prefixes (draft) |

**Open questions for the topic pilot:**

- ETF creation/redemption band is still out. As a medium it would be the futures band again with a basket NAV (∑ w i * p i), integer creation units and creation/redemption fees: (∀ AP action, profit ≤ 0) ↔ NAV - f_r ≤ N*P ≤ NAV + f_c. Add it only if a basket/Finset-sum flavour is wanted, at the cost of near-duplication with the futures band.
- Converse of the cycle theorem (no arbitrage on every closed walk ⇒ a consistent price vector exists, for general n) is omitted. The natural proof needs cycle removal by pigeonhole and a max over walks of length < n, likely more than 2 h for the target learner. A 3-currency explicit-construction version is possible but mostly case bashing.
- The order-book hard uses aggregated levels; time priority is only taught in the market-order medium. Merging FIFO queues into the hard would push it past 2 h.
- Avellaneda-Stoikov: should a medium also check that the ansatz u solves the backward equation ∂_t u + σ²/2 ∂_ss u = 0 (HasDerivAt computations)? It is real domain content but overlaps topic 07's derivative drills.
- Lot accounting is long-only with clipped sells. Short lots (a negative FIFO queue) would double the case analysis. Decide whether a short-capable version is worth a separate problem.
- Risk-averse Almgren-Chriss (mean-variance execution with sinh schedules) is out of scope; the TWAP medium is its risk-neutral core. Decide whether a discrete risk-averse 2-slice version is wanted as a further medium.
- Topic number 24 assumes topics 11-23 exist or are planned between 10 and 24. The ID ranges depend on how topics 11-23 are numbered, and tools/lean_renumber.py places them. With this revision the topic adds 4 easy warm-ups (not 3), so the easy block shifts by one.

<details><summary>Reviewer's changes to the draft</summary>

- Retiered roll_bounce_finite from medium to easy. My probe shows `simp [E, dp1, dp2, price, sgn, Fintype.sum_prod_type]; ring` closes the lag-1 covariance and the variance in one line, so it is one construct. I trimmed it to the means and the lag-1 product. The √ estimator stays in the general Roll hard, which already proves it.
- Added the medium linear_impact_twap (optimal execution under permanent plus temporary linear impact; TWAP is optimal when g/2 < e). Optimal execution was missing from the topic. It teaches Cauchy-Schwarz on Finset sums (sq_sum_le_card_mul_sum_sq), which no other entry uses. Both parts compiled in my probe r3.lean. Automation closes the cost identity alone, but not the optimality claim.
- Renamed λ to lam in the Kyle medium and the Kyle hard. `λ` is a reserved token at the pin: my probe errors with 'unexpected token λ; expected identifier'. I added a modeling rule about reserved tokens (λ, Σ) and noncomputable defs over ℝ.
- inventory_capped_quoting: dropped the redundant 'for every prefix evs.take k' wording, since evs is already arbitrary. I spelled out the frozen step and the unclipped counterexample step. My probe confirmed the induction/simp_all/omega one-liner fails and the manual proof works.
- market_order_price_time_priority: I wrote out the frozen fill equations so the spec can be written as given.
- limit_order_book_never_crosses: limitBuy now returns its fills, so the no-trade-through and conservation claims (3)-(4) can be stated. I added the sell-side no-trade-through claim, and cancelAsk is now defined by mirroring cancelBid so the problem stays within 2 h. I also adjusted the milestones to match.
- call_auction_uncross: added claim (3), the lowest-price tie-break, so the frozen tie-break rule is proved as well. I folded it into the scan-lemma milestone.
- fifo_vs_average_cost: replaced the vague 'common cash' with explicit cash fields in each processor, plus the claim that the two cash fields agree. I fixed the re-averaging edge case to pos + n = 0 and checked the average-cost invariant by hand.
- glosten_milgrom_break_even: (3) now also states ask ≤ VH, and I noted the μ = 1 trap. glosten_milgrom_spread_and_learning: wrote the bid and the Bayes updates out explicitly, checked the closed-form spread by hand, and raised the estimate to 1.5-2 h because it has four substantial parts.
- causal_strategies_no_free_lunch: raised the estimate to 1.5-2 h because the isometry needs an s < t / s = t / s > t split. I recorded why it does not duplicate H060, the measure-theoretic random-walk martingale problem.
- futures_basis_band: checked both directions of the band theorem by hand, including the x+y > 0 case that forces K < 0. I set the estimate to 20 min.
- Re-verified features_checked by recompiling the draft's probes p6, p7, p8 and p14 (no errors apart from the intended tier-check failures), and by #check-ing the covariance, MemLp, sum, log, exp and sqrt names. I confirmed List.Sorted is unknown. I added entries for the λ token, the Roll tier finding, the TWAP probe, sq_sum_le_card_mul_sum_sq, and the PnL and inventory one-liner tier checks. I noted that inner_mul_le_norm_mul_norm is unknown at the root name.
- Duplicate check against lean/INDEX.md: no overlap with topic 06, which has variance of sums (M091), martingales (H060) and the coin MLE (M098) but no microstructure. Within the topic, every easy/medium/hard pair (log triangle and cycles, finite and general Roll, GM break-even and spread, Kyle best response and equilibrium, crossing and uncross) is a fixed instance or building block followed by its generalisation, and each teaches distinct constructs. Final count: 4 easy, 12 medium, 7 hard.

</details>
