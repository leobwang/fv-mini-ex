# Dafny 16 · Trading systems and ledgers

Catalog section for `dafny/medium|hard/16_trading_systems_and_ledgers/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E123, E124, E125, M184. Learner on M184: solved, 5 verifier runs, no hints, all 4 checkpoints confirmed, about 10-15 min.)

- **Frozen names: repeat them verbatim.**
  - Grid: `const TICK: int := 5` and `predicate OnGrid(p: int) { p % TICK == 0 }`. E123's cheatsheet promises "byte for byte". E124 deviates (`const TICK := 5`, inline `o.px % TICK == 0`), so fix E124 or that cheatsheet line. Later problems use E123's form.
  - Book order: `datatype Order = Order(id: nat, owner: nat, px: int, qty: nat, ts: nat)`.
  - Bid priority: `Before(a, b) := a.px > b.px || (a.px == b.px && a.ts < b.ts)` and `BidSorted(s)`, the all-pairs form `forall i, j :: 0 <= i < j < |s| ==> Before(s[i], s[j])`. Ask problems use `AskSorted` with the mirrored `px <`.
  - Newest-order precondition: `requires forall k :: 0 <= k < |s| ==> s[k].ts < o.ts`.
  - Lifecycle (M185, H112): copy E125 exactly. That is `Status = PendingNew | New | PartiallyFilled | Filled | Canceled | Rejected`, `Ord(qty: nat, cum: nat, st: Status)`, `Ev = Ack | Reject | Fill(q: nat) | Cancel`, `Working`, `Terminal`, and E125's solution body as the frozen `Step`.
  - Side, only where needed: E124's `datatype Side = Buy | Sell`.
- **Semantics shape.**
  - Operations are pure functions, or methods returning a new seq. No heap so far.
  - A forbidden event is a no-op guard, `if <not allowed> then o else o.(f := v)`, never a precondition.
  - Write a `match` with all cases and no catch-all `case _`.
  - Pin a predicate or function down with frozen-`{}` test lemmas: boundary value accepted and one step past it rejected, one lemma per rule. Add at least one universally quantified lemma (`Absorbing`, `NoOverfill`, `PartialFillSafe`). Single tests pass by luck: `Ack` on `New` passes without the guard.
- **Channel / crash model.** The pilot has none. The first channel problem (M193/M194) must use the Modeling rules' four channel models with their exact wording and the `rx[k].op == log[rx[k].seqNo - 1]` fidelity clause. It also writes any trigger-less `exists` through a named set function such as `SeqNos(rx)`. This topic has no crash model (§13 storage rules do not apply).
- **Layout.**
  - Problem files are top level, with no module.
  - Header: `// ID | Title | time | tags…, trading systems` (the last tag is the topic). Then GOAL (defines every domain term: bid/ask, passive, CumQty, FIX), then the fixed three-line GUIDE text, then one `/* SKELETON · <Fn> */` per function, then `// BEGIN SPEC … // END SPEC`, then the stub (empty `{}` for methods, `o // TODO` or `true // TODO` for functions and predicates), then HINTS H1-H3.
  - Frozen lemmas sit in a second SPEC block after the body.
  - The guide is `module <ID>Guide { … }` with Part R (`// ◀ Rk` steps, `// ? ` probes) and Part W.
  - Medium paths use `../../../ANNOTATION_EFFECTS.md`.
- **SKELETON.**
  - Numbered steps with the entry IDs right-aligned.
  - Invariants are given in words, plus the shape `forall k :: 0 <= k < i ==> …`, never the full body.
  - Each step says outright which ensures need "no step".
  - Then a `Checkpoints.` paragraph. Every wrong variant quotes the exact message and the related location ("a postcondition could not be proved on this return path", "index out of range", "upper bound below lower bound or above length of sequence"), and names the concrete counterexample input (p = -7 gives -5; Fill(7) at cum = 4).
  - Mediums add "(try each on a copy with tools/check-file <copy>)".
- **Guide placeholder objects.** These were used, so do not reuse them: a calendar `WEEK`/`IsMonday` (E123), a lift `Move(dir: Dir, floors)` (E124), a loading-dock `Truck(cap, load, st: Dock)`/`Act` (E125), and the ask side `Offer(px, ts)`/`Better`/`AskSorted` (M184).
  - Do not use the frozen problem names Order/Before/BidSorted/Ord/Status/Ev/Step/Side in a guide.
  - Avoid `AskSorted` in later guides too: M187 and H109 freeze it as a spec name.
  - Mirror images (ask for bid) are allowed only when the cheatsheet has a trap that says "mirror every comparison". Prefer fresh everyday objects: queues, lockers, tickets.
- **Measured automation (no step needed):**
  - Euclidean `%`/`/`: `p - p % TICK` rounds down even for negative `p`, and `OnGrid` unfolds by itself.
  - A let plus if-then-else predicate with chained ranges proves `PartialFillSafe` with an empty body.
  - E125-style `Step` lemmas (`Absorbing`, `NoOverfill`) verify with `{}`.
  - All-pairs sortedness gives any pair once both terms appear.
  - `BidSorted(s[..i] + [o] + s[i..])` is automatic from the scan invariant plus the timestamp precondition.
  - The multiset ensures needs `assert s == s[..i] + s[i..];` (and `s[..i] + [s[i]] + s[i+1..]` for removal).
  - A scan needs both `i <= |s|` and the `forall k < i` invariant, with the bound written FIRST. The bound is never inferred from the guard.
- **Recurring traps, with exact messages:**
  - An if-then-else inside a chain without parentheses: "the two branches of an if-then-else expression must have the same type (got int and bool)".
  - `var left: nat := o.qty - o.cum`: "value does not satisfy the subset constraints of 'nat'".
  - Using a field the case does not bind: "unresolved identifier: q".
  - A misspelled constructor pattern silently matches everything, with no warning.
  - A strict scan guard puts the new order ahead of its own price level (time priority broken).
  - Only the first failing ensures of a lemma is reported.
  - Probes are cumulative. Every cheatsheet repeats this trap.
- **Avoid (learner feedback):**
  - Every cheatsheet `off` row must match the problem's actual shape. M184's R4 row lists "✗ postcondition `ensures i <= |s|`", which the problem does not have, so the learner sees one error fewer. Either say "the guide only" or give the problem's own count.
  - When the exercise mirrors a guide entry, state the exercise's exact guard or relation once (for example "the guide's `<= lim` becomes `s[i].px >= o.px`, equality kept").
  - Header times must include reading time. M184's header says 5-10 min, the catalog says 8-12 and the learner measured 10-15, so set M184 to 10-15 and calibrate later mediums the same way.


**Scope:** Topic 16 teaches how to verify exchange and ledger logic in Dafny. It covers matching-engine invariants (an uncrossed book, price-time priority, conservation of quantity), the meaning of order types and the order lifecycle, the main market-structure rules (pre-trade risk checks, self-trade prevention, iceberg orders, Reg NMS order protection, LULD bands, throttles, kill switches), market-data feed handling, and ledger identities (FIFO PnL, ERC-20 supply, exactly-once posting, escrow under re-entrancy). Everything is safety-only and stays at spec level, with fixed integer constants, adversarial event sequences and frozen channel models. Other topics own the neighbouring material. Generic sorting and data structures are H01-H09. Distributed consensus and crash recovery belong to the distributed-systems topics. The topic models nothing below the message level and no smart-contract VM.

**Libraries and features:** Dafny 4.11.0 core language only, with no standard libraries. The checker runs `dafny verify --resource-limit <R> --cores 2` with no --standard-libraries. R is 10,000,000 for stubs (learner) and 5,000,000 (strict) for solutions, and warnings count as errors. The topic uses: datatypes with match and update `d.(f := v)`, a local generic Option, seq slicing and comprehension `seq(n, i requires .. => ..)`, multiset(seq), set comprehensions, map<K,V> with tuple keys and map comprehension, classes with `ghost const` and `ghost predicate Valid() reads this`, constructors with ghost parameters, `modifies this`, `{:induction false}` lemmas, explicit `{:trigger}`, `while` with `break`, `var x :| P` witnesses, `forall` statements, and calc.

**Modeling rules** (every problem in this topic states these):

- Prices are integer ticks (`int`), quantities are integer lots (`nat`), and money is ticks*lots (`int`). No `real` and no floats appear anywhere. Tick size, basis points and percentages are fixed integer `const`s, and every rounding rule (floor or ceil, and in whose favour) is written out in the spec.
- Each problem fixes its small constants first as `const` declarations: TICK := 5, MAXQTY := 100, COLLAR := 50 ticks, throttle window W := 100 cycles and K := 4 orders, LULD PCT := 5 and PAUSE := 15 cycles, position limit L := 10, quote size Q := 3, 3 venues. General-N versions appear only where a probe showed a 30 min-2 h path.
- Time is a `nat` cycle counter or an exchange sequence number. It is nondecreasing along every input stream, and the spec states this as a precondition (`Mono(es)`). A newly arriving order's priority timestamp is strictly greater than every timestamp already in the book.
- A book side is a `seq<Order>` kept in priority order. Bids go by price descending, then timestamp ascending; asks go by price ascending, then timestamp ascending. Sortedness is a pairwise predicate `forall i, j :: 0 <= i < j < |s| ==> Before(s[i], s[j])`. Resting orders have qty > 0 (`Live`), and ids are unique.
- Matching is one deterministic sequential function per symbol, with no concurrency inside the engine. A fill always executes at the resting (maker) order's price. Only the incoming-buy direction is required; the sell side is symmetric and goes in the guide as an optional exercise.
- The environment is an adversary: every theorem quantifies over every input `seq<Event>`. Exchange semantics are frozen spec functions. An event the exchange would never produce (an overfill, an unknown id, a fill on an empty slot) is a no-op of the frozen step function, not a precondition, unless the problem states otherwise.
- A race is modeled as nondeterministic ordering: the adversary chooses the relative order of in-flight messages (a fill against a cancel, an old quote against its replacement). Each problem freezes one of 4 channel models, worded the same everywhere: FIFO; at-least-once (duplicates, no loss, no reorder of first copies); reorder + duplicate with no loss (`forall r :: r in rx <==> r in log`); or loss + duplicate + reorder. Messages are never corrupted: every received message is a faithful copy of its log entry (`rx[k].op == log[rx[k].seqNo - 1]`).
- A real rulebook is cut down to a NAMED subset frozen in the spec. The subsets are: Reg NMS Rule 611 with protected top-of-book offers only (no ISOs, no locked/crossed-market rules); LULD Tier 1 with a fixed reference price and no reference updates; FIX OrdStatus/CumQty semantics only; ERC-20 transfer/approve/transferFrom/mint/burn with no events and no uint256 overflow; STP modes cancel-resting and cancel-aggressor; CME-style pro-rata with a FIFO remainder and no minimum-allocation thresholds.
- Safety properties only, no liveness. Do-nothing implementations are ruled out by safety-style clauses. Examples: an order may be rejected only for a stated reason; a quote must have maximal size when the risk room allows it; a halt must happen at the first expired limit state; when no gap is raised, every received seqNo has been consumed.
- A state machine may never 'lose' an order. Any resting order the exchange still holds must stay in the model state until the model removes it through a fill or an acknowledged cancel. Otherwise exposure is hidden from the invariant.
- Accounts and addresses are indices 0..N-1 into `seq<nat>`. Sums are recursive spec functions over seq. Each problem freezes one direction for them (head-first `s[0] + Sum(s[1..])` or snoc), picked to match its loop direction, and the card names the split or update lemma the learner will need. Sums over maps are never used.
- A spec lemma that Dafny would prove by automatic induction is marked `{:induction false}`, and its card says why.
- Frozen spec text puts parentheses around every `==>` whose right-hand side spans several lines, and around every mix of && and ||. Dafny warns about the first ('unusual indentation') and rejects the second as a parse error. The checker treats warnings as errors.
- A quantifier in a frozen precondition that has no natural trigger (for example `exists k :: ... rx[k].seqNo == s`) is written through a named set function (`s in SeqNos(rx)`) or with an explicit `{:trigger}`. Otherwise the 'could not find a trigger' warning fails the checker.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E123 | Tick-grid rounding | easy | 1-3 min |  |
| E124 | Pre-trade risk check | easy | 2-3 min |  |
| E125 | Order status transition | easy | 2-3 min |  |
| M184 | Price-time priority insert | medium | 8-12 min |  |
| M185 | Order lifecycle over any event stream | medium | 10-15 min |  |
| M186 | Cancel/replace priority rules | medium | 15-20 min |  |
| M187 | Market, IOC, FOK and post-only | medium | 10-15 min |  |
| M188 | Self-trade prevention modes | medium | 15-20 min |  |
| M189 | Iceberg refill loses priority | medium | 15-20 min |  |
| M190 | Order protection across three venues | medium | 10-15 min |  |
| M191 | FIFO lots and the PnL identity | medium | 15-20 min |  |
| M192 | ERC-20 supply conservation | medium | 15-20 min |  |
| M193 | Exactly-once posting from an at-least-once feed | medium | 15-20 min |  |
| M194 | Feed handler with gap detection | medium | 10-15 min |  |
| M195 | Order throttle and kill switch | medium | 15-20 min |  |
| M196 | Limit up-limit down bands and pause | medium | 15-20 min |  |
| M290 | Market order sweep | medium | 15-20 min |  |
| H109 | Limit order matching | hard | 45-90 min |  |
| H110 | Pro-rata allocation with FIFO remainder | hard | 45-90 min |  |
| H111 | Call auction uncross | hard | 60-120 min |  |
| H112 | Order-state reconciliation under reordered reports | hard | 30-60 min |  |
| H113 | Feed recovery with reorder buffer and snapshot | hard | 60-120 min |  |
| H114 | Escrow refunds under re-entrant interleavings | hard | 45-75 min |  |
| H115 | Market maker against an adversarial market | hard | 45-90 min |  |

#### E123 · Tick-grid rounding

`tick_grid_rounding` · easy · 1-3 min

- **Spec:** With `const TICK := 5`, implement `method RoundBuy(p: int) returns (r: int) ensures r % TICK == 0 && r <= p < r + TICK` and `method RoundSell(p: int) returns (r: int) ensures r % TICK == 0 && r - TICK < p <= r`. This is passive rounding: a bid limit moves down onto the tick grid and an ask limit moves up, so rounding never makes an order more aggressive.
- **Constructs:** %, integer division by a const, if/else
- **Notes:** p may be negative. Dafny's % is Euclidean (always >= 0), so `p - p % TICK` is correct and the card should say so. RoundSell needs a case split on p % TICK == 0. Probe p1 verifies with no hints, which is fine for easy.

#### E124 · Pre-trade risk check

`pre_trade_risk_check` · easy · 2-3 min

- **Spec:** The constants are `const TICK := 5`, `const MAXQTY := 100`, `const COLLAR := 50` and `const LIMIT := 200`, and orders are `datatype Side = Buy | Sell` and `Order(side, px: int, qty: nat)`. The learner writes the body of `predicate Accept(o: Order, ref: int, pos: int)`: true iff 0 < qty <= MAXQTY (fat-finger size), px % TICK == 0 (on the grid), ref - COLLAR <= px <= ref + COLLAR (price collar), and the post-fill position (pos + qty for Buy, pos - qty for Sell) lies in [-LIMIT, LIMIT]. Frozen test lemmas, both accepting and rejecting (one per rule, including the boundary values), pin the predicate down.
- **Constructs:** predicate over a datatype, test lemmas
- **Notes:** Replaces the draft's match_quantity, which was min() under another name (a duplicate of E03 Min as a function and arithmetic in disguise). The stub placeholder `true` fails the rejecting test lemmas, so the stub does not already pass. The position rule checks worst-case exposure after a full fill, which is the same idea the capstone needs.

#### E125 · Order status transition

`order_status_transition` · easy · 2-3 min

- **Spec:** The spec freezes `datatype Status = PendingNew | New | PartiallyFilled | Filled | Canceled | Rejected`, `datatype Ord = Ord(qty: nat, cum: nat, st: Status)` and `datatype Ev = Ack | Reject | Fill(q: nat) | Cancel`. The learner writes the body of `function Step(o: Ord, e: Ev): Ord`. Ack and Reject act only from PendingNew. Fill(q) on a live order (New or PartiallyFilled) with 0 < q <= qty - cum adds q to cum and becomes Filled exactly when cum reaches qty, else PartiallyFilled; any other Fill is ignored. Cancel on a live order gives Canceled; a cancel after Filled is ignored ('too late to cancel'); every terminal status absorbs every event. Frozen test lemmas pin it down, among them a universally quantified absorbing lemma.
- **Constructs:** datatype update o.(f := v), match on events
- **Notes:** The placeholder `o` passes the absorbing lemma but fails the Ack, Fill and Cancel test lemmas. This is the FIX OrdStatus subset, which order_lifecycle_over_events gives as a frozen function.

#### M184 · Price-time priority insert

`price_time_priority_insert` · medium · 8-12 min

- **Spec:** Orders are `Order(id, owner, px: int, qty: nat, ts: nat)`. `Before(a, b) := a.px > b.px || (a.px == b.px && a.ts < b.ts)`, and BidSorted(s) is the pairwise Before predicate. Implement `method InsertBid(s: seq<Order>, o: Order) returns (r: seq<Order>)` with `requires BidSorted(s) && forall k :: 0 <= k < |s| ==> s[k].ts < o.ts`, `ensures BidSorted(r)` and `ensures multiset(r) == multiset(s) + multiset{o}`. The new order goes ahead of every worse price and behind every order at its own price.
- **Constructs:** two-key pairwise sortedness predicate, scan loop to find the insertion point, slice concatenation + extensionality, multiset
- **Notes:** Without the newest-timestamp precondition an equal-price insert could not be ordered. The ts tie-break in Before is what forces 'behind equals'. The learner must design the scan invariant `forall k :: 0 <= k < i ==> s[k].px >= o.px`; probe p1 verifies. This differs from M10/H01 (sorting): the lesson is the two-key priority order and the time-priority precondition. cancel_replace_priority and limit_order_matching reuse it.

#### M185 · Order lifecycle over any event stream

`order_lifecycle_over_events` · medium · 10-15 min

- **Spec:** Step from order_status_transition is given in the spec, together with the left fold `function Run(o: Ord, es: seq<Ev>): Ord` and `predicate Good(o)`. Good(o) says: cum <= qty; st == Filled iff cum == qty > 0 and the order is not Canceled or Rejected; PartiallyFilled ==> 0 < cum < qty; PendingNew/New ==> cum == 0. Prove (1) `lemma {:induction false} RunGood(o, es)`: from Good(o), Run(o, es) is Good, has the same qty and cum >= o.cum, and equals o when o is terminal; (2) `lemma RunSplit(o, a, b)`: Run(o, a + b) == Run(Run(o, a), b); (3) the fill/cancel race in any history, `lemma RaceAnywhere(o, p, q, sfx)`. For a Good o whose state Run(o, p) is live and a valid fill q, the histories p + [Fill(q), Cancel] + sfx and p + [Cancel, Fill(q)] + sfx both end terminal, with cum == Run(o, p).cum + q and cum == Run(o, p).cum respectively. Every lot is executed or cancelled, never both, whatever happens afterwards.
- **Constructs:** induction over an event sequence with {:induction false}, fold-split lemma with seq extensionality, unfolding a fold on literal sequences (fuel)
- **Notes:** Reshaped: the draft's Race on a bare two-event sequence plus a 1-line RunGood was about 5 minutes of work. Probe r9 confirms that RunGood WITHOUT {:induction false} proves itself, so the attribute is required and the card says why. Measured traps: RunSplit needs `assert (a + b)[1..] == a[1..] + b;` and a base case `assert a + b == b;`; Run on a literal seq needs the intermediate states asserted. Probe r9: 5 verified at 5M. The races with replies reordered on the client side are the hard problem fix_report_reconciliation.

#### M186 · Cancel/replace priority rules

`cancel_replace_priority` · medium · 15-20 min

- **Spec:** The input is a BidSorted side with unique ids that contains `id`, and a clock `now` greater than every ts. Implement `method Amend(s, id, newPx: int, newQty: nat, now: nat) returns (r)` with newQty > 0. If newPx equals the order's price and newQty <= its current qty, the order is amended in place: same index, same ts, qty := newQty. Otherwise it loses priority: it is removed and reinserted with px := newPx, qty := newQty, ts := now. Ensures: BidSorted(r); the set of ids is unchanged; `Without(r, id) == Without(s, id)` (a frozen recursive filter), so the other orders keep their relative order; the amended order's fields are exactly as above in each case; and in the reinsert case every other order at newPx comes before it.
- **Constructs:** find-by-id loop, removal preserving sortedness, reinsert with a new timestamp, filter spec function + append lemma
- **Notes:** The domain lesson is the exchange rule that a size decrease keeps queue position while a price change or size increase loses it. Re-implementing or copying InsertBid is allowed. Not probed end to end. The expected extra lemma is `Without(a + b, id) == Without(a, id) + Without(b, id)`, a standard seq induction on the same footing as probe p1.

#### M187 · Market, IOC, FOK and post-only

`order_types_ioc_fok_postonly` · medium · 10-15 min

- **Spec:** The inputs are `datatype TIF = GTC | IOC | FOK | PostOnly | Market`, an AskSorted live ask side, and the frozen recursive spec functions `Avail(asks, limit)` (total qty of asks with px <= limit) and `SumQ(asks)`. Implement `method Accept(asks, limit: int, qty: nat, tif: TIF) returns (filled: nat, rests: nat, rejected: bool)`. GTC: filled == min(qty, Avail) and rests == qty - filled. IOC: filled == min(qty, Avail) and rests == 0. FOK: filled == qty if Avail >= qty, else 0 (all-or-nothing), and rests == 0. Market: limit is ignored, filled == min(qty, SumQ(asks)) and rests == 0 (a market order never rests). PostOnly: filled == 0; rejected iff asks is nonempty and asks[0].px <= limit (it would take liquidity), otherwise rests == qty. For every TIF, rejected ==> filled == 0 && rests == 0, and only PostOnly may reject.
- **Constructs:** loop computing a filtered sum with a split lemma, case analysis on a datatype, min
- **Notes:** Added Market from the brief. Each TIF's outcome is fully determined, so no trivial solution exists. Avail must be computed in code; the lemma relating a head-first Avail to a loop over a[..i] is the second construct. Which orders fill is the hard problem limit_order_matching; here only the quantities matter.

#### M188 · Self-trade prevention modes

`self_trade_prevention_sweep` · medium · 15-20 min

- **Spec:** Asks carry an owner. Trader T sends a sweep-to-limit buy (no size cap) at limit L with `datatype STP = CancelResting | CancelAggressor`. Implement `method Sweep(asks, T: nat, L: int, mode: STP) returns (fills: seq<Order>, cancelled: seq<Order>, rest: seq<Order>, aggrCancelled: bool)` for an AskSorted live side; let k be the first index with asks[k].px > L (or |asks|). CancelResting: rest == asks[k..], every fill has owner != T, every cancelled order has owner == T, multiset(fills) + multiset(cancelled) == multiset(asks[..k]), and aggrCancelled == false. CancelAggressor: let j <= k be the first index in asks[..k] with owner == T (or k); then fills == asks[..j], cancelled == [], rest == asks[j..], and aggrCancelled <==> j < k. In both modes SumQ(asks) == SumQ(fills) + SumQ(cancelled) + SumQ(rest), and no fill has owner T.
- **Constructs:** partition loop by owner, early exit with break, multiset invariant, 3-way quantity conservation with a sum-append lemma
- **Notes:** Reshaped: the draft had only cancel-resting, which is close to the matching sweep. Two modes teach the real STP decision (who loses, the resting order or the aggressor) and how it changes the book. With no size cap there are no partial fills; those are in limit_order_matching. 'No self-trade' as a quantified clause over fills is the property the capstone reuses.

#### M189 · Iceberg refill loses priority

`iceberg_refill_priority` · medium · 15-20 min

- **Spec:** A price level is a FIFO `seq<Ord>` with `Ord(id, shown: nat, hidden: nat, peak: nat, ts: nat)`. WF(o) means 0 < shown <= peak. Depth (sum of shown) and Total (sum of shown + hidden) are frozen snoc-defined sums. Implement `method FillHead(lvl, q, clock) returns (lvl')` with 0 < q <= lvl[0].shown, all orders WF, and every ts < clock. Ensures: Total(lvl') == Total(lvl) - q; all orders WF with ts <= clock; Depth(lvl') <= Depth(lvl) - q + lvl[0].peak. Per case: if q < shown, the head stays in place with shown - q; if the head is exhausted with hidden == 0, it is removed; if it is exhausted with hidden > 0, it is refilled with min(peak, hidden) shown and ts := clock and moved to the BACK (`lvl'[..|lvl|-1] == lvl[1..]`, last element has the same id and ts == clock).
- **Constructs:** datatype with hidden state, rotation of a seq, cons lemma for snoc-defined sums ({:induction false})
- **Notes:** Probe p14 proves this per-case spec (6 verified at 5M). Its file still FAILS the checker because the multi-line `==>` ensures triggers the 'unusual indentation' warning, so each frozen case must be written `A ==> (B && C)` with parentheses. A single disjunctive ensures timed out. Trap: taking the head off a snoc-defined sum needs a SumsCons lemma by induction. Hidden quantity never shows in Depth, which is the domain point.

#### M190 · Order protection across three venues

`reg_nms_three_venue_router` · medium · 10-15 min

- **Spec:** This is the frozen subset of Reg NMS Rule 611: each of 3 venues shows one protected offer `Quote(px: int, size: nat)`, in arbitrary order (`requires |v| == 3`). Implement `method RouteBuy3(v, limit: int, qty: nat) returns (a: seq<nat>, left: nat)`. Ensures: |a| == 3 and a[0] + a[1] + a[2] + left == qty; a[i] <= v[i].size, and a[i] > 0 ==> v[i].px <= limit; no trade-through: (a[j] > 0 && v[i].px < v[j].px) ==> a[i] == v[i].size; and left > 0 ==> every venue with px <= limit is fully taken.
- **Constructs:** compare-swap sorting network on indices, greedy straight-line allocation, sequence update
- **Notes:** Fixed instance N = 3 on purpose; the general-N router fails termination (p15 re-run: 2 errors) and a sort-then-greedy version would repeat H01. Equal prices may be split in any order. Once the code is right, the proof is automatic (p15b: 0.6 s). The work is reading the rule and designing the 3-compare network plus the greedy steps. That is honest for a low medium because the body is not empty and the no-trade-through clause is easy to get wrong.

#### M191 · FIFO lots and the PnL identity

`fifo_lot_pnl` · medium · 15-20 min

- **Spec:** A long-only position is a FIFO `seq<Lot>` with `Lot(px: int, qty: nat)`, every qty > 0. Cost(lots) is the sum of px*qty and Pos(lots) the sum of qty (frozen, head-first). Implement `method Sell(lots, cash, realized, p: int, q: nat) returns (lots', cash', realized')`, which consumes lots from the front and may split the last one consumed. It requires q <= Pos(lots) and cash == realized - Cost(lots). It ensures cash' == cash + p*q, Pos(lots') == Pos(lots) - q, all lots positive, lots' is a suffix of lots except possibly a reduced head, and realized' - Cost(lots') == cash'. Then prove `lemma {:induction false} MarkToMarket(lots, cash, realized, M)`: from the identity, cash + Pos(lots)*M == realized + Unrealized(lots, M), where Unrealized is the sum of (M - px)*qty.
- **Constructs:** loop over a FIFO queue with a partial head, ledger invariant, induction lemma with products
- **Notes:** Long-only is frozen, so position flips are out of scope. Measured traps: `var rem := q` infers int, so write `var rem: nat`; the positive-lot invariant is needed for termination. Probe r8 shows MarkToMarket is NOT automatic even with auto-induction (nonlinear), so it needs a real induction. The {:induction false} attribute is a safeguard. Added the suffix clause so that 'consume from the front' (FIFO, not LIFO) is actually pinned down.

#### M192 · ERC-20 supply conservation

`erc20_supply_conservation` · medium · 15-20 min

- **Spec:** `class Token` has `var bal: seq<nat>` (addresses are indices), `var allow: map<(nat, nat), nat>` keyed (owner, spender), `var supply: nat` and `ghost predicate Valid() reads this { supply == Sum(bal) }`. Implement Transfer, Approve, TransferFrom, Mint and Burn, each with exact frozen effects. On success, bal changes exactly at `from` and `to` (correct even when from == to), the allowance drops by amt for TransferFrom, Approve sets exactly one allowance entry, and supply grows only in Mint and shrinks only in Burn, by amt. On failure (insufficient balance or allowance), ok == false and the state is unchanged. Every method preserves Valid(); Transfer and TransferFrom keep supply unchanged.
- **Constructs:** class + Valid() + modifies this, Sum-update lemma by induction, map with tuple keys
- **Notes:** ERC-20 subset with no events and no uint256 overflow (nat is unbounded); the card says so. A bounded variant belongs with M29/M30. Probe p11 verified TransferFrom with two sequential SumUpdate calls, which also handles from == to. Sums over maps are avoided on purpose.

#### M193 · Exactly-once posting from an at-least-once feed

`exactly_once_ledger_posting` · medium · 15-20 min

- **Spec:** A transaction is `Txn(id, from, to, amt)`. The channel is frozen as at-least-once with exact duplicates: it may duplicate but never loses or alters, so equal ids mean equal txns (`Copies(rx)`). Dedup(s) keeps the first occurrence of each id (snoc-defined), and PostAll folds Post over a map<nat, int> of balances. Implement `method Consume(rx) returns (b) ensures b == PostAll(map[], Dedup(rx))` with a set of seen ids. Prove `lemma DedupSpec(s) requires Copies(s)`: (forall t :: t in Dedup(s) <==> t in s) and the ids in Dedup(s) are pairwise distinct. Every distinct transaction received is posted exactly once: at least once, and never twice.
- **Constructs:** seen-set (idempotency key) loop, recursive dedup spec, snoc lemmas for map-valued folds, using a no-alteration channel precondition
- **Notes:** Strengthened: the draft's DedupSpec (Ids(Dedup(s)) == Ids(s)) never used Copies, and the Consume spec on its own is only 'matches the definition'. The new clause `t in s ==> t in Dedup(s)` needs Copies, because the first copy with t's id must be t itself; that is the domain point. Measured trap: inlining the map-fold reasoning TIMED OUT, so PostAllSnoc and DedupSnoc must be separate lemmas (p13: 7 verified at 5M).

#### M194 · Feed handler with gap detection

`feed_sequence_gap_detection` · medium · 10-15 min

- **Spec:** The exchange log is `log: seq<Op>` with `Op = Add(id, Entry) | Modify(id, qty) | Delete(id)`, and Replay(log) folds Step into a `map<nat, Entry>` book. Received messages `Msg(seqNo, op)` are faithful copies (1 <= seqNo <= |log| and op == log[seqNo-1]) and may be lost, duplicated or reordered. Implement `method Handle(ghost log, rx) returns (book, next, gap)`: apply a message iff seqNo == next, drop one with seqNo < next as a duplicate, and on seqNo > next set gap and stop. Ensures: 1 <= next <= |log| + 1; !gap ==> book == Replay(log[..next-1]) && every received seqNo < next; and gap ==> some received seqNo > next.
- **Constructs:** refinement invariant against a ghost log, map-valued book, prefix extensionality
- **Notes:** The clause 'every received seqNo < next when there is no gap' rules out the do-nothing handler, and the gap witness clause rules out 'always gap'. Probe p5 verified the loop without the 'every seqNo < next' clause; that clause needs one more invariant over rx[..i]. Recovery (buffering, snapshots) is the hard problem feed_recovery_reorder_buffer.

#### M195 · Order throttle and kill switch

`order_throttle_and_kill_switch` · medium · 15-20 min

- **Spec:** With `const W := 100` cycles and `const K := 4`, requests are `NewOrder(t) | Kill(t) | Reset(t)` with nondecreasing t. Implement `method Gate(rs) returns (acc: seq<nat>, ok: seq<bool>)`, where acc holds the times of accepted orders. Ensures: |ok| == |rs| and acc == Accepted(rs, ok) (frozen); `forall w :: CountWin(acc, w) <= K`, where CountWin counts accepted times with t / W == w; ok[i] ==> rs[i].NewOrder?; kill latch: no NewOrder is accepted after a Kill unless a Reset lies between them; and a NewOrder is rejected only if the latch is set at that point or K orders were already accepted in its window.
- **Constructs:** counting spec function + snoc lemma, window-roll lemma, latch invariant with nested quantifiers
- **Notes:** Measured traps (p10, 10 verified at 5M): `var win := 0` infers int; the base-case invariant `win <= (if i == 0 then 0 else T(rs[i-1]) / W)`; a DivMono lemma (a <= b ==> a/W <= b/W). The rejection-reason clause rules out 'accept nothing'. Fixed windows only. The capstone's kill switch is loss-triggered and on the strategy side; this one is an operator latch on the gateway.

#### M196 · Limit up-limit down bands and pause

`luld_price_bands` · medium · 15-20 min

- **Spec:** The frozen LULD Tier-1 subset: `const PCT := 5`, `const PAUSE := 15` cycles, a fixed reference R > 0, Lo == R - R*PCT/100 and Hi == R + R*PCT/100. Events are `Quote(t, bid, ask) | Trade(t, px)` with nondecreasing t. AtBand(e) means e is a Quote with ask <= Lo or bid >= Hi. LimitRun(k, h) means es[k] is AtBand and every Quote in es[k..h+1] is AtBand. Expired(h) means some k <= h has LimitRun(k, h) and t(es[h]) - t(es[k]) >= PAUSE. Implement `method Monitor(R, es) returns (ok: seq<bool>, haltAt: Option<nat>)` with ensures: haltAt == Some(h) ==> Expired(h); (forall h :: Expired(h) ==> haltAt.Some? && haltAt.v <= h), so the halt is exactly the first expiry; and ok[i] <==> (es[i] is a Trade with Lo <= px <= Hi and (haltAt == None || i < haltAt.v)).
- **Constructs:** timer state machine tracking the run start in an Option<nat>, existential witness, earliest-start argument with monotone time, explicit triggers
- **Notes:** Reshaped: the draft spec allowed 'never halt' (it only constrained a halt when one happened) and did not define a limit state precisely. Probe r7 (12 verified at 5M) shows the exact spec is feasible. It needs an Ext lemma (LimitRun(k, i) <==> LimitRun(k, i-1) && ...) called in a forall statement each iteration, and explicit `{:trigger LimitRun(R, es, k, i - 1)}` on the 'no earlier start' invariants. Trap: an unparenthesized multi-line ==> invariant gives a warning, which fails the checker. This is the top end of medium. Reference updates, Tier 2 and band doubling near the open and close are frozen out.

#### M290 · Market order sweep

`market_order_sweep` · medium · 15-20 min

- **Spec:** `[R59]`. A market buy for n lots takes the ask side in price-time priority. Frozen, reusing the topic's names: `Order(id, owner, px: int, qty: nat, ts: nat)`, `Fill(id: nat, px: int, qty: nat)`, `AskBefore`, `AskSorted`, `Live`, `Min`; `ghost function SumQ(s: seq<Order>): nat` from the FIRST order (as in M187) and `ghost function SumF(f: seq<Fill>): nat` from the LAST fill (as in H109). `PriorityFills(asks, fills)`: |fills| <= |asks|; fills[k] has asks[k]'s id and its resting price, with 0 < qty <= asks[k].qty; and every fill but the last takes its whole order. `Remaining(asks, fills, rest)`: rest is asks without the filled prefix, except that after a partial last fill that order stays at the front with its qty reduced. Implement `method SweepMarket(asks: seq<Order>, n: nat) returns (fills: seq<Fill>, rest: seq<Order>)` with `requires AskSorted(asks) && Live(asks)` and ensures: PriorityFills(asks, fills); Remaining(asks, fills, rest); `SumF(fills) == Min(n, SumQ(asks))`; `SumF(fills) + SumQ(rest) == SumQ(asks)`; and price priority, `forall k, j :: 0 <= k < |fills| && 0 <= j < |rest| ==> fills[k].px <= rest[j].px`. n == 0 and n above the depth are allowed; lots the book cannot fill are dropped, since a market order never rests. The Min clause rules out doing nothing. The hole is the method body.
- **Constructs:** scan loop with an early return for the partial fill, two conservation invariants (lots of the order, lots of the book), folds that peel the end their sequence changes at, an explicit `nat` local
- **Notes:** Stepping stone to H109, which adds a limit price, the bid side, resting of the remainder and the uncrossed book. H109's PriorityFills has a third parameter, the limit; this one is the same predicate without it. M188 fills whole orders only and M187 computes quantities only, so this is the topic's first partial fill of a resting order. Its own lesson is the fold direction: the book is consumed at the front and fills grow at the back, so with SumQ from the front and SumF from the back no sum lemma is needed. Probed in full (`mkt_full.dfy`, 8 verified at 5M; the method costs 820k): invariants `i <= |asks|`, `|fills| == i`, every fill so far is asks[k]'s full fill, `SumF(fills) + left == n` and `SumF(fills) + SumQ(asks[i..]) == SumQ(asks)`; no assert. A loop that pops the front of rest instead of using an index also verifies (729k). With SumQ from the last order, as in M188 and H109, the same body fails (3 errors), which is why SumQ's direction must stay as M187's. TRAP, measured: `var left := n` gives left type int, so after the loop left could be negative and the Min ensures fails; write `var left: nat := n`. Other checkpoints measured: without either SumF invariant, with `h.qty >= left` for the partial case, without `left > 0` in the guard, or without the reduced order at the front of rest, a postcondition fails; without any invariant, 5 errors. Resource finding: adding `ensures AskSorted(rest) && Live(rest)` next to the price clause ran out of resource at 10M, while either clause alone costs 0.8M to 1.4M. So that ensures is left out and the GOAL says it follows from Remaining (probed: a separate lemma stating it passes with an empty body). Only the buy side is required. Siblings: Lean M349 (the same claims) and Verus M248 (one price level). The time is an estimate, set to match the measured header of M187 (15-20 min; its catalog entry said 10-15).

#### H109 · Limit order matching

`limit_order_matching` · hard · 45-90 min

- **Spec:** Implement `method ProcessBuy(bids, asks, o: Order) returns (fills: seq<Fill>, bids', asks')` for an incoming limit buy o. Requires: bids BidSorted and asks AskSorted, both live with unique ids; the book is uncrossed (best bid px < best ask px when both exist); o.ts is newer than every ts and o.qty > 0. Ensures: every fill executes at the resting price, which is <= o.px, with qty > 0. Price-time priority: fills[i].id == asks[i].id, and all fills except the last are full. asks' is asks with that prefix removed and possibly its head reduced. Conservation: o.qty == SumF(fills) + rem and SumQ(asks) == SumQ(asks') + SumF(fills). If rem > 0, then asks' is empty or asks'[0].px > o.px, and the remainder rests in bids' by price-time priority (multiset(bids') == multiset(bids) + {o with qty rem}); otherwise bids' == bids. bids' and asks' are sorted and live, and the resulting book is uncrossed.
- **Constructs:** matching sweep with break and partial last fill, prefix-sum split lemma, priority insert, uncrossed-book invariant
- **Milestones:**
  1. lemma SumQSplit(s, k) requires k <= |s| ensures SumQ(s) == SumQ(s[..k]) + SumQ(s[k..])
  2. method Sweep(asks, limit, qty) returns (fills, rest, left) with the conservation, prefix-priority and `left > 0 ==> (rest == [] || rest[0].px > limit)` ensures
  3. lemma RestKeepsUncrossed: the best bid after the step is < the best ask of rest (when rem > 0 the new best bid is at most o.px < rest[0].px; otherwise rest[0].px >= asks[0].px > old best bid)
- **Notes:** Solution path: the sweep loop (probe p9, about 45 lines, 8 verified at 5M) with invariants `SumF(fills) == SumQ(asks[..i])` and `fills[k] == Fill(asks[k].id, asks[k].px, asks[k].qty)`, a partial-fill branch after the loop, InsertBid reused for the remainder, then the uncrossed lemma; about 80-100 lines in all. Only the buy direction is required. Trap: write `A && (B || C)` with parentheses (a parse error otherwise).

#### H110 · Pro-rata allocation with FIFO remainder

`pro_rata_allocation` · hard · 45-90 min

- **Spec:** The resting quantities at one price level, in time priority, are q: seq<nat> with T = Sum(q) > 0, and an aggressor fills F <= T. Implement `method ProRata(F, q) returns (a)` with |a| == |q| and Sum(a) == F. For every i: F*q[i]/T <= a[i] <= q[i] (floor base allocation, never over the order size). FIFO remainder: `forall i, j :: 0 <= i < j < |q| && a[j] > F*q[j]/T ==> a[i] == q[i]` (leftover lots go to the earliest orders first).
- **Constructs:** nonlinear floor-division reasoning, calc with lemma hints, sum-update lemma, two-phase loop with a ghost copy of the base allocation
- **Milestones:**
  1. lemma SumBaseLe(F, T, q) requires T > 0 ensures Sum(Base(F, T, q)) * T <= F * Sum(q)
  2. lemma FloorLeQ(F, T, x) requires 0 < T && F <= T ensures F * x / T <= x
  3. lemma SumUpdate(s, i, v) requires i < |s| ensures Sum(s[i := v]) == Sum(s) - s[i] + v
  4. remainder loop invariants: rem == 0 || every order before i is full; and every order before an order that got extra is full
- **Notes:** Solution path: reviewer probe r1 verified the whole method, including the FIFO-remainder ensures, in about 75 lines (12 verified at 5M). The base allocation is built by comprehension; SumBaseLe by induction plus a calc; Sum(base) <= F by contradiction; then one FIFO pass handing out min(rem, q[i] - a[i]); after the loop, rem > 0 would force a == q and hence Sum(a) == T >= F. Isolate the per-element floor fact in its own lemma (inline, it ran out of resources). The CME-style subset has no minimum thresholds and no top-order priority.

#### H111 · Call auction uncross

`call_auction_uncross` · hard · 60-120 min

- **Spec:** An opening auction has bids sorted by price descending and asks by price ascending, as `Lvl(px, qty)` entries. Demand(p) is the qty of bids with px >= p, Supply(p) the qty of asks with px <= p, Exec(p) = min(Demand, Supply) and Imb(p) = |Demand - Supply| (all frozen, head-first). Implement `method Uncross(bids, asks, lo, hi) returns (p, v, bf: seq<nat>, af: seq<nat>)` with lo <= hi. The clearing price p lies in [lo, hi] and is optimal under the frozen predicate NoBetter: for every x in [lo, hi], Exec(x) < Exec(p), or Exec(x) == Exec(p) and (Imb(x) > Imb(p) or (Imb(x) == Imb(p) and x >= p)). That means maximum volume, then minimum imbalance, then the lowest price. v == Exec(p). Allocation: |bf| == |bids|, |af| == |asks|, Sum(bf) == Sum(af) == v, bf[i] <= bids[i].qty and bf[i] > 0 ==> bids[i].px >= p (asks likewise with <= p), and price priority (bf[k] > 0 ==> every earlier bid is fully filled; the same for asks).
- **Constructs:** argmax loop with a lexicographic tie-break invariant, recursive demand/supply functions, prefix-equals-filter lemma on a sorted side, greedy allocation
- **Milestones:**
  1. lemma {:induction false} DemandPrefix(b, p, k): if b[i].px >= p for i < k and < p for i >= k, then Demand(b, p) == SumQ(b[..k]) (and SupplyPrefix likewise)
  2. argmax loop over x in [lo, hi] with invariant `forall y :: lo <= y < x ==> NoBetter(b, a, y, p)`
  3. method Allocate(side, k, v) requires k <= |side| && v <= SumQ(side[..k]) returns a greedy allocation with Sum == v, zero beyond k, and price priority
- **Notes:** Solution path: reviewer probes r2 and r3 verified the lexicographic argmax, Allocate and DemandPrefix (14 verified at 5M). Then compute k for each side by a scan and call Allocate twice; v <= Demand(p) and v <= Supply(p) give enough eligible quantity on each side. Measured traps: the argmax invariant FAILS until the update branch proves transitivity with `forall y | lo <= y < x ensures NoBetter(b, a, y, x) { assert NoBetter(b, a, y, p); }`; and Allocate needs `var rem: nat`. Reference-price tie-breaks and the imbalance publication are frozen out.

#### H112 · Order-state reconciliation under reordered reports

`fix_report_reconciliation` · hard · 30-60 min

- **Spec:** The exchange emits a nonempty log L of execution reports `Report(execSeq, cumQty, status: Live | Done)` for one order. cumQty is nondecreasing along L and <= orderQty, and only the last report may be Done. The channel is frozen as reorder + duplicate with no loss: `forall r :: r in rx <==> r in L`. The client folds the frozen `Merge(v, r) = View(max(v.cum, r.cumQty), if r.status == Done then Done else v.status)` over rx with Apply. Prove `lemma Reconcile(L, rx, orderQty)`: Apply(View(0, Live), rx) == View(L[|L|-1].cumQty, L[|L|-1].status). Also prove `lemma PrefixBounded`: for every k <= |rx|, Apply(View(0, Live), rx[..k]).cum <= orderQty.
- **Constructs:** characterizing a fold by max/exists, witness extraction with :|, set-equality transfer, monotone-sequence lemma
- **Milestones:**
  1. lemma ApplyChar(v, rs): Apply(v, rs).cum == max(v.cum, MaxCum(rs)) and Apply(v, rs).status == (if AnyDone(rs) then Done else v.status)
  2. lemma MaxCumIsMax(rs): every r in rs has r.cumQty <= MaxCum(rs), and the max is attained when rs is nonempty
  3. lemma MonoLast(L): for a nondecreasing nonempty L, MaxCum(L) == L[|L|-1].cumQty
  4. lemma SameElems(a, b): (forall r :: r in a <==> r in b) ==> MaxCum(a) == MaxCum(b) && (AnyDone(a) <==> AnyDone(b))
- **Notes:** Solution path: probe p4 verified ApplyChar, MaxCumIsMax (needs an explicit `var r :| ...` witness), the multiset version of SameElems and the composition in about 40 lines (7 verified at 5M). The set version is the same proof without the multiset step; MonoLast is one more induction. Retimed from 40-75 to 30-60 min, the low end of hard, given the probe size. The lesson: FIX reports carry a cumulative CumQty, so a max-merge is idempotent and order-independent. Only the CumQty/OrdStatus subset is modeled.

#### H113 · Feed recovery with reorder buffer and snapshot

`feed_recovery_reorder_buffer` · hard · 60-120 min

- **Spec:** `class Handler` has `ghost const log: seq<Op>`, book, next and `buf: map<nat, Op>`. Valid() says: 1 <= next <= |log| + 1, book == Replay(log[..next-1]), and every s in buf has next < s <= |log| with buf[s] == log[s-1]. `method Receive(m)` takes a faithful message: if m.seqNo == next, apply it and drain buf contiguously; if larger, buffer it; if smaller, drop it. `method Snapshot(s, snap)` requires next - 1 <= s <= |log| and snap == Replay(log[..s]); it jumps to next := s + 1, discards buffered entries <= s, then drains. Both preserve Valid(), never decrease next, leave next not in buf, and never lose a buffered message (`forall t :: t in old(buf) ==> t < next || t in buf`). Prove `method RunAll(ghost log, rx) returns (h: Handler)`: if every rx message is faithful and every seqNo in 1..|log| is in SeqNos(rx) (any order, duplicates allowed), then after h receives rx in order, h.next == |log| + 1 and h.book == Replay(log).
- **Constructs:** class invariant against a ghost log, drain loop with a weakened loop invariant, map comprehension to prune the buffer, completeness argument (every seqNo seen is below next or buffered)
- **Milestones:**
  1. lemma ReplaySnoc(log, n) requires n < |log| ensures Replay(log[..n+1]) == Step(Replay(log[..n]), log[n])
  2. Receive's drain loop invariant: like Valid() but allowing next in buf, plus the no-loss clause
  3. Snapshot: prune with `map t | t in buf && t > s :: buf[t]`, then reuse the drain
  4. RunAll loop invariant: forall k < i :: rx[k].seqNo < h.next || rx[k].seqNo in h.buf
- **Notes:** Solution path: reviewer probe r4 verified Receive, Snapshot and RunAll (12 verified at 5M). The final step: if next <= |log| then next is in SeqNos(rx), so it is below next or in buf, contradicting 'next not in buf'. Measured traps: the no-loss clause MUST be in the frozen Receive and Snapshot ensures, or RunAll cannot be proved from their contracts. Writing coverage as `exists k :: ... rx[k].seqNo == s` gives a no-trigger warning, so the spec uses `function SeqNos(rx): set<nat>`. `old(log)` on a ghost const warns. Valid() is too strong inside the drain loop.

#### H114 · Escrow refunds under re-entrant interleavings

`escrow_reentrancy_exactly_once` · hard · 45-75 min

- **Spec:** An auction escrow holds deposits init: seq<nat>. Each payout is two steps: `Begin(i)` (check and effect: move owed[i] into flight[i] when flight[i] == 0) and `Send(i)` (interaction: pay flight[i] out of bal into recv[i]). An adversarial schedule seq<Step> interleaves the steps arbitrarily, which is how re-entrancy is modeled. The frozen state is S(owed, flight, recv, bal); Exec is the frozen checks-effects-interactions step and Run the frozen fold, both starting from Init(init) = S(init, zeros, zeros, Sum(init)). Prove `lemma Main(init, sched)`: for s := Run(Init(init), sched), Sum(s.recv) + s.bal == Sum(init), s.recv[k] <= init[k], and exactly once: s.recv[k] == init[k] ==> s.owed[k] == 0 && s.flight[k] == 0. For the frozen vulnerable ExecBad (pays before zeroing owed) and its fold RunBad, prove `lemma Exploit() ensures exists sched :: RunBad(V([5, 5], [0, 0], [0, 0], 10), sched).recv[0] > 5`.
- **Constructs:** learner-designed inductive invariant over an interleaving model, sum-update and pointwise-sum lemmas, induction over schedules, existential witness by computation
- **Milestones:**
  1. predicate Inv(init, s): equal lengths, per-party owed[k] + flight[k] + recv[k] == init[k], and bal == Sum(owed) + Sum(flight)
  2. lemma StepInv(init, s, st) requires Inv(init, s) ensures Inv(init, Exec(s, st))
  3. lemma Sum3(a, b, c, d): pointwise a[k] + b[k] + c[k] == d[k] ==> Sum(a) + Sum(b) + Sum(c) == Sum(d)
  4. lemma Exploit with the witness [Begin(0), Begin(0)]
- **Notes:** Solution path: reviewer probe r6 verified Inv, StepInv (three SumUpdate calls), RunInv, Sum3 (a 1-line snoc induction), Zeros, Main and the existential exploit with an asserted literal witness (23 verified at 5M). The creative step is Inv. The draft's spec lacked Init and the Sum3 step that the top-level identity needs. This is not an EVM model: only checks-effects-interactions ordering against re-entry. It reuses SumUpdate from erc20_supply_conservation; the lesson is interleaving safety.

#### H115 · Market maker against an adversarial market

`market_making_capstone` · hard · 45-90 min

- **Spec:** A market maker's frozen state is St(pos, cash, bid, bidOld, ask, askOld: Option<Quote(px, leaves)>, killed, fills: seq<Fill>), with constants L := 10, Q := 3 and MAXLOSS := 50. Events are Tick(mid), Filled(side, slot, qty) and CancelAck(side). In the frozen exchange model, a fill never exceeds its slot's leaves and executes at the slot's price. An Old slot is a quote whose cancel is in flight and can still fill (the race); CancelAck clears it. The learner writes `function OnTick(s, mid)`, held to these frozen lemmas. TickKeeps: no resting quote vanishes; a Live quote either stays or moves to a free Old slot; Old quotes are untouched; pos, cash and fills do not change. TickKill: killed is sticky and is set when cash + pos*mid < -MAXLOSS; once killed, no new quote is placed. TickMax: when not killed and the side's Old slot is free, a side with room = L - pos - Lv(bid) > 0 whose new price mid-1 does not cross our own asks gets exactly Some(Quote(mid-1, min(Q, room))), and symmetrically for asks at mid+1. Finally, prove `lemma RunSafe(es)`: Run(S0, es) is Safe for every es. Safe means -L <= pos <= L; pos + Lv(bid) + Lv(bidOld) <= L and pos - Lv(ask) - Lv(askOld) >= -L (worst-case exposure); no self-cross between any of our bids and asks across all four slots; and the books balance (pos == SPos(fills), cash == SCash(fills)).
- **Constructs:** strategy design under a frozen exchange model, exposure-based risk invariant, per-case step lemmas, ledger-from-fills identity, induction over adversarial event sequences
- **Milestones:**
  1. lemma SumsAppend(fs, f): SPos and SCash of fs + [f] in terms of fs
  2. lemmas FillBidLive / FillBidOld / FillAskLive / FillAskOld: Safe(s) ==> Safe(DoFill(s, side, slot, q)), one per case
  3. lemma TickSafe(s, mid) requires Safe(s) ensures Safe(OnTick(s, mid))
  4. lemma RunSafe(es) by induction on es, matching on the last event
- **Notes:** Reshaped: the draft's Safe clause 'killed ==> no Live quotes' cannot hold with one cancel slot per side. The draft's probe OnTick met it by DROPPING a live bid when killed with bidOld busy, so an order still resting at the exchange vanished from the model and its exposure was hidden. The revised spec replaces that clause with TickKeeps and TickKill. Solution path: reviewer probe r5 (19 verified at 5M). A 15-line OnTick with a clamping `Size(room): nat`; TickSafe, TickKeeps, TickKill and TickMax then need no hints; each fill lemma needs 5 field asserts plus SumsAppend; RunSafe is a match. Measured traps: a single FillSafe lemma over all 4 cases TIMES OUT (p8_mm), so the milestones split it; write `-(q as int)` for nat negation; Size must clamp negative room or the Quote leaves field fails the nat subset check. The capstone combines position limits, self-cross prevention, the fill/cancel race, the kill switch and ledger balance.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Toolchain version and sanity | yes | `.toolchain/dafny/dafny --version` -> 4.11.0+fcb2042d. sanity.dfy (`lemma Bad(x: int) ensures x * x > 0 {}`) gives 0 verified, 1 error, so the probes really verify. |
| Checker limits (reviewer re-check) | yes | tools/check.py line 48: `DAFNY_RLIMIT = {"learner": 10_000_000, "strict": 5_000_000}`. Solutions must pass at 5M. The reviewer re-ran every passing draft probe at `--resource-limit 5000000 --cores 2`: p1, p2b, p3b, p4, p5, p6, p7, p8c, p9, p10, p11, p12, p13 and p15b all verify with 0 errors at 5M. |
| Integer div/mod by a const divisor (tick rounding) | yes | p1_basics.dfy: `const TICK := 5; method RoundBuy(p: int) returns (r: int) ensures r % TICK == 0 && r <= p < r + TICK { r := p - p % TICK; }` verified with no hints (10 verified, also at 5M). |
| Price-time priority pairwise predicate + multiset insertion | yes | p1_basics.dfy InsertBid: `ensures BidSorted(r) ensures multiset(r) == multiset(s) + multiset{o}`, using a scan loop and `assert s == s[..i] + s[i..];`. 10 verified at 5M. |
| Nonlinear floor division + FIFO remainder clause (pro-rata) | yes | Reviewer probe r1_prorata_fifo.dfy added `ensures forall i, j :: 0 <= i < j < \|q\| && a[j] > F * q[j] / Sum(q) ==> a[i] == q[i]` to p2b's ProRata. With one extra loop invariant `forall k, j :: 0 <= k < j < i && a[j] > b[j] ==> a[k] == q[k]` (b is a ghost copy of the base allocation), 12 verified at 5M. The draft's p2b did not state this clause. |
| FIFO lot accounting with px*qty; mark-to-market lemma not automatic | yes | p3b.dfy Sell: 5 verified (traps: write `var rem: nat := q`, and keep a positive-lot invariant). Reviewer probe r8_mtm.dfy: `lemma MTM(...) requires cash == realized - Cost(l) ensures cash + Pos(l) * M == realized + Unreal(l, M) {}` FAILS with an empty body even with auto-induction on (nonlinear), so MarkToMarket really needs an induction lemma. |
| Order-independent max-merge of reports (witness via :\|) | yes | p4_fix.dfy: ApplyChar, MaxCumIsMax (explicit `var r :\| r in rs[1..] && r.cumQty == MaxCum(rs[1..])`), PermSame and Reorder: 7 verified at 5M. |
| Gap-detecting feed handler against a ghost log | yes | p5_feed.dfy: `ensures !gap ==> book == Replay(log[..next - 1])` with `assert log[..next][..next-1] == log[..next-1];`: 5 verified. |
| Class with ghost const log, reorder buffer, Snapshot with map comprehension, RunAll completeness | yes | Reviewer probe r4_recover_all.dfy extends p6 with Snapshot (`buf := map t \| t in buf && t > s :: buf[t];` then a drain loop) and RunAll. It verifies (12 verified at 5M) ONLY after Receive and Snapshot also ensure `forall t :: t in old(buf) ==> t < next \|\| t in buf`. Without that clause the RunAll invariant is not maintained. A coverage precondition written `exists k :: ... rx[k].seqNo == s` gives a no-trigger WARNING (an error for the checker); `s in SeqNos(rx)` with `function SeqNos(rx) : set<nat> { set k \| 0 <= k < \|rx\| :: rx[k].seqNo }` fixes it. |
| Escrow interleaving model: invariant, sum identity, existential exploit | yes | Reviewer probe r6_escrow.dfy: p7 plus `lemma Sum3` (pointwise a+b+c==d ==> sums add, a 1-line induction), `Zeros(n)` for `Sum(seq(n, _ => 0)) == 0`, `Main` (Sum(recv) + bal == Sum(init), recv[k] <= init[k], exactly-once clause), and `ExploitExists() ensures exists sched :: RunBad(V([5,5],[0,0],[0,0],10), sched).recv[0] > 5` with witness `[Begin(0), Begin(0)]` asserted: 23 verified at 5M. |
| Market-maker capstone, revised (orders never vanish; kill = no new quotes) | yes | Reviewer probe r5_mm.dfy, with a revised OnTick (cancel live quotes only into a free Old slot, `function Size(room: int): nat` clamps the size, no new quote when killed). TickSafe, TickKeeps (no resting quote vanishes on a tick), TickKill (sticky; t.killed ==> t.bid.None? \|\| t.bid == s.bid) and TickMax (maximal size when the room allows) ALL verify with empty bodies. FillBidLive, FillBidOld, FillAskLive and FillAskOld each need 5 field asserts plus SumsAppend; RunSafe with a match: 19 verified at 5M. The draft's p8c OnTick dropped a live quote when killed with the Old slot busy (unsound model). p8_mm's single FillSafe lemma times out (re-run: 12 verified, 1 time out). |
| Matching sweep with prefix-fill priority and break | yes | p9_match.dfy MatchBuy: conservation `SumQ(asks) == SumQ(rest) + SumF(fills)`, `fills[i].id == asks[i].id`, all but the last fill full, using SumQSplit: 8 verified at 5M. Mixing && and \|\| without parentheses is a parse error. |
| Fixed-window throttle + kill latch | yes | p10_throttle.dfy Gate: `ensures forall w :: CountWin(acc, w) <= K` plus the latch: 10 verified at 5M (with ZeroAbove and DivMono lemmas and `var win: nat`). |
| map with tuple keys in a class (ERC-20 allowances) | yes | p11_misc.dfy Token.TransferFrom: `var allow: map<(nat, nat), nat>`, `ghost predicate Valid() reads this { supply == Sum(bal) }`, two SumUpdate calls: verified at 5M. |
| Call auction: lexicographic argmax, DemandPrefix, greedy price-priority allocation | yes | Reviewer probe r2_auction.dfy: Uncross with `predicate NoBetter(b, a, x, p)` over (Exec, -Imb, -price). The invariant `forall y :: lo <= y < x ==> NoBetter(b, a, y, p)` FAILS until the update branch proves transitivity explicitly: `forall y \| lo <= y < x ensures NoBetter(b, a, y, x) { assert NoBetter(b, a, y, p); }`. Allocate (Sum == v, f[i] == 0 for i >= k, price priority) needs `var rem: nat`. 9 verified at 5M. r3_demandprefix.dfy: `lemma {:induction false} DemandPrefix` (Demand(b, p) == SumQ(b[..k])) with `assert b[..k][1..] == b[1..][..k-1];`: 5 verified. |
| {:induction false} is needed for RunGood; race inside any history | yes | Reviewer probe r9_life_auto.dfy: RunGood WITHOUT the attribute verifies with an empty body (auto induction), so the attribute is required to make the lemma teach anything. RunSplit (`Run(o, a + b) == Run(Run(o, a), b)`) needs `assert (a + b)[1..] == a[1..] + b;` plus a base-case `assert a + b == b;`. RaceAnywhere (prefix p, then [Fill(q), Cancel] in either order, then any suffix) verifies with 4 RunSplit calls and the literal-seq fuel asserts: 5 verified at 5M. |
| Dedup over seq with a seen-set, map-valued fold | yes | p13_once.dfy Consume with separate PostAllSnoc and DedupSnoc lemmas: 7 verified at 5M (inlined, it timed out per the draft). |
| Iceberg FillHead probe under the checker's warnings-as-errors | **no** | Reviewer re-run of p14_iceberg.dfy: '6 verified, 0 errors' BUT 'Warning: unusual indentation in right-hand operand of ==> ... do you perhaps need parentheses?' (line 22), then 'Compilation failed because warnings were found and --allow-warnings is false'. The draft's 'ok' claim is wrong as stated. The fix is to parenthesize the multi-line ==> in the frozen ensures; the proof itself is fine. |
| LULD exact-halting monitor (existential witness + first-halt) | yes | Reviewer probe r7_luld.dfy: `predicate Expired(R, es, h) { exists k :: 0 <= k <= h && LimitRun(R, es, k, h) && es[h].t - es[k].t >= PAUSE }`, with ensures `haltAt.Some? ==> Expired(.., haltAt.v)` and `forall h :: Expired(.., h) ==> haltAt.Some? && haltAt.v <= h`. It verifies (12 verified at 5M) with a run-start Option<nat> variable, an `Ext` lemma (LimitRun(k, i) <==> LimitRun(k, i-1) && ...) called in a forall statement, and explicit `{:trigger LimitRun(R, es, k, i - 1)}` on the invariants. An unparenthesized multi-line ==> invariant gave the indentation warning. |
| Three-venue router (straight line) vs general N | yes | p15b_nms3.dfy RouteBuy3: no-trade-through ensures verified (2 verified at 5M). p15_nms.dfy (general-N argmin) still fails: 6 verified, 2 errors (termination), so the general version stays out. |

**Open questions for the topic pilot:**

- Medium count is 13, one over the target of about 12. The reviewer kept all 13 because each teaches a different rule. If one must go, cancel_replace_priority is the closest to price_time_priority_insert. LULD now has a stronger, exact spec and should stay.
- IDs: Dafny is frozen at 45/45/10 by DESIGN section 2. Should the 3 easy warm-ups go to E46-E48 flat in dafny/easy/, with medium and hard continuing at M46+ and H11+ inside dafny/<tier>/16_trading_systems_and_ledgers/? Or does the Dafny track adopt topic folders and 3-digit IDs like Lean v2? DESIGN needs a line about this before authoring.
- Should the 4 frozen channel models (FIFO, at-least-once, reorder+dup with no loss, loss+dup+reorder) be one shared CHANNELS block, copied verbatim into each card that uses one (exactly_once, feed gap, FIX, feed recovery)?
- limit_order_matching requires only the buy direction. Should the sell side be an optional guide exercise (recommended) or part of the spec?
- erc20_supply_conservation leaves out uint256 overflow. Should a bounded `newtype u256` variant join the bounded-integer problems (M29/M30) rather than this topic?
- cancel_replace_priority and the 3 easy warm-ups were not probed end to end (the risk is low: they use the same constructs as p1 and plain predicates). The author should probe the Without-append lemma before freezing.

<details><summary>Reviewer's changes to the draft</summary>

- Re-ran every draft probe at the checker's STRICT solution limit (5,000,000, from tools/check.py); the draft had probed only at 10M. All the passing probes still pass. Corrected the libraries text, which said the checker runs only 10M.
- features_checked: marked the iceberg probe as NOT passing the checker as written. p14 gives an 'unusual indentation' warning on its multi-line ==> ensures, and warnings are errors. Added a modeling rule to parenthesize multi-line ==> and mixed &&/||.
- Replaced the easy match_quantity, which is min() under another name (a duplicate of E03 and arithmetic in disguise), with pre_trade_risk_check: fat-finger size, tick grid, price collar and position limit as a predicate with test lemmas.
- order_lifecycle_over_events: the draft was a 1-line induction plus a literal-seq race (about 5 min). It now adds RunSplit and RaceAnywhere (the fill/cancel race inside any prefix and suffix). Probe r9 confirms that RunGood is automatic without {:induction false} and that the new lemmas verify.
- self_trade_prevention_sweep: added the CancelAggressor mode next to CancelResting, so the problem teaches the STP decision (who loses) and differs from the matching sweep. Updated the STP subset in the modeling rules.
- order_types: added Market orders (from the brief) and the clause that only PostOnly may reject.
- luld_price_bands: the draft spec allowed 'never halt'. It now uses frozen LimitRun/Expired predicates and an exact first-halt spec. Probe r7 shows it is feasible (Ext lemma, explicit triggers).
- fifo_lot_pnl: added a FIFO suffix clause (the draft did not rule out LIFO consumption) and {:induction false} on MarkToMarket. Probe r8 shows MarkToMarket is not automatic.
- exactly_once_ledger_posting: the draft's DedupSpec never used the Copies precondition. It is now `t in Dedup(s) <==> t in s` plus pairwise-distinct ids, which needs the no-alteration channel.
- pro_rata_allocation: probe r1 verifies the FIFO-remainder ensures, which the draft's p2b never stated, and records the extra invariant.
- call_auction_uncross: made the tie-break a frozen NoBetter predicate. Probes r2 and r3 verify the lexicographic argmax, which needs an explicit transitivity forall (a trap), Allocate and DemandPrefix.
- feed_recovery_reorder_buffer: probe r4 proves Snapshot and RunAll. It showed that the frozen Receive and Snapshot ensures MUST include a no-loss clause for buffered messages, and that coverage must be stated through SeqNos(rx) to avoid a no-trigger warning.
- escrow_reentrancy_exactly_once: added the frozen Init state, the Sum3 pointwise-sum milestone the top-level identity needs, and RunBad for the existential exploit. Probe r6 verifies all of it. Retimed to 45-75 min.
- market_making_capstone: removed the unsound Safe clause 'killed ==> no Live quotes'. The draft's OnTick met it by silently dropping a still-resting order. Replaced it with frozen TickKeeps (orders never vanish), TickKill (sticky, no new quotes) and TickMax lemmas. Probe r5 verifies the whole capstone at 5M. Retimed to 45-90 min.
- fix_report_reconciliation retimed to 30-60 min given its 40-line probe; made PrefixBounded a named lemma.
- Modeling rules: the sum direction is now chosen per problem (most probes are head-first, which contradicted the draft's 'snoc only' rule); added the 'orders never vanish' rule and the trigger rule; worded the 4 channel models identically.
- Duplicates checked against dafny/INDEX.md: no overlap beyond reused generic lemmas (SumQSplit is like M14 and is used as a milestone). No existing problems are absorbed.

</details>
