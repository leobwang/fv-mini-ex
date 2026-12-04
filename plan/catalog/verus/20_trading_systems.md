# Verus 20 · Trading systems

Catalog section for `verus/medium|hard/20_trading_systems/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (written by the topic pilot, BUILD_SPEC §8.1)

- **Shared names (copy them exactly as written).** `Side` uses the E140 form: `#[derive(Clone, Copy)] pub enum Side { Buy, Sell }`. It is passed by value, and patterns are always `Side::Buy` / `Side::Sell`. M240 re-declares it as a bare `enum Side` with no derive. Later problems use the E140 form, and M240 should be aligned with it. The Add Order names come from M240: `struct AddOrder { order_ref: u32, side: Side, shares: u32, price: u32 }`, `spec fn be(s: Seq<u8>) -> int` (recursion over `drop_last`, `* 256 + s.last()`) and `spec fn spec_decode(s: Seq<u8>) -> Option<AddOrder>` (side: `if s[5] == b'B' { Side::Buy } else { Side::Sell }` inside the validity guard). M241 and H134 copy these items word for word. Exec decoders take `(buf: &[u8], off: usize)` and ensure `off <= buf.len() ==> r == spec_decode(buf@.subrange(off as int, buf.len() as int))`.
- **Struct problems.** `&mut` handlers state their contracts with `old(x)`/`final(x)`. Spec helpers over int (for example `spec fn min(a: int, b: int)`) sit inside the spec region. Every ensures pins the exact result or new state, and each case of the GOAL is one clause `case ==> exact result`, as in E142.
- **State and channel model (not piloted yet).** Use hand-written `struct` + `spec fn wf`, with ghost fields `Ghost<Set<int>>` / `Ghost<Map<int, u64>>` (M242/H135). A/B handlers accept any `seq`. "Copies carry the same payload" is a frozen `requires`. The seqlock (H136) is a spec struct with `hist: Seq<Seq<int>>`, a step enum and a frozen `next`. There is no crash or leakage model in this topic.
- **File layout.** Header: `// ID | Title | time | constructs`, then GOAL, then GUIDE (the standard 3-line block). Then `use vstd::prelude::*;` (the only import), `verus! {`, `/* SKELETON · fn_name ... */`, `// BEGIN SPEC` … `// END SPEC`, the stub body `false // TODO` / `None // TODO`, and `} // verus!`. After that comes the HINTS block, H1–H3, where H3 is near-literal code. solution.rs is problem.rs plus a body with `// WHY:` comments. Helper exec fns go after the main fn, outside BEGIN/END SPEC (as in the M240 solution, `read_u32_be` placed after `decode_add_order`).
- **SKELETON.** Numbered steps, each ending with its right-aligned entry refs (`R1`, `R2 W1`). The block ends with `Checkpoints. With <wrong code>: "<Verus error>" on <clause>, ✘ <tree line>.` Each checkpoint must reproduce exactly; the learner confirmed all of M240's. Fixes the learner asked for:
  - Every SKELETON that suggests a helper fn adds one line: "helpers go below the function, outside BEGIN/END SPEC".
  - Do not write a helper's literal signature (`fn name(`) in the SKELETON, because a scripted edit can match it inside the comment. Name the helper in prose: "a helper read_u32_be(buf, i)".
- **The guide never uses the problem's objects.** It never contains Side, AddOrder, be, prices or order queues in its W entries. Placeholders used so far:
  - E140: a thermostat `enum Mode { Heat, Cool }` with temp/set.
  - E141: a record's offset/len, the grid `align`, a capacity `cap`.
  - E142: `struct Order { id, leaves }` (R entries) and a round-robin run queue of task ids (W1).
  - M240: `spec fn dec` (base-10 digits, same `drop_last` shape as `be`), and `struct Tick { up: bool, size: u32 }` with direction bytes b'U'/b'D' and `spec_tick`.
  - Later decoders reuse `dec`/`Tick`, or pick a new non-trading record.
- **Cheatsheet shape.** Sections in this order: "Assumed / New here", the "How to read an entry" table, then "Reading the verifier output" (error → meaning → fix, plus the tree-notation line). Then Part 1 with entries **Rk** (each saying "changes the goal / context / goal list", with a Placeholders line and an experiment table), W1 ("The exercise is W1 with …"), Traps, and a final `## Cheatsheet` table (Need | Write | Entry). Every row must pass `tools/guide_sync.py verus <ID>`.
- **Notation in the ✔/✘ trees.**
  - `old(x)` = parameter as passed.
  - `mut_ref_current`/`mut_ref_future` = `old`/`final`.
  - Option equality prints as `=~=`, variant first (`is Some`), then field by field (`r.0.price`).
  - `tmp%` = a temporary such as `buf.len()`.
  - New: `X.len%returns_clause_autospec()` means `X.len()`. Say so wherever spec_decode's tree is printed in full; the learner found it unclear.
- **Measured facts (checked on Verus).**
  - E142: `Vec::remove(0)` + `push` and the `subrange(1, n).push(x)` equality prove themselves, with an empty proof.
  - Exec `%` by a variable needs `d > 0` (from `requires`, or tested on the left of `&&`).
  - Widened `(b as u32) * const + …` is linear and proves without help. Multiplying before widening is a u8 overflow.
  - `subrange(a, b)[k] == s[a + k]` needs no proof.
  - Fuel for a `drop_last` fold over n bytes is n + 1 (`be` of 4 bytes: `reveal_with_fuel(be, 5)`; fuel 4 fails).
  - `reveal_with_fuel` inside an `if` branch, or inside an arm of `let x = if …`, ends with that branch. Put it at the top level of the body.
  - Under a failed `<==>` the ✘ marks are unreliable (every conjunct is marked). Checkpoints for `<==>` therefore name only the clause.
  - Bounds idiom: `if off > buf.len() || buf.len() - off < n { return None; }`. `off + n > buf.len()` gives an overflow error with ✘ `off + n < 4294967296` and ✘ `off + n < 18446744073709551616`.
- **Units.** E141 gives px in $0.0001 units. M240 gives price in "price units (in real ITCH $0.0001)". The catalog says "ticks". Each GOAL states its unit explicitly, and a price in ticks is called ticks.
- **Recurring traps for Traps sections.**
  - A boundary is part of the spec (`>=` vs `>`, `<=` vs `<`).
  - "Always reject" or "always None" must fail the pinned ensures.
  - An unknown byte must give None.
  - An unassigned `&mut` field keeps its old value.
  - Exec `-` can underflow.
  - A passing `assert` stays a known fact for the lines after it.
- **Time and difficulty.** M240 took the learner 10–15 min with 0 hints and 6 runs, matching its header. The W1 example plus the Cheatsheet table come close to a copy-paste solution. That is fine for the first medium. Later mediums should leave at least one step, such as a lemma call or an invariant clause, that W1 does not show verbatim.


**Scope:** Verus topic 20 (verus/medium|hard/20_trading_systems/, warm-ups in verus/easy/) teaches verified exec code for the parts of an electronic trading stack where a bug costs money right away: bounds-checked parsing of a named ITCH 5.0 / MoldUDP64 subset, A/B feed arbitration, seqlock publication of top of book (as a spec-level interleaving model), pre-trade risk gates and throttles, fixed-point tick, fee and allocation arithmetic, and the book and position data structures. It does not cover market-microstructure theory or PnL identities over probability spaces (Lean 24), the matching engine, auctions, the order state machine or double-entry/token ledgers (Dafny 16), real atomics (Verus 08), or generic encodings and protocol windows (Verus 10, 14). FIFO lot accounting (H7) is position-keeping, not a ledger, and stays here.

**Libraries and features:** vstd::prelude (Vec, slices &[u8], Seq, Set, Map, Option, Result, Ghost<T> fields); by (bit_vector) for shift-based big-endian assembly and byte extraction; by (nonlinear_arith); vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_bound, lemma_div_is_ordered, lemma_div_multiples_vanish, lemma_div_pos_is_pos}; vstd::arithmetic::mul::{lemma_mul_is_distributive_add, lemma_mul_inequality, lemma_mul_strict_inequality, lemma_mul_is_commutative}; vstd::set_lib::set_int_range; #[verifier::type_invariant] + use_type_invariant with pub closed spec observers; u64/u128/i64/i128 widening; checked_mul. State machines are hand-written (struct + step enum + init/next/safe spec fns), because verus_state_machines_macros::state_machine! is rejected under --no-cheating.

**Modeling rules** (every problem in this topic states these):

- Prices are integer ticks and quantities are integer shares or lots. Money is integer minor units (cents, or 1e-4 units for fees). No floats anywhere. Exec prices and quantities are bounded by 0xFFFF_FFFF in `requires`, so one product fits in u64 and a sum of products fits in u128. The learner proves each fit with nonlinear_arith or a vstd mul lemma.
- Time is an integer cycle counter `now: u64`. The clock is monotone (`requires now >= self.last`), and elapsed time is bounded in `requires` (now <= 2^40) so `rate * dt` cannot overflow.
- Wire formats are a NAMED, FROZEN subset of NASDAQ ITCH 5.0 carried in MoldUDP64. Every field is big-endian. Add Order 'A' is reduced to 14 bytes: [0] type, [1..5) order ref u32, [5] side b'B'/b'S', [6..10) shares u32, [10..14) price u32 in ticks. Order Cancel 'X' is reduced to 9 bytes: [0] type, [1..5) ref u32, [5..9) cancelled shares u32. A MoldUDP64 message block is a u16 length followed by that many payload bytes. The MoldUDP64 packet header is reduced to an 8-byte sequence number and a 2-byte message count, with no session field. The GOAL prints the byte table. spec_decode uses arithmetic (b0 * 2^24 + ...) and spec_encode uses `>>` and `as u8`, so the round-trip lemmas need bit_vector bridging.
- Feed channel model (frozen): two feeds, A and B, carry the same sequenced packets. Each feed delivers its packets in increasing sequence order and may drop any of them. A and B interleave arbitrarily. Both copies of a sequence number carry the same payload, stated as a frozen `requires` on the handler. There is no corruption at the arbitration layer, because parsing handles short or invalid buffers separately. The handlers accept ANY next seq, so the spec covers every interleaving.
- Exchange event model (frozen): fills and cancel acks for live orders arrive in any order. A fill may arrive after a cancel request but never after the cancel ack, and fill qty <= leaves. A fill that brings leaves to 0 frees the order. A cancel ack arrives only for a pending cancel. Fills cannot be rejected, so their handlers return `()` and take only these `requires`.
- Every handler's behavior is pinned by its ensures: an exact result (equality with a frozen spec fn or an `ok <==> condition` clause plus the exact new state), not only an invariant. 'Always reject', 'emit nothing' and 'declare everything lost' must fail.
- Concurrency (the seqlock) is a spec-level state machine. The state is a struct with a ghost history `hist: Seq<_>` of published quotes, steps are an enum, and `next(s, t, step)` is frozen. Safety is `Init => Inv`, `Inv && next => Inv'`, `Inv => Safe`. A seqlock with a frozen Inv verifies with empty proof bodies (probe), so the seqlock appears only as a hard problem in which the learner writes Inv. The frozen-wf mediums are struct problems such as the A/B arbiter. No atomics (those belong to topic 08).
- Fixed small instances first: a 4-word top of book (bid px, bid qty, ask px, ask qty), 8 order slots in the race-aware risk gate, a 16-level price ladder, a reorder window of W = 8, at most 64 resting orders in pro-rata, and at most 1024 book levels. General sizes appear only as bounded `requires` on lengths.
- Profitability is never a theorem. The theorems are limits (worst-case exposure, throttle rate, price bands), conservation (fills + residual == order, splits sum to the total), priority (price and time), no rounding leak, and the books balancing.
- Struct state carries its invariant either as a `spec fn wf(self)` that every method requires and ensures, or as #[verifier::type_invariant] where that construct is the lesson (worst_case_risk_reserve). With type_invariant, pub methods may mention only `pub closed spec fn` observers in their contracts, because a private field in a pub `requires` is rejected (probe).
- Rounding direction is part of the spec and is named in the GOAL: buy limits round down, sell limits round up, and fees round down with the remainder carried forward.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E140 | Does the order cross? | easy | 1-2 min |  |
| E141 | Tick and lot validation | easy | 1-3 min |  |
| E142 | Iceberg refresh goes to the back | easy | 2-3 min |  |
| M240 | Bounds-checked ITCH Add Order decode | medium | 10-15 min |  |
| M241 | Encode/decode identity for Add Order | medium | 15-20 min |  |
| M242 | A/B feed arbitration with immediate gap declaration | medium | 15-20 min |  |
| M243 | Round a limit price to ticks, by side | medium | 10-15 min |  |
| M244 | Fat-finger gate: size, price band, notional | medium | 10-15 min |  |
| M245 | Worst-case exposure reserve | medium | 15-20 min |  |
| M246 | Microprice lies between bid and ask | medium | 15-20 min |  |
| M247 | Fee accrual with remainder carry | medium | 15-20 min |  |
| M248 | Fill against one price level, time priority | medium | 15-20 min |  |
| M249 | Price ladder with a cached best bid | medium | 10-15 min |  |
| H134 | MoldUDP64 packet: parse, sequence numbers, round trip | hard | 1-2 h |  |
| H135 | A/B arbitration with a reorder window | hard | 1-2 h |  |
| H136 | Seqlock top of book: no torn quote | hard | 45-90 min |  |
| H137 | Risk gate under cancel/fill races | hard | 45-90 min |  |
| H138 | Pro-rata fill allocation with FIFO residual | hard | 1-2 h |  |
| H139 | FIFO position ledger: the books balance | hard | 1-2 h |  |

#### E140 · Does the order cross?

`side_crossing` · easy · 1-2 min

- **Spec:** Frozen `enum Side { Buy, Sell }`. `fn crosses(side: Side, limit: u64, best_bid: u64, best_ask: u64) -> (r: bool)` with `ensures r <==> match side { Side::Buy => limit >= best_ask, Side::Sell => limit <= best_bid }`. The GOAL defines an order as marketable when it would trade on arrival.
- **Constructs:** match on an enum in exec and spec code, the domain vocabulary (side, best bid/ask, limit)
- **Notes:** This is the topic's first warm-up and introduces Side, which later problems reuse. The stub body `false // TODO` fails.

#### E141 · Tick and lot validation

`tick_lot_validation` · easy · 1-3 min

- **Spec:** `fn valid_order(px: u64, qty: u64, tick: u64, lot: u64, max_qty: u64) -> (r: bool)` with `requires tick > 0, lot > 0` and `ensures r <==> (px > 0 && px % tick == 0 && qty > 0 && qty % lot == 0 && qty <= max_qty)`. The GOAL defines the tick (minimum price increment) and the lot (minimum quantity increment).
- **Constructs:** `%` with a variable divisor (the exec division-by-zero goal is discharged by requires), a conjunction of venue rules
- **Notes:** The guide shows the 'possible division by zero' error when `requires tick > 0` is removed in a guide copy (the spec copy is frozen).

#### E142 · Iceberg refresh goes to the back

`iceberg_replenish` · easy · 2-3 min

- **Spec:** Frozen `struct Iceberg { id: u64, displayed: u64, hidden: u64, peak: u64 }`. `fn on_fill(ice: &mut Iceberg, queue: &mut Vec<u64>, q: u64) -> (done: bool)` requires 0 < displayed <= peak, queue.len() > 0, queue[0] == id and 0 < q <= displayed. It ensures id and peak are unchanged and leaves are conserved (displayed' + hidden' == displayed + hidden - q). If q < displayed, then !done and the queue is unchanged. If q == displayed and hidden > 0, then !done, displayed' == min(peak, hidden) and queue' == queue[1..].push(id). If q == displayed and hidden == 0, then done and queue' == queue[1..]. When !done, 0 < displayed' <= peak.
- **Constructs:** Vec::remove(0) + push specs (re-queueing), with a three-way case split as straight-line code
- **Notes:** Moved from medium to easy. Probe r01 verifies the body with no proof at all, so it is one construct applied once. The GOAL defines an iceberg (hidden reserve, displayed peak) and the venue rule that a refresh gets a new time priority. The spec rules out keeping priority on refresh.

#### M240 · Bounds-checked ITCH Add Order decode

`itch_add_order_decode` · medium · 10-15 min

- **Spec:** Frozen `struct AddOrder { order_ref: u32, side: Side, shares: u32, price: u32 }` and `spec fn spec_decode(s: Seq<u8>) -> Option<AddOrder>`. spec_decode returns Some exactly when `s.len() >= 14`, `s[0] == b'A'` and `s[5]` is b'B' or b'S'. Its fields come from the frozen 14-byte big-endian layout, written arithmetically (b0 * 2^24 + b1 * 2^16 + b2 * 2^8 + b3): ref [1..5), shares [6..10), price [10..14). `fn decode_add_order(buf: &[u8], off: usize) -> (r: Option<AddOrder>)` ensures `off > buf.len() ==> r is None` and `off <= buf.len() ==> r == spec_decode(buf@.subrange(off as int, buf.len() as int))`.
- **Constructs:** slice bounds checks without usize overflow, u32 big-endian assembly (constant multiplication or bit_vector), Option of a struct, subrange indexing (buf@.subrange(off, ..)[k] == buf@[off + k])
- **Notes:** Traps: `off + 14` can overflow usize (use `buf.len() - off < 14`), and an unknown side byte or type byte must give None. The ensures is an equality with the frozen decoder, so returning None everywhere fails. The GOAL names the subset 'ITCH 5.0 Add Order (no MPID), reduced to a u32 order ref, with no stock locate, tracking number or timestamp'. The u32 sum written with `*` constants may need the learner to bound each term (linear, automatic) or use the bit_vector route.

#### M241 · Encode/decode identity for Add Order

`add_order_round_trip` · medium · 15-20 min

- **Spec:** Using the frozen arithmetic spec_decode (the same 14-byte layout) and a frozen `spec fn spec_encode(m: AddOrder) -> Seq<u8>` (14 bytes built with `>>` and `as u8`): `fn encode_add_order(m: &AddOrder, out: &mut Vec<u8>)` ensures `final(out)@ == old(out)@ + spec_encode(*m)`. The learner proves `proof fn decode_encode(m: AddOrder) ensures spec_decode(spec_encode(m)) == Some(m)` and `proof fn encode_decode(s: Seq<u8>) requires s.len() == 14, spec_decode(s) is Some ensures spec_encode(spec_decode(s).unwrap()) == s`.
- **Constructs:** bit_vector round trip in both directions (shift-extracted bytes vs arithmetic assembly), =~= on Seq<u8>, Vec push loop or 14 pushes, proof fns about frozen spec fns
- **Notes:** Both directions are required, so a constant or lossy encoder fails. Because spec_decode is arithmetic and spec_encode uses shifts, bit_vector bridging is necessary (draft probe p06 has the byte facts). The side byte needs a case split. The guide uses a different message (a 2-field u16 quote) as its placeholder. hard itch_packet_parse repeats this technique for the Cancel message, so its milestone 1 may copy this proof.

#### M242 · A/B feed arbitration with immediate gap declaration

`ab_feed_arbitration` · medium · 15-20 min

- **Spec:** Frozen `struct Arbiter { next: u64, out: Vec<u64>, recv: Ghost<Set<int>>, lost: Ghost<Set<int>> }` and a frozen `spec fn wf`. In wf: out is strictly increasing and every element is < next and in recv; every received seq is < next; every k in [0, next) is in lost exactly when it is not in out; lost ⊆ [0, next). `fn on_packet(&mut self, seq: u64) -> (a: Action)` requires wf and `seq < u64::MAX`. It ensures wf, recv' == recv ∪ {seq}, and the frozen policy. Emit when seq == next (out' == out.push(seq), next' == seq + 1). Dup when seq < next (state unchanged except recv). Gap{lo: next, hi: seq} when seq > next: lost' == lost ∪ [next, seq), every k in [next, seq) was not in old recv (nothing received is ever declared lost), seq is emitted, and next' == seq + 1.
- **Constructs:** ghost Set fields updated in proof blocks, vstd::set_lib::set_int_range, assert forall .. implies .. by with choose witnesses on Seq::contains, &mut self struct with a frozen wf
- **Notes:** The channel model is as in the modeling rules: on_packet accepts any seq, so every A/B interleaving is covered. The draft's wf is strengthened with 'every received seq < next', which proves the new 'declared lost => not received' ensures in the Gap branch. A late copy of a lost seq is a Dup: the data is gone, and the GOAL says so. The policy ensures pin next' and out', so emitting nothing fails. Draft probe p09 verified the Emit and Gap branches.

#### M243 · Round a limit price to ticks, by side

`tick_rounding_by_side` · medium · 10-15 min

- **Spec:** `fn to_ticks(px: u64, tick: u64, side: Side) -> (t: u64)` with `requires tick > 0`. For Buy it ensures `t * tick <= px < (t + 1) * tick` over int (round down: never pay above the client's limit). For Sell it ensures `(t - 1) * tick < px <= t * tick` over int (round up: never sell below it). For both sides it ensures `px % tick == 0 ==> t * tick == px` (grid prices round-trip exactly, with no leak).
- **Constructs:** exec / and % with a variable divisor, lemma_fundamental_div_mod, lemma_mod_bound, nonlinear_arith for (t+1)*tick, overflow-safe round-up
- **Notes:** Probe r01 confirms it is not automatic: `px / tick` fails both Buy bounds without lemmas. Trap: the round-up formula `(px + tick - 1) / tick` overflows, and `px / tick + 1` gives an overflow error unless the learner shows px / tick < u64::MAX when px % tick != 0 (tick >= 2 in that case). The ensures are over int, so `(t - 1)` is safe.

#### M244 · Fat-finger gate: size, price band, notional

`fat_finger_gate` · medium · 10-15 min

- **Spec:** `fn gate(px: u64, qty: u64, ref_px: u64, band_bps: u64, max_qty: u64, max_notional: u64) -> (r: Result<(), Reject>)` requires px, qty, ref_px <= 0xFFFF_FFFF, ref_px > 0 and band_bps <= 10_000. It ensures `r == spec_gate(..)`, where the frozen spec_gate is over int with a fixed reject priority: Size (qty == 0 or qty > max_qty), then Band (|px - ref_px| * 10_000 > band_bps * ref_px, the band in basis points), then Notional (px * qty > max_notional), and otherwise Ok(()).
- **Constructs:** Result with an error enum, spec absolute distance, nonlinear_arith proofs that each product fits in u64, matching exec machine arithmetic to an int spec
- **Notes:** Probe r01: `band * r` and `px * qty` give possible-overflow errors without nonlinear facts; `d * 10000` (a literal) does not. Trap: |px - ref| in u64 underflows unless you branch. The priority order is frozen, so returning the wrong reason fails. The GOAL defines a basis point as 1/10_000 and names this a pre-trade 'fat-finger' check.

#### M245 · Worst-case exposure reserve

`worst_case_risk_reserve` · medium · 15-20 min

- **Spec:** Frozen `struct RiskGate { position: i64, open_buys: u64, open_sells: u64, max_long: u64, max_short: u64 }` with private fields. Its #[verifier::type_invariant] is `max_long, max_short <= 1e9`, `position + open_buys <= max_long` and `position - open_sells >= -max_short` (over int). Public contracts use pub closed spec observers (position(), open_buys(), open_sells(), max_long(), max_short()). `try_reserve(&mut self, side: Side, qty: u64) -> (ok: bool)` requires qty <= 1e9. It ensures `ok <==>` the worst case after reserving stays within that side's limit (Buy: position + open_buys + qty <= max_long; Sell: position - open_sells - qty >= -max_short). If ok, qty is added to that side's open total; otherwise nothing changes. `on_fill(&mut self, side, qty)` requires qty <= that side's open total and moves qty from open into position (Buy +, Sell -). `on_cancel(&mut self, side, qty)` has the same requires and releases qty.
- **Constructs:** #[verifier::type_invariant], use_type_invariant(&*self), pub closed spec observers, &mut self, mixed i64/u64 arithmetic via i128 widening
- **Notes:** Risk is counted as if every open order fills (worst-case fills). The lesson is that on_fill keeps worst-case exposure unchanged, so it needs no check. Probe r02 confirmed the mechanics, and that a private field in a pub `requires` is rejected ('field expression for an opaque datatype'), hence the observers. Trap: the 'room' computation mixes signs; use i128. The derived bounds (|position| <= 1e9, open totals <= 2e9) come from the invariant and need no extra clauses. hard risk_gate_cancel_fill_race extends this to per-order slots.

#### M246 · Microprice lies between bid and ask

`microprice_between_quotes` · medium · 15-20 min

- **Spec:** `fn microprice(bid: u64, ask: u64, bid_qty: u64, ask_qty: u64) -> (m: u64)` requires bid <= ask, all four <= 0xFFFF_FFFF and bid_qty + ask_qty > 0. It ensures `m == (bid * ask_qty + ask * bid_qty) / (bid_qty + ask_qty)` (floor, over int) and `bid <= m <= ask`. The GOAL defines the microprice as the size-weighted mid: a larger bid queue pulls it toward the ask.
- **Constructs:** u128 accumulation (the numerator reaches about 2^65), nonlinear_arith, lemma_div_is_ordered, lemma_div_multiples_vanish, a narrowing cast proved to fit
- **Notes:** The equality pins m, and the bound is the theorem, which a quote-publishing system relies on. Draft probe p03 proved it with 2 nonlinear asserts and 4 lemma calls. Without the bound, `m as u64` has an unknown value, so the equality cannot be proved. Shares the u128/nonlinear toolkit with fat_finger_gate, but the new content is division monotonicity.

#### M247 · Fee accrual with remainder carry

`fee_accrual_with_carry` · medium · 15-20 min

- **Spec:** `fn accrue(fills: &Vec<(u32, u32)>, bps: u64) -> (fees: Vec<u64>)`, where each fill is (price in cents, qty). It requires bps <= 10_000 and fills.len() <= 1_000_000. It ensures fees.len() == fills.len() and, for every prefix length 0 <= i <= n, `sum(fees@.subrange(0, i)) == (bps * notional(fills@.subrange(0, i))) / 10_000`. Here notional = Σ px*qty, and both sums are frozen recursive spec fns over drop_last. So every prefix of charges is the floor of the exact fee accrued so far: it never over-charges and never leaks a whole cent.
- **Constructs:** accumulator invariant (charged * 10_000 + carry == exact, carry < 10_000), recursive sum specs with drop_last, division by a literal (automatic) vs bps*notional (nonlinear), u128 accumulators
- **Notes:** The prefix-floor ensures pins every fee, so charging everything on the last fill fails. Solution shape: keep `exact = bps * notional_prefix` in u128 (at most about 2^98), and emit fee_i = exact / 10_000 - charged, which fits u64 because px*qty < 2^64 and bps/10_000 <= 1. The distinct lesson vs pro-rata: a running carry over time, not a split of one total.

#### M248 · Fill against one price level, time priority

`fifo_level_fill` · medium · 15-20 min

- **Spec:** `fn fill_level(resting: &Vec<u32>, q: u64) -> (r: (Vec<u32>, Vec<u32>))` requires every resting qty > 0 and resting.len() <= 1_000_000. It returns (fills, rest) and ensures, with k = fills.len(): Σ fills == min(q, Σ resting); k <= resting.len(); every fill is > 0; fills[i] == resting[i] for all 0 <= i < k - 1; if k > 0 then fills[k-1] <= resting[k-1] (time priority: an order fills only after every earlier order is fully filled); rest == (if k > 0 && fills[k-1] < resting[k-1] { seq![resting[k-1] - fills[k-1]] } else { seq![] }) + resting[k..]; and Σ fills + Σ rest == Σ resting.
- **Constructs:** loop producing two Vecs, recursive sum spec + push/subrange lemma, min, case split on a partial vs full last fill
- **Notes:** The spec rules out pro-rata and skipping the front order, and it pins rest exactly (the draft only described it in words). Trap: an off-by-one on the partial order, and the `k - 1` index when fills is empty (guard it with `k > 0` over int). fifo_position_ledger reuses this front-consumption pattern.

#### M249 · Price ladder with a cached best bid

`price_ladder_best_bid` · medium · 10-15 min

- **Spec:** Frozen `struct Ladder { qty: Vec<u64>, best: Option<usize> }`: 16 levels, index = ticks above a base price. Frozen wf: qty.len() == 16; `best == Some(i) ==> i < 16 && qty[i] > 0 && forall j: i < j < 16 ==> qty[j] == 0`; `best is None ==> forall j < 16: qty[j] == 0`. `fn update(&mut self, level: usize, new_qty: u64)` requires wf and level < 16, and ensures qty'@ == qty@.update(level, new_qty) and wf. Since wf determines best uniquely (the highest nonzero level), the cache is pinned.
- **Constructs:** Vec::set, an Option<usize> cache, a downward rescan loop with an invariant, struct wf, usize/int index arithmetic
- **Notes:** A fixed 16-level instance, as used by array-based HFT books. Traps: emptying the best level must rescan downward, and the scan's decreases must stay >= 0 at index 0 (scan with `i` from best and stop at 0, or count down a `j = i + 1`). A fresh nonzero level above the best must move the best up. Distinct from price_level_book: a fixed array with a cache vs a sorted sparse Vec with a Map view.

#### H134 · MoldUDP64 packet: parse, sequence numbers, round trip

`itch_packet_parse` · hard · 1-2 h

- **Spec:** Frozen `enum Msg { Add(AddOrder), Cancel { order_ref: u32, shares: u32 } }`, frozen spec_decode_msg / spec_encode_msg (14-byte 'A', 9-byte 'X', as in the modeling rules) and the reduced MoldUDP64 header (8-byte big-endian seq, 2-byte big-endian count). The frozen `spec fn parse_blocks(s: Seq<u8>) -> Option<Seq<Msg>>` (decreases s.len()) works as follows. Empty input gives Some([]). Otherwise it reads a u16 block length L and returns None if fewer than 2 + L bytes remain or if the payload does not decode at exactly length L (a 9-byte 'X' with L == 14 is rejected); else it recurses on the rest. The frozen `spec fn parse_packet(s) -> Option<(u64, Seq<Msg>)>` requires len >= 10 and that the blocks parse with exactly `count` messages. The learner implements `fn parse(buf: &[u8]) -> (r: Option<Vec<(u64, Msg)>>)`, which ensures `r is Some <==> parse_packet(buf@) is Some` and, when Some, `r@[i] == (seq + i, ms[i])` for every i (MoldUDP64 numbers messages implicitly from the header seq; requires seq + count <= u64::MAX via a frozen `requires` or a None result, which the GOAL fixes). The learner also proves `proof fn round_trip(seq: u64, ms: Seq<Msg>) requires ms.len() <= 0xFFFF ensures parse_packet(encode_packet(seq, ms)) == Some((seq, ms))` over the frozen spec encode_packet (header + be16(len) + payload per message).
- **Constructs:** recursive spec parser on Seq<u8> with decreases, a framing lemma over concatenation, induction on Seq<Msg>, an exec loop over an offset with a 'parsed prefix ++ parse(rest)' invariant, implicit sequence numbering, bit_vector or constant-multiply per field (u16, u32, u64)
- **Milestones:**
  1. proof fn msg_round_trip(m: Msg) ensures spec_decode_msg(spec_encode_msg(m)) == Some(m) (the technique of add_order_round_trip, now for both message types)
  2. proof fn frame_lemma(m: Msg, rest: Seq<u8>) ensures parse_blocks(block(m) + rest) == match parse_blocks(rest) { Some(t) => Some(seq![m] + t), None => None }
  3. loop invariant for parse: parse_blocks(body) == (match parse_blocks(body.subrange(off, len)) { Some(t) => Some(acc_msgs + t), None => None }) && acc@[i] == (seq + i, acc_msgs[i])
  4. proof fn round_trip by induction on ms using frame_lemma, plus the header bytes
- **Notes:** Reshaped from the draft. Added the reduced MoldUDP64 header with implicit sequence numbers and the count check (domain content the draft's generic framing lacked). Dropped the exec encode loop to keep the 2 h budget; encode stays a frozen spec fn used by round_trip. Solution path: milestone 1 per field, milestone 2 by unfolding parse_blocks once with `=~=` on subranges of the concatenation, then round_trip by induction, and the exec parse loop carries milestone 3. Traps: `2 + L` and the offset in usize; the 8-byte seq read. The GOAL names the ITCH 5.0 / MoldUDP64 subset (no session field, no heartbeat or end-of-session count values).

#### H135 · A/B arbitration with a reorder window

`ab_arbitration_reorder_window` · hard · 1-2 h

- **Spec:** This extends ab_feed_arbitration with an 8-slot window. Frozen `struct Arbiter { next: u64, slots: Vec<Option<u64>>, out: Vec<(u64, u64)>, recv: Ghost<Map<int, u64>>, lost: Ghost<Set<int>> }`; slot s % 8 holds the payload of a buffered seq s with next < s < next + 8. `fn on_packet(&mut self, seq: u64, payload: u64) -> (a: Action)` requires the learner's wf, seq < 2^62, and `recv.dom().contains(seq) ==> recv[seq] == payload` (A and B carry identical copies). It ensures recv' == recv.insert(seq, payload) and the frozen policy: Dup iff seq < next or seq is already buffered; otherwise the front is slid to at least max(next, seq - 7), emitting each buffered seq it passes and declaring each missing one lost, and then drained while the front seq is buffered. Frozen ensures pin this: next' >= next, seq < next' + 8, lost' \ lost ⊆ [next, seq - 7) (only window-forced losses), and next' is not in recv' (the front is drained). The learner's wf must imply the frozen `spec fn safe`: out seqs strictly increasing with each payload == recv[seq]; [0, next) partitioned into emitted seqs and lost; the buffered slots are exactly the received, not yet emitted seqs in (next, next + 8).
- **Constructs:** Vec<Option<_>> ring indexed by seq % 8 (constant modulus, linear), ghost Map + Set, a helper exec fn with its own contract used inside two loops, a window invariant the learner writes
- **Milestones:**
  1. proof fn slot_unique(next: int, s: int, t: int) requires next <= s < t < next + 8 ensures s % 8 != t % 8
  2. fn advance_front(&mut self) requires wf, next < 2^62, ensures wf and next' == next + 1: emits the buffered front seq or declares it lost (the single step both loops use)
  3. drain/slide loop invariant: wf && next only increases && every loss so far is < seq - 7
  4. proof fn wf_implies_safe
- **Notes:** Fixed from the draft. The draft did not pin next', so jumping next past the window (M3's immediate-gap policy) would satisfy safety and defeat the window. The 'only forced losses' and 'front drained' ensures rule that out, and the drain after the slide is now explicit. Solution path: prove advance_front once (a case split on slots[next % 8] plus slot_unique); the slide is a loop of advance_front calls until next >= seq - 7, and the drain is a loop while slots[next % 8] is Some (bounded by 8). The frozen payload-consistency requires encodes the channel model. Hard per BUILD_SPEC §3.7: the learner writes wf.

#### H136 · Seqlock top of book: no torn quote

`seqlock_top_of_book` · hard · 45-90 min

- **Spec:** Frozen spec state machine: struct S has seq: nat; words: Seq<int> (len 4: bid px, bid qty, ask px, ask qty); the writer's pc, word index wi and pending quote pend; the reader's pc, word index ri, snapshot s1 and got: Seq<int>; and a ghost hist: Seq<Seq<int>> of published quotes. init: seq == 0, both pcs idle, hist == [words]. The frozen steps are WBegin(q) (seq += 1, pend := q, |q| == 4), WWord (words[wi] := pend[wi], wi += 1), WEnd (after 4 words: seq += 1, hist.push(pend)), RBegin (s1 := seq, got := []), RWord (got.push(words[ri])), and RRetry (after 4 words, when seq != s1 or s1 is odd), interleaved arbitrarily by `next(s, t, step)`. The learner writes the body of `spec fn inv(s: S) -> bool` (stub `true // TODO`) and proves `inv_init (init(s) ==> inv(s))`, `inv_step (inv(s) && next(s, t, st) ==> inv(t))` and `inv_safe (inv(s) ==> safe(s))`. safe: a reader that has read all 4 words with seq == s1 and s1 even holds `s1 / 2 < hist.len() && got == hist[s1 / 2]`, a quote that was actually published, never a mix of two.
- **Constructs:** hand-written spec state machine (struct-update syntax, step enum), inductive invariant discovery, a quantified invariant over word indices, =~= on Seq<int>, ghost history
- **Milestones:**
  1. writer-only conjuncts: hist.len() >= 1, seq == 2 * (hist.len() - 1) + (writer busy ? 1 : 0), writer idle ==> words == hist.last(), writer busy ==> words[0..wi) == pend[0..wi)
  2. reader monotonicity: reader active ==> s1 <= seq && got.len() == ri
  3. reader clause: reader active && s1 == seq && s1 even ==> writer idle && got == words.subrange(0, ri)
  4. optional: proof fn torn_without_odd_phase(): in a frozen buggy variant where WBegin does not bump seq, build concrete states reachable by explicit steps with !safe
- **Notes:** Hard only: probe p04 shows that with a frozen inv the three proofs verify with EMPTY bodies, so a medium version would be trivial. The whole lesson is finding inv. Probe p08 verified this exact model with about 8 conjuncts, plus `assert(t.got =~= t.words.subrange(..))` in RWord and `assert(s.words =~= s.pend)` in WEnd. Solution path: the milestones conjoined are inv. init ==> inv rules out inv = false, and inv ==> safe rules out inv = true. state_machine! is rejected under --no-cheating. Real atomics are topic 08.

#### H137 · Risk gate under cancel/fill races

`risk_gate_cancel_fill_race` · hard · 45-90 min

- **Spec:** Frozen `enum Slot { Free, Live { side: Side, leaves: u64 }, PendingCancel { side: Side, leaves: u64 } }` and `struct Gate { slots: Vec<Slot> (len 8), position: i64, open_buys: u64, open_sells: u64, max_long: u64, max_short: u64 }`, with max_long, max_short <= 1e9. Frozen spec sums buy_leaves(slots@) and sell_leaves(slots@) count Live AND PendingCancel. The frozen safety `safe(g)`: position + buy_leaves <= max_long and position - sell_leaves >= -max_short. The handlers: `new_order(i, side, qty) -> bool` (qty <= 1e9) accepts iff slot i is Free and the worst case after stays within limits, and then slot i becomes Live. `on_fill(i, qty)` requires a Live or PendingCancel slot with 0 < qty <= leaves; it cannot reject; it moves qty into position, and slot i becomes Free when leaves reach 0. `cancel_request(i)` requires Live and makes it PendingCancel. `cancel_ack(i)` requires PendingCancel and makes it Free. Every handler requires and ensures the learner's wf, which must imply safe, and ensures the frozen slot transition and position update.
- **Constructs:** per-order slots with an enum state, a recursive sum over Seq<Slot> + update lemma, cached counters tied to spec sums, nondeterministic event order via unconstrained handler calls, i64/i128 exposure arithmetic
- **Milestones:**
  1. proof fn sum_update(s: Seq<Slot>, i: int, x: Slot) ensures buy_leaves(s.update(i, x)) == buy_leaves(s) - buy_of(s[i]) + buy_of(x) (and the sell twin)
  2. wf: slots.len() == 8 && open_buys == buy_leaves(slots@) && open_sells == sell_leaves(slots@) && safe && limit bounds
  3. proof fn fill_keeps_worst_case: a fill moves qty from leaves to position, so position + buy_leaves (or position - sell_leaves) is unchanged
  4. optional: proof fn release_on_request_is_unsafe(): concrete states where counting only Live leaves is within limits, yet an allowed fill of a PendingCancel order breaches max_long
- **Notes:** Fixed from the draft. The draft's 'trap' (releasing exposure on cancel_request) cannot be committed by the learner, because the frozen sums already count PendingCancel, so it is now an optional counterexample milestone that shows why. Fully-filled-frees-slot and the cancel_ack precondition are now explicit (the event model in the modeling rules). Solution path: sum_update by induction (probe r02 verified exactly this lemma with two =~= asserts); each handler is O(1) with cached counters and one sum_update call per side. Builds on worst_case_risk_reserve; the new content is per-order state and the cancel-ack race.

#### H138 · Pro-rata fill allocation with FIFO residual

`pro_rata_allocation` · hard · 1-2 h

- **Spec:** `fn allocate(resting: &Vec<u32>, f: u64) -> (out: Vec<u64>)` requires 1 <= resting.len() <= 64, every w_i > 0, and f <= W := Σ resting. With the frozen base_i = (f * w_i) / W and frac_i = (f * w_i) % W (over int), it ensures: out.len() == n; Σ out == f; out_i <= w_i; out_i is base_i or base_i + 1; out_i == base_i + 1 ==> frac_i != 0; and the residual goes in time priority (for i < j, if out_j == base_j + 1 and frac_i != 0 then out_i == base_i + 1). Together these pin out uniquely: the first r := f - Σ base orders with a nonzero frac get +1.
- **Constructs:** u128 products (f * w_i up to about 2^70), nonlinear div/mod lemmas, a two-pass loop (bases, then residual), recursive sums over prefixes, a counting argument (residual <= number of nonzero fractions)
- **Milestones:**
  1. proof fn floor_share_below(f: int, w: int, ww: int) requires 0 <= f < ww, 0 < w ensures (f * w) / ww < w
  2. proof fn base_sum_identity: (f - Σ base) * W == Σ frac over the whole vector (prefix induction from f*w_i == base_i*W + frac_i)
  3. proof fn residual_bound: f - Σ base <= #{i : frac_i != 0} (each nonzero frac_i < W)
  4. second-pass loop invariant: the +1s given so far equal min(r, number of eligible orders before i), and they went to the earliest eligible ones
- **Notes:** Draft probe p11 verified milestone 1. Solution path: pass 1 computes the bases and accumulates Σ base and Σ frac in u128 with the milestone 2 invariant; pass 2 hands +1 to the first r eligible orders; milestones 1 and 3 give out_i <= w_i and that the residual runs out. Edge case: f == W makes every frac 0 and r = 0. The GOAL names the rule as a frozen reduction of CME-style pro rata (no top-order allocation, no minimum-allocation threshold) with a FIFO residual.

#### H139 · FIFO position ledger: the books balance

`fifo_position_ledger` · hard · 1-2 h

- **Spec:** Frozen `struct Ledger { lots: Vec<Lot>, cash: i128, realized: i128 }`, where a Lot is { qty: u32, px: u32 } and lots are the open long positions, oldest first. Frozen spec fns: position = Σ qty, cost = Σ qty * px, and fifo_cost(lots, q), the cost of the oldest q units. wf (preserved by both methods): lots.len() <= 1000, every qty and px > 0, and `cash + cost(lots) == realized`. `buy(&mut self, qty, px)` requires wf, qty, px > 0 and len < 1000; it sets cash -= qty * px and appends a lot. `sell(&mut self, qty: u64, px: u32)` requires wf and qty <= position. It ensures cash' == cash + qty * px, realized' == realized + qty * px - fifo_cost(lots, qty), and that lots' are lots with the oldest qty units removed (frozen spec fn consume_front). The learner also proves `proof fn mark_to_market(l: Ledger, m: int) requires wf ensures l.cash + position * m == l.realized + Σ qty * (m - px)`.
- **Constructs:** a FIFO consumption loop with a partial front lot, recursive sums of nonlinear per-lot terms, an induction lemma over lots, i128 cash arithmetic, nonlinear_arith for qty*px splits
- **Milestones:**
  1. proof fn cost_split_front(lots) requires lots.len() > 0 ensures cost(lots) == lots[0].qty * lots[0].px + cost(lots.subrange(1, len)) (the spec peels from the back, so this is the classic front/back step)
  2. proof fn fifo_cost_front(lots, q): consuming the front lot fully (q >= lots[0].qty) or partially (q < lots[0].qty) splits fifo_cost accordingly
  3. sell loop invariant: cash' + cost(current lots) + (consumed cost so far) == realized + (consumed cost so far), with the remaining qty decreasing
  4. proof fn mark_to_market by induction on lots
- **Notes:** Profitability is never claimed; the theorem is the accounting identity (cash + cost == realized, and mark-to-market). Scope fixed: this is lot-level position-keeping, not the double-entry/token ledgers of Dafny 16. Solution path: milestone 1 by induction, then the sell loop pops full lots (Vec::remove(0)) and shrinks a partial front lot while keeping the identity, and mark_to_market is a short induction. Overflow: qty*px < 2^64 per lot and cost < 1000 * 2^64 fit i128.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| verus_state_machines_macros::state_machine! under --no-cheating | **no** | Re-run of p07_sm.rs: `error: external_body/assume_specification not allowed with --no-cheating` at `state_machine!{ Seqlock {`. Without --no-cheating it verifies (1 warning). So the topic uses hand-written state machines only. |
| hand-written spec state machine (struct-update `S { seq: s.seq + 1, ..s }`, step enum, inv_init/inv_step/inv_safe) | yes | Re-run of p08_seqlock4.rs: 3 verified, 0 errors. inv_step needs only `assert(t.got =~= t.words.subrange(0, t.ri as int))` (RWord) and `assert(s.words =~= s.pend)` (WEnd). |
| tier finding: a seqlock with a FROZEN invariant is automatic | yes | Re-run of p04_seqlock.rs (2-word bid/ask, inv given): `proof fn inv_step(..) {}` and `inv_safe {}` with empty bodies give 3 verified, 0 errors. So no medium seqlock with a frozen Inv, and the seqlock is hard only. |
| #[verifier::type_invariant] + use_type_invariant(&*self) in &mut self methods, pub closed spec observers | yes | r02_features.rs Gate::try_buy / Gate::fill with `proof { use_type_invariant(&*self); }` and i128 room computation: verified. First attempt `requires qty <= old(self).open_buys` in a pub fn -> `error: disallowed: field expression for an opaque datatype`; fixed with `pub closed spec fn open_buys_view(self) -> int`. The full file gave 6 verified, 0 errors. |
| vstd::set_lib::set_int_range | yes | r02_features.rs `use vstd::set_lib::set_int_range;` and `set_int_range(lo, hi).contains(lo) \|\| lo == hi` verified. p09_arb.rs re-run with `self.lost@.union(set_int_range(lo as int, seq as int))`: 1 verified. (Set::finite is deprecated: every Set is finite, so do not mention it on cards.) |
| recursive sum over Seq<enum Slot> with an update lemma (H5 milestone 1) | yes | r02_features.rs `proof fn sum_update(s: Seq<Slot>, i: int, x: Slot) ensures buy_leaves(s.update(i, x)) == buy_leaves(s) - buy_of(s[i]) + buy_of(x)` by induction on drop_last with two `=~=` asserts: verified. |
| checked_mul spec on u64 | yes | r02_features.rs `px.checked_mul(qty)` with `ensures r matches Some(n) ==> n as int == px as int * qty as int, r is None ==> px as int * qty as int > u64::MAX`: verified. |
| big-endian u16 with `* 256` needs NO bit_vector (correction to the draft) | yes | r01_tiers.rs read_be16 -> Option<u16> with `Some((buf[off] as u16) * 256 + (buf[off + 1] as u16))` and `ensures v as int == buf@[off as int] as int * 256 + buf@[off + 1] as int`: verified with no proof. bit_vector is needed only for the shift/or form (draft p06 be16_noproof fails). The warm-up therefore teaches the usize-safe bounds check and byte order, with bit_vector as the optional shift route. |
| by (bit_vector) for shift-based u32 assembly and byte extraction | yes | Draft p01_be_decode.rs / p06_bytes_rt.rs (6 and 4 verified): `assert(v == (b0 as u32) * 16777216 + ...) by (bit_vector) requires v == ((b0 as u32) << 24) \| ...;` and `(v >> 24) as u8 == b0` facts. Not re-run, low risk. |
| tier finding: iceberg refresh verifies with no proof | yes | r01_tiers.rs on_fill(ice: &mut Iceberg, queue: &mut Vec<u64>, q) with the 3-case spec (queue.remove(0); queue.push(id)): verified with no assert or lemma. So it moves to easy. |
| tier finding: tick rounding and the fat-finger gate are NOT automatic | yes | r01_tiers.rs: `px / tick` for the Buy bracket fails `t * tick <= px` and `px < (t+1)*tick`. The Sell `px / tick + 1` gives possible overflow. In gate, `band * r` and `px * qty` give possible arithmetic overflow (`d * 10000` with a literal is fine). Medium is confirmed. |
| token bucket with pinned behavior (refill = min(burst, tokens + rate*dt), ok <==> refill >= 1000) | yes | r03_bucket.rs: verified with one nonlinear_arith bound on rate*dt and `lemma_mul_is_distributive_add(rate, last - start, dt)`; `use vstd::arithmetic::mul::lemma_mul_is_distributive_add;` resolves. 2 verified, 0 errors. |
| u64 x u64 -> u128 product needs a nonlinear_arith fit proof | yes | Re-run of p02_typeinv.rs: the deliberate `(px as u128) * (qty as u128)` without a proof gives `error: possible arithmetic underflow/overflow` (the other 4 functions verify). p03_arith.rs notional() with the nonlinear_arith assert: verified. |
| vstd div/mod and mul lemmas (microprice bound, round_buy) | yes | Draft p03_arith.rs / p11_prorata.rs: `use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_div_is_ordered, lemma_mod_bound, lemma_div_multiples_vanish, lemma_div_pos_is_pos};` and `use vstd::arithmetic::mul::{lemma_mul_inequality, lemma_mul_is_distributive_add, ...};` compile. The microprice bound is proved with lemma_div_is_ordered + lemma_div_multiples_vanish, and floor_share_below with lemma_fundamental_div_mod + lemma_mod_bound. |
| Vec::remove(0) / Vec::insert / Vec::push specs, Map insert/remove, Seq::new | yes | Draft p05_vec_map.rs (`final(v)@ == old(v)@.subrange(1, len)`, `old(v)@.insert(i, x)`). r01 iceberg also uses remove(0) + push successfully. |
| Result<(), Reject> with `r matches Err(Reject::Size) <==> ..`, equality with an int spec | yes | Draft p10_result.rs: 3 verified. r01 gate uses `res == spec_gate(..)` with an enum error type (it parses; it fails only on the intended overflow obligations). |

**Open questions for the topic pilot:**

- Cross-topic overlap with Verus 18 (rdma_and_interconnects lists 'seqlock RDMA read'): both topics would teach seqlock invariant discovery. Proposal: Verus 20 keeps the classic odd/even seqlock with a ghost history; Verus 18 does a header/footer version check on a non-atomic remote read. The pilots of 18 and 20 must agree.
- Cross-topic overlap with Verus 14 (sliding windows) and 10 (marshalling round trips): ab_arbitration_reorder_window is close to a receive window, and add_order_round_trip / itch_packet_parse are close to generic framing. The trading-specific content kept here is the A/B payload-consistency model and the forced-loss-only policy, MoldUDP64 implicit sequence numbers, and the ITCH side byte. Check this when 10 and 14 are cataloged.
- ITCH field widths: real ITCH 5.0 Add Order has a u64 order ref, a 6-byte timestamp and a u16 stock locate. The catalog reduces these to a u32 ref with no timestamp or locate. Should the pilot add the 48-bit timestamp (a u64 assembly) to itch_add_order_decode for realism? itch_packet_parse already reads one u64 (the header seq).
- itch_packet_parse sequence overflow: freeze `requires` seq + count fits in u64 on the header, or make parse_packet return None? The catalog leaves this to the pilot, who must state it in the GOAL.
- Medium count is 11, against a target of about 12. iceberg_replenish moved to easy (it verifies with no proof), and a frozen-inv seqlock medium is automatic (probe p04). A multi-level 'sweep' (price priority across ask levels with a limit, no trade-through) is a candidate twelfth medium, but its loop shape repeats fifo_level_fill. It was left out rather than padding the count.
- worst_case_risk_reserve uses #[verifier::type_invariant] while the other struct problems use an explicit wf (one lesson per construct). Keep this split, or align it with Verus 04, which also teaches type_invariant?
- token_bucket_throttle proves only the from-start bound sent*1000 <= burst + rate*(now - start). The sliding-window bound for every t0 needs a ghost send history. Should it become a hard milestone or stay out of scope?
- pro_rata_allocation: FIFO residual (the catalog choice, pinned exactly) or largest-remainder residual? Largest remainder needs a sort by frac and a permutation argument, likely too much for 2 h.

<details><summary>Reviewer's changes to the draft</summary>

- big_endian_u16_field: probe r01 shows `(b0 as u16) * 256 + b1` verifies with no bit_vector. The draft's claim that the warm-up needs a bit_vector step was false. It is reshaped to return Option<u16> with a usize-safe bounds check (the real construct), and bit_vector is now an optional route.
- iceberg_replenish: moved from medium to easy, because probe r01 verifies its body with no proof (it is straight-line code mirroring the spec).
- token_bucket_throttle: the draft spec allowed always returning false. ok and tokens' are now pinned to a frozen refill(old, now), and probe r03 verified the pinned version. Retimed to 10-15 min.
- ab_feed_arbitration: wf now includes 'every received seq < next', and the Gap ensures states that declared-lost seqs were not received. The draft had no ensures linking lost to recv.
- ab_arbitration_reorder_window: pinned next' with 'lost grows only below seq - 7' and 'the front seq is not received on return', and made the post-slide drain explicit. The draft allowed skipping the window (declaring gaps lost early) and was ambiguous about draining after a slide.
- itch_stream_round_trip -> itch_packet_parse: added the reduced MoldUDP64 header (seq + count) with implicit per-message sequence numbers, which is the domain content the generic framing lacked. Dropped the exec encode loop to keep the 1-2 h budget; spec encode plus the round_trip lemma remain.
- price_level_book: removed the wf bound qty <= 2^40 (repeated adds break it), and added explicit requires for u64 headroom and for len < 1024 when adding a new level.
- risk_gate_cancel_fill_race: a fill to zero now frees the slot, and cancel_ack requires PendingCancel. The 'release on cancel_request' trap, which the frozen sums made impossible to commit, is now an optional counterexample milestone.
- fifo_level_fill: rest is now pinned by an exact Seq expression instead of a prose description.
- worst_case_risk_reserve: invariant bounds are restated (limits <= 1e9; position and open totals are derived). pub contracts must use pub closed observers, because probe r02 got 'field expression for an opaque datatype' for a private field in a pub requires.
- Modeling rules: the seqlock is hard only, because probe p04 shows a frozen-inv seqlock verifies with empty proof bodies. Added a rule that every handler's behavior is pinned, a rule about pub closed observers with type_invariant, and the MoldUDP64 header reduction.
- Scope: carved out double-entry/token ledgers (Dafny 16) explicitly, so that fifo_position_ledger (lot-level position-keeping) no longer contradicts the scope, and named Verus 10 and 14 as neighbours.
- features_checked: re-verified state_machine! rejection (p07), the seqlock models (p04, p08), arbitration (p09), type_invariant (new r02, plus the closed-observer requirement), set_int_range, the slot-sum update lemma, checked_mul, and the u128 overflow need (p02). Added tier probes r01 (rounding and gate are not automatic; read_be16 with *256 and the iceberg are automatic) and r03 (token bucket).
- Open questions: dropped the resolved ones (the ghost Set vs Seq::contains choice is left to the pilot; the M9 vs H6 distinctness is noted in the entries). Added cross-topic overlaps with Verus 18 (seqlock) and Verus 10/14 (framing, windows), and the medium count of 11 vs the target of 12.

</details>
