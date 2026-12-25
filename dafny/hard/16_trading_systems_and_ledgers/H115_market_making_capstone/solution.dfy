// H115 | Market maker against an adversarial market | 45-90 min | datatypes, local Option, datatype update, match, frozen exchange model, test lemmas, kill switch, exposure invariant, invariant design, sum-append lemma, {:induction false}, induction over event sequences, milestones, trading systems
// GOAL
//   A market maker keeps one buy quote (a bid) and one sell quote (an ask, at a higher price)
//   resting at an exchange, and earns the difference (the spread) when other traders fill both.
//   Prices are integer ticks, sizes integer lots; L = 10 is the position limit in lots, Q = 3
//   the quote size, MAXLOSS = 50 the loss limit in ticks * lots. A Quote(px, leaves) rests at
//   price px with leaves lots still unfilled.
//   A fill is a trade against one of our resting quotes: it executes at that quote's price and
//   never for more than its leaves (the frozen exchange model DoFill; a fill the exchange would
//   never send is a no-op). A Fill(side, px, qty) record goes into the log fills. pos is our
//   position (lots bought minus lots sold; above 0 is long), cash our money in ticks * lots.
//   Each side has two slots. Live is the current quote. Old is a quote we asked the exchange
//   to cancel: the cancel is in flight, and the quote can STILL FILL until CancelAck(side)
//   arrives and clears the slot (the fill/cancel race). One cancel per side can be in flight.
//   The market is an adversary: it sends any sequence of events Tick(mid), Filled(side, slot,
//   qty) and CancelAck(side), and you decide only what happens on a Tick. mid is the market's
//   mid price. Write OnTick(s, mid), the strategy:
//     kill switch: killed is sticky, and becomes true when the mark-to-market value
//       cash + pos * mid is below -MAXLOSS; once killed, no new quote is placed, and every
//       Live quote whose Old slot is free is cancelled (it moves to Old; Live becomes None);
//     cancel, never drop: on a side whose Old slot is free, the Live quote (or None) always
//       moves to Old, even when the new quote would be the same (we cancel and replace); on a
//       side whose Old slot is busy, Live and Old stay exactly as they were (a second cancel
//       cannot be sent); pos, cash and fills do not change;
//     re-quote exactly: a side whose Old slot is free gets a new Live quote, or None. The bid
//       side's room is L - pos - Lv(bid) (Lv(o): the leaves of o, 0 for None; the live bid is
//       moving to Old and can still fill). If not killed, room > 0 and mid - 1 is below both
//       of our asks, the new bid is Quote(mid - 1, min(Q, room)); otherwise the Live bid is
//       None (no 0-lot order). The ask side mirrors it at mid + 1, with room L + pos - Lv(ask),
//       above both of our bids.
//   The frozen lemmas below OnTick say exactly this; their proofs are frozen as {} and verify
//   by themselves once OnTick is right. Then prove RunSafe: from S0 (pos 0, cash 0, no quotes,
//   not killed, no fills), every event sequence ends in a Safe state: the position limit
//   -L <= pos <= L, no self-cross (none of our bids, Live or Old, at or above one of our asks:
//   we would trade with ourselves), and the books balance: pos == SPos(fills) and
//   cash == SCash(fills). SPos and SCash add up FPos and FCash (what one fill does to pos and
//   to cash) head-first, peeling off the first fill: SPos(fs) == FPos(fs[0]) + SPos(fs[1..]).
//   Safe is not inductive, so you design the invariant Inv (a milestone; the stub's `true` is
//   a placeholder). The milestones SumsAppend and RunInv carry {:induction false}: without it
//   Dafny's automatic induction makes their recursive call for you.
//
// GUIDE
//   Entries R1–R6 and W1: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and the lemma below have SKELETONs: the order in which those entries are used.
//   Each MILESTONE has its own short comment.

/* SKELETON · OnTick
  OnTick is a pure function: a few `var` bindings, then one result built with datatype updates
  (R1). No proof is written here; the frozen lemmas after the body test it.
  1. The kill flag: s.killed, or the mark-to-market value below -MAXLOSS (strictly below:
     KillTests puts cash + pos * mid exactly at -MAXLOSS and expects quotes).            TickKill
  2. The two rooms, as plain ints: L - s.pos - Lv(s.bid) for bids, L + s.pos - Lv(s.ask)
     for asks (the GOAL's formulas).                                                    TickMaxBid
  3. The new bid: Some(Quote(mid - 1, Min(Q, room))) when not killed, room > 0, and
     Below(mid - 1, ·) holds for BOTH s.ask and s.askOld; otherwise None. leaves is a nat, and
     Min(Q, room) is known to be >= 0 only under room > 0: use it in the then-branch (R2). An
     untyped `var size := Min(Q, room);` before the guard is fine; `var size: nat` is not. The
     new ask mirrors it with Above(mid + 1, ·) against s.bid and s.bidOld.
                                                         R2, TickMaxAsk, TickNoBid, TickNoAsk
  4. Each side: if its Old slot is free, the Live quote moves to Old and the new quote
     becomes Live, always (an identical new quote still replaces it); if the Old slot is
     busy, the side stays exactly as it was (a second cancel cannot be sent, and dropping
     the Live quote would hide an order that can still fill).
     This is also how a kill pulls the quotes: the new quote is None, so TickKill's second
     line needs no step of its own. One update per side, then return; pos, cash and fills
     are never named, so TickKeeps' first line needs no step.                R1, TickKeeps
  Checkpoints (try each on a copy with tools/check-file <copy>). Unless a bullet quotes another
  message, each error is "a postcondition could not be proved on this return path" at the {}
  of the lemma named: a frozen test, or the TickInv test below RunSafe (it reports only once
  your Inv is written; its related location is the conjunct of Safe or of your Inv that
  fails). Only the first failing ensures of a frozen test lemma is reported.
  - The stub `s`: TickKeeps' two Old-slot lines (a Live quote must move to a free Old slot),
    TickKill (its killed line once, its kill-switch line twice: bid and ask), TickMaxBid,
    TickMaxAsk, TickNoBid, TickNoAsk, and the first line of QuoteTests, KillTests and
    CancelTests (12 errors).
  - The kill test with <= instead of <: TickKill, TickMaxBid, TickMaxAsk, and KillTests' first
    line (cash -50 at pos 0: exactly -MAXLOSS, must still quote).
  - No kill test at all (k := s.killed): TickKill's killed line, TickNoBid, TickNoAsk, and
    KillTests' second line (cash -51).
  - A new bid even when killed: TickKill's second line, TickNoBid, and KillTests' second line.
  - A kill that leaves the quotes resting (`if k then t else` before the two side updates):
    TickKeeps' two Old-slot lines, TickKill's second line twice, TickNoBid and TickNoAsk.
  - An identical quote kept instead of replaced (`if s.bidOld.None? && nb != s.bid then …`):
    TickKeeps' bid Old-slot line only (Live bid 99, mid 100: the Old slot must get the 99).
  - A 0-lot bid when room <= 0, the room test moved from the guard into the size
    (then Some(Quote(mid - 1, if room > 0 then Min(Q, room) else 0)) else None): TickNoBid
    only. A 0-lot bid in place of every None (else Some(Quote(mid - 1, 0))) gives 5 errors:
    TickKill's second line, TickNoBid, KillTests' second line, and TickInv twice on Safe's
    NoCross(s.bid, s.ask) and NoCross(s.bid, s.askOld) (the bid now rests even when the
    Below guard failed).
  - Room L - s.pos (the Live bid forgotten): TickMaxBid, TickNoBid (pos 8 with a Live bid of
    3: the room is -1, yet a bid is placed), and TickInv on the exposure conjunct of your Inv
    (pos 7 with a Live bid of 3: the new bid of 3 plus the Old 3 make 13).
  - The new bid checked against s.ask only: TickNoBid, and TickInv on Safe's
    NoCross(s.bid, s.askOld) (an Old ask at 99, mid 100: the new bid at 99 is not below it).
  - A new Live bid while the Old slot is busy: TickKeeps' Live-quote line, CancelTests' second
    line, and TickInv on the exposure conjunct. Dropping the Live bid when killed with the Old
    slot busy: TickKeeps' Live-quote line only. Writing the Old slot when it is busy: TickKeeps'
    Old-slot and Live-quote lines, and CancelTests' second line.
  - var size: nat := Min(Q, room); before the guard: "value does not satisfy the subset
    constraints of 'nat'" at that line.
  - The size not capped at Q: TickMaxBid, TickMaxAsk and the first line of each test lemma.
*/

// BEGIN SPEC
const L: int := 10
const Q: int := 3
const MAXLOSS: int := 50

datatype Option<T> = None | Some(v: T)
datatype Side = Buy | Sell
datatype Slot = Live | Old
datatype Quote = Quote(px: int, leaves: nat)
datatype Fill = Fill(side: Side, px: int, qty: nat)
datatype St = St(pos: int, cash: int,
                 bid: Option<Quote>, bidOld: Option<Quote>,
                 ask: Option<Quote>, askOld: Option<Quote>,
                 killed: bool, fills: seq<Fill>)
datatype Event = Tick(mid: int) | Filled(side: Side, slot: Slot, qty: nat) | CancelAck(side: Side)

// Lv(o): the lots still resting in slot o.
function Lv(o: Option<Quote>): nat { if o.Some? then o.v.leaves else 0 }
function Min(a: int, b: int): int { if a < b then a else b }

// A bid at px is below the ask in slot a (or a is empty); an ask at px is above the bid in b.
predicate Below(px: int, a: Option<Quote>) { a.None? || px < a.v.px }
predicate Above(px: int, b: Option<Quote>) { b.None? || px > b.v.px }
predicate NoCross(b: Option<Quote>, a: Option<Quote>) { b.None? || Below(b.v.px, a) }

// The ledger: what one fill does to pos and to cash, summed head-first over the log.
function FPos(f: Fill): int { if f.side == Buy then f.qty else -(f.qty as int) }
function FCash(f: Fill): int { if f.side == Buy then -(f.px * f.qty) else f.px * f.qty }
function SPos(fs: seq<Fill>): int { if |fs| == 0 then 0 else FPos(fs[0]) + SPos(fs[1..]) }
function SCash(fs: seq<Fill>): int { if |fs| == 0 then 0 else FCash(fs[0]) + SCash(fs[1..]) }

// The quote in one of the four slots, and the state with that slot replaced.
function Get(s: St, side: Side, slot: Slot): Option<Quote> {
  match side
  case Buy => (match slot case Live => s.bid case Old => s.bidOld)
  case Sell => (match slot case Live => s.ask case Old => s.askOld)
}

function Put(s: St, side: Side, slot: Slot, o: Option<Quote>): St {
  match side
  case Buy => (match slot case Live => s.(bid := o) case Old => s.(bidOld := o))
  case Sell => (match slot case Live => s.(ask := o) case Old => s.(askOld := o))
}

// The frozen exchange model. A fill executes at the slot's price for at most its leaves; a
// fully filled quote leaves its slot. Any other fill (empty slot, 0 lots, overfill) is ignored.
function DoFill(s: St, side: Side, slot: Slot, q: nat): St {
  var o := Get(s, side, slot);
  if o.None? || q == 0 || q > o.v.leaves then s
  else
    var f := Fill(side, o.v.px, q);
    var rest := if q == o.v.leaves then None else Some(Quote(o.v.px, o.v.leaves - q));
    Put(s, side, slot, rest).(pos := s.pos + FPos(f), cash := s.cash + FCash(f), fills := s.fills + [f])
}

// The exchange confirms the cancel in flight on one side: that Old quote is gone.
function DoCancelAck(s: St, side: Side): St {
  match side
  case Buy => s.(bidOld := None)
  case Sell => s.(askOld := None)
}

function Step(s: St, e: Event): St {
  match e
  case Tick(mid) => OnTick(s, mid)
  case Filled(side, slot, q) => DoFill(s, side, slot, q)
  case CancelAck(side) => DoCancelAck(s, side)
}

// The run applies the events in order (defined by its last event).
function Run(s: St, es: seq<Event>): St {
  if |es| == 0 then s else Step(Run(s, es[..|es| - 1]), es[|es| - 1])
}

const S0: St := St(0, 0, None, None, None, None, false, [])

predicate Safe(s: St) {
  && -L <= s.pos <= L
  && NoCross(s.bid, s.ask) && NoCross(s.bid, s.askOld)
  && NoCross(s.bidOld, s.ask) && NoCross(s.bidOld, s.askOld)
  && s.pos == SPos(s.fills) && s.cash == SCash(s.fills)
}

// The strategy: what we do on each tick.
function OnTick(s: St, mid: int): St
// END SPEC
{
  var k := s.killed || s.cash + s.pos * mid < -MAXLOSS;
  var bRoom := L - s.pos - Lv(s.bid);
  var aRoom := L + s.pos - Lv(s.ask);
  var nb := if !k && bRoom > 0 && Below(mid - 1, s.ask) && Below(mid - 1, s.askOld)
            then Some(Quote(mid - 1, Min(Q, bRoom))) else None;   // WHY: a nat only under the guard
  var na := if !k && aRoom > 0 && Above(mid + 1, s.bid) && Above(mid + 1, s.bidOld)
            then Some(Quote(mid + 1, Min(Q, aRoom))) else None;
  var t := s.(killed := k);
  var t := if s.bidOld.None? then t.(bid := nb, bidOld := s.bid) else t;
  if s.askOld.None? then t.(ask := na, askOld := s.ask) else t
}

// BEGIN SPEC
lemma TickKeeps(s: St, mid: int)
  ensures var t := OnTick(s, mid);
    t.pos == s.pos && t.cash == s.cash && t.fills == s.fills
    && t.bidOld == (if s.bidOld.None? then s.bid else s.bidOld)
    && t.askOld == (if s.askOld.None? then s.ask else s.askOld)
    && (s.bidOld.Some? ==> t.bid == s.bid)
    && (s.askOld.Some? ==> t.ask == s.ask)
{}

lemma TickKill(s: St, mid: int)
  ensures var t := OnTick(s, mid);
    t.killed == (s.killed || s.cash + s.pos * mid < -MAXLOSS)
    && (t.killed ==> (s.bidOld.None? ==> t.bid.None?) && (s.askOld.None? ==> t.ask.None?))
{}

lemma TickMaxBid(s: St, mid: int)
  requires !s.killed && s.cash + s.pos * mid >= -MAXLOSS
  requires s.bidOld.None? && L - s.pos - Lv(s.bid) > 0
  requires Below(mid - 1, s.ask) && Below(mid - 1, s.askOld)
  ensures OnTick(s, mid).bid == Some(Quote(mid - 1, Min(Q, L - s.pos - Lv(s.bid))))
{}

lemma TickMaxAsk(s: St, mid: int)
  requires !s.killed && s.cash + s.pos * mid >= -MAXLOSS
  requires s.askOld.None? && L + s.pos - Lv(s.ask) > 0
  requires Above(mid + 1, s.bid) && Above(mid + 1, s.bidOld)
  ensures OnTick(s, mid).ask == Some(Quote(mid + 1, Min(Q, L + s.pos - Lv(s.ask))))
{}

lemma TickNoBid(s: St, mid: int)
  requires s.bidOld.None?
  requires s.killed || s.cash + s.pos * mid < -MAXLOSS || L - s.pos - Lv(s.bid) <= 0
           || !Below(mid - 1, s.ask) || !Below(mid - 1, s.askOld)
  ensures OnTick(s, mid).bid.None?
{}

lemma TickNoAsk(s: St, mid: int)
  requires s.askOld.None?
  requires s.killed || s.cash + s.pos * mid < -MAXLOSS || L + s.pos - Lv(s.ask) <= 0
           || !Above(mid + 1, s.bid) || !Above(mid + 1, s.bidOld)
  ensures OnTick(s, mid).ask.None?
{}

lemma QuoteTests()
  ensures OnTick(St(0, 0, None, None, None, None, false, []), 100)
       == St(0, 0, Some(Quote(99, 3)), None, Some(Quote(101, 3)), None, false, [])
  ensures OnTick(St(7, -700, None, None, None, None, false, []), 100)
       == St(7, -700, Some(Quote(99, 3)), None, Some(Quote(101, 3)), None, false, [])
  ensures OnTick(St(8, -800, None, None, None, None, false, []), 100)
       == St(8, -800, Some(Quote(99, 2)), None, Some(Quote(101, 3)), None, false, [])
{}

lemma KillTests()
  ensures OnTick(St(0, -50, None, None, None, None, false, []), 100)
       == St(0, -50, Some(Quote(99, 3)), None, Some(Quote(101, 3)), None, false, [])
  ensures OnTick(St(0, -51, None, None, None, None, false, []), 100)
       == St(0, -51, None, None, None, None, true, [])
{}

lemma CancelTests()
  ensures OnTick(St(0, 0, Some(Quote(97, 3)), None, None, None, false, []), 100)
       == St(0, 0, Some(Quote(99, 3)), Some(Quote(97, 3)), Some(Quote(101, 3)), None, false, [])
  ensures OnTick(St(0, 0, Some(Quote(97, 3)), Some(Quote(95, 2)), None, None, false, []), 100)
       == St(0, 0, Some(Quote(97, 3)), Some(Quote(95, 2)), Some(Quote(101, 3)), None, false, [])
{}
// END SPEC

/* SKELETON · RunSafe
  Safe is not inductive: a fill moves pos by up to a quote's leaves, and Safe says nothing about
  the lots still resting. Design Inv and prove the milestones below RunSafe first.
  1. Inv: Safe itself, plus one conjunct per side that bounds what pos could still become
     (R3: the property plus what may still happen). Which quotes can still fill, and for how
     many lots? The GOAL's fill/cancel race says. The formulas are yours (H2, H3).          R3
     S0 has no quotes, so Inv(S0) needs no lemma.
  2. SumsAppend: the extensionality assert, then the recursive call on fs[1..].              R4
  3. FillInv: name the slot's quote o := Get(s, side, slot); inside the branch where DoFill
     really fills (o is Some, 0 < q <= its leaves), call SumsAppend at s.fills and the exact
     Fill record DoFill appends. Every other conjunct needs no step.                         R5
  4. TickInv (a test of OnTick against your Inv, not a milestone): no step, with an OnTick
     shaped as its SKELETON says. Its errors say what OnTick gets wrong (see that SKELETON's
     checkpoints).
  5. RunInv: if es is nonempty, the recursive call on es without its last event, then a
     `match` on the last event; the Filled case calls FillInv on Run(S0, prefix). The Tick
     case may call TickInv; the CancelAck case needs no call (clearing an Old slot only
     lowers the worst case).                                                             R6, W1
  6. RunSafe: one call of RunInv(es); Safe(Run(S0, es)) then needs no step.                  W1
  Checkpoints (try each on a copy with tools/check-file <copy>; every message below is "a
  postcondition could not be proved on this return path" unless quoted otherwise).
  - The stub (Inv still `true`, empty bodies): besides the OnTick errors, RunSafe fails twice on
    -L <= s.pos <= L and twice on the ledger line, and SumsAppend fails on both ensures. The
    other milestones already verify, because any lemma about `true` does: an empty milestone
    that passes is not done until Inv is.
  - Inv = Safe alone: two errors in FillInv, related location -L <= s.pos <= L (pos 9 with a
    Live bid of 3 lots: Filled(Buy, Live, 3) makes pos 12).
  - Inv counting only the Live slots, on both sides: four errors in FillInv, on both halves of
    pos's bound and on both of your worst-case conjuncts (pos 7, Live bid 3, Old bid 3: the
    Old 3 fills, pos 10 with the Live 3 still resting, 13 > L; from pos 9, Live bid 1, Old bid 3
    the same fill takes pos itself to 12). Only the bid side Live-only: two errors, on pos <= L
    and the bid conjunct.
  - SumsAppend without the assert, or without the recursive call: an error on each ensures.
  - FillInv without the SumsAppend call: two errors, related location Safe's ledger line. The
    call before the `if`: "destructor 'v' can only be applied to datatype values constructed
    by 'Some'" at the call.
  - RunInv without the recursive call: five errors at the match's Tick case, related locations
    Safe's pos bound and NoCross lines: "a precondition for this call could not be proved" at
    TickInv's call if that case calls it, "a postcondition could not be proved on this return
    path" at `case Tick(mid) => {}` if it does not. Five is Dafny's cut-off, not the count.
  - RunInv without the FillInv call: two errors, related location the ledger line.
  - RunSafe without the RunInv call: four errors, two on pos's bound, two on the ledger line.
*/

// BEGIN SPEC
lemma RunSafe(es: seq<Event>)
  ensures Safe(Run(S0, es))
// END SPEC
{
  RunInv(es);
}

// MILESTONE (optional: change or delete; FillInv, TickInv and RunInv use Inv)
// Inv: the inductive invariant you design (SKELETON · RunSafe step 1).
predicate Inv(s: St) {
  && Safe(s)
  && s.pos + Lv(s.bid) + Lv(s.bidOld) <= L
  && s.pos - Lv(s.ask) - Lv(s.askOld) >= -L
}

// MILESTONE (optional: change or delete)
// The ledger after one more fill (R4). Keep {:induction false}: without it Dafny makes the
// recursive call for you, and R4 is never practiced.
lemma {:induction false} SumsAppend(fs: seq<Fill>, f: Fill)
  ensures SPos(fs + [f]) == SPos(fs) + FPos(f)
  ensures SCash(fs + [f]) == SCash(fs) + FCash(f)
{
  if |fs| > 0 {
    assert (fs + [f])[1..] == fs[1..] + [f];
    SumsAppend(fs[1..], f);
  }
}

// MILESTONE (optional: change or delete)
// A fill (any side, any slot) is the one event that needs a lemma in RunInv.
lemma FillInv(s: St, side: Side, slot: Slot, q: nat)
  requires Inv(s)
  ensures Inv(DoFill(s, side, slot, q))
{
  var o := Get(s, side, slot);
  if o.Some? && 0 < q <= o.v.leaves {
    SumsAppend(s.fills, Fill(side, o.v.px, q));   // WHY: the exact record DoFill appends
  }
}

// A TEST, not a milestone (keep, change or delete): OnTick against your Inv. It needs no
// step, and RunInv's Tick case verifies without calling it; once Inv is written, its errors
// say which conjunct OnTick breaks (SKELETON · OnTick checkpoints).
lemma TickInv(s: St, mid: int)
  requires Inv(s)
  ensures Inv(OnTick(s, mid))
{
}

// MILESTONE (optional: change or delete)
// Inv holds after every event sequence (R6, W1). Keep {:induction false}, as for SumsAppend.
lemma {:induction false} RunInv(es: seq<Event>)
  ensures Inv(Run(S0, es))
{
  if |es| > 0 {
    var p := es[..|es| - 1];
    RunInv(p);
    var s := Run(S0, p);
    match es[|es| - 1]
    case Tick(mid) => TickInv(s, mid);
    case Filled(side, slot, q) => FillInv(s, side, slot, q);
    case CancelAck(side) => {}
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. OnTick first: the frozen lemmas after it are its tests, and they need no proof. Then the
    proof is W1's shape: an invariant stronger than Safe (R3), one lemma per kind of event,
    and an induction over the events (R6).
H2. A quote can fill at any time, the Old one included, so Inv must bound the position plus
    every resting lot on a side: the worst case after all of them fill. The only event that
    changes the ledger is a fill, so FillInv is the one lemma with a step: SumsAppend (R4),
    called inside DoFill's filling branch (R5). Tick and CancelAck need no step.
H3. OnTick's two side updates are `var t := if s.bidOld.None? then t.(bid := nb, bidOld := s.bid)
    else t;` and its ask mirror, where nb is the new bid (or None) from step 3. The key lines of
    the proof: Inv(s) is Safe(s) && s.pos + Lv(s.bid) + Lv(s.bidOld) <= L && (its ask mirror), and
    FillInv's one step is SumsAppend(s.fills, Fill(side, o.v.px, q)).
*/
