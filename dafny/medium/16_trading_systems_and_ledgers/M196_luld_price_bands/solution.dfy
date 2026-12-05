// M196 | Limit up-limit down bands and pause | 15-20 min | datatypes, Option state, latch, ghost exists, explicit trigger, forall statement, monotone time, LULD, trading systems
// GOAL
//   Limit Up-Limit Down (LULD) is the US rule that keeps a stock from trading far from a recent
//   price. This is a frozen subset: Tier 1 (the LULD class of large, liquid stocks; priced above
//   $3, their bands are 5 percent), one fixed reference price R > 0 (no reference updates), and
//   bands of PCT = 5 percent. Prices are integers in ticks of one cent, and / rounds down: the
//   lower band Lo(R) = R - R * PCT / 100 and the upper band Hi(R) = R + R * PCT / 100. The
//   5 percent Tier 1 band applies for R > 300 (above $3); the spec allows any R > 0, but below
//   R = 20 the offset rounds down to 0 and the band has zero width. (The checkpoints use R = 100,
//   one dollar, for small numbers: Lo = 95 and Hi = 105, still exactly 5 percent.)
//   The market data is a stream es of events whose time t (in seconds) never goes down (Mono,
//   stated for every pair). Quote(t, bid, ask) is the national best bid and offer: bid is the
//   highest price a buyer offers, ask the lowest price a seller asks. Trade(t, px) is a trade at
//   price px.
//   A quote is AtBand (a limit state) when its ask is at or below the lower band, or its bid is
//   at or above the upper band. LimitRun(R, es, k, h): es[k] is an AtBand quote, and every quote
//   from position k to position h (both included) is AtBand; trades in between do not end it.
//   Simplifications: the band offset R * PCT / 100 rounds DOWN to a whole cent (real LULD rounds
//   each band to the nearest cent); a quote at OR BEYOND a band counts (real LULD: the offer
//   EQUAL to the lower band, or the bid equal to the upper band); and a limit-up quote followed
//   directly by a limit-down quote stays ONE run here (real LULD would start a new limit state
//   with a new 15-second timer).
//   Expired(R, es, h): some run reaching h started at least PAUSE = 15 seconds before es[h].
//   Expiry is checked only when an event arrives (at some es[h]), never by a clock in between.
//   Write Monitor(R, es). haltAt is the trading pause: the FIRST h where a limit state has
//   expired, or None if none ever does. ok[i] says whether event i is accepted: a trade with a
//   price inside [Lo(R), Hi(R)] (Tradable) strictly before the pause. Quotes, trades outside the
//   bands, the event at the pause and every event after it are not accepted (no reopening).
//   Expired is a ghost predicate (an exists): specs and invariants may use it, code may not. A
//   quantified invariant whose only term is about i - 1 (here LimitRun(R, es, k, i - 1)) needs
//   an explicit {:trigger}, because Dafny never picks a trigger that contains arithmetic.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Monitor
  1. State: ok := [], haltAt := None, and the start of the current run, DECLARED with its type:
     var start: Option<nat> := None; (Some(k): a run started at position k is still going).
     One loop, for i := 0 to |es|.                                                          R1, R2
  2. First in the body (before step 3 reads es[i]), link the runs up to i with the runs up to
     i - 1, for every k < i at once: a forall statement calling a one-line lemma,
     LimitRun(R, es, k, i) ==> LimitRun(R, es, k, i - 1) (it needs no proof: {}). State the
     lemma BELOW the method (after its body) or above // BEGIN SPEC, never inside the spec
     region.                                                                               R4
  3. Update start with es[i]: an AtBand quote starts a run only if none is going (start is
     None); a quote that is not AtBand ends the run (None); a trade leaves start as it is.  R1, W1
  4. The pause latch: if haltAt is None, a run is going, and es[i].t - es[start.v].t >= PAUSE,
     then haltAt := Some(i). It comes AFTER step 3: es[i] itself may end the run.             R1
  5. Append Tradable(R, es[i]) && haltAt.None? to ok, AFTER step 4: the event at the pause
     is rejected.                                                                          R2
  6. Six invariants, each with its role:
       the length:                               |ok| == i                                 R2
       start starts a run up to i - 1:           start.Some? ==> start.v < i && …          W1
       no run up to i - 1 starts earlier:        forall k {:trigger LimitRun(R, es, k, i - 1)}
                                                   :: 0 <= k < i && … ==> …                R3, W1
       the pause is an expiry:                   haltAt.Some? ==> haltAt.v < i && …
       no expiry before i comes before haltAt:   forall h :: 0 <= h < i && … ==> …
       every ok so far is right:                 forall k :: 0 <= k < i ==> (ok[k] <==> …)
     (the last three are the ensures with i for |es|; they need no step of their own, see 7:
     the first three carry them).
  7. No step for these: Expired(R, es, i) when the latch closes (the run invariant, checked
     again at the end of the iteration, where its i - 1 is this i, mentions
     LimitRun(R, es, start.v, i), which is the witness), and "the first expiry" at
     h = i (every run start k is at or after start.v, and Mono gives the times). Every ensures
     is an invariant at i = |es|.                                                      R5, R6, W2
  Checkpoints (try each on a copy with tools/check-file <copy>; R = 100, so Lo = 95, Hi = 105).
  - Without the step-2 forall statement: one error, "this invariant could not be proved to be
    maintained by the loop", on the no-earlier-start invariant.
  - That invariant without its {:trigger}: it verifies, but with the warning "Could not find a
    trigger for this quantifier", which the checker counts as an error.
  - var start := None; with no type: Dafny infers Option<int>, so start.v may be negative.
    Two errors: "function precondition could not be proved" on the run invariant (related
    location: LimitRun's requires), and "index out of range" at es[start.v].
  - A trade that ends the run too: the maintained error on the no-earlier-start invariant.
    [Quote(0, 90, 95), Trade(5, 96), Quote(15, 90, 95)] must pause at 2 (the run began at 0).
  - Restarting the run at every AtBand quote (no "start is None" test): the same error.
    [Quote(0, 90, 95), Quote(15, 90, 95)] must pause at 1.
  - The latch test before step 3: the maintained error on the pause-is-an-expiry invariant,
    with a related location in Expired's body. [Quote(0, 90, 95), Quote(15, 99, 101)] must
    not pause: the second quote ends the run.
  - > PAUSE instead of >= PAUSE: the maintained error on the no-expiry-before-haltAt
    invariant ([Quote(0, 90, 95), Trade(15, 96)] expires at 1). The same error without the
    "haltAt is None" test ([Quote(0, 90, 95), Trade(15, 96), Trade(20, 96)] moves the pause
    from 1 to 2).
  - Step 5 before step 4: the maintained error on the ok invariant (Trade(15, 96) above is
    accepted at the pause).
  - Without the length invariant: "a postcondition could not be proved on this return path"
    on |ok| == |es|, plus the maintained error and "index out of range" on the ok invariant.
*/

// BEGIN SPEC
const PCT: int := 5
const PAUSE: int := 15

datatype Option<T> = None | Some(v: T)

datatype MdEvent = Quote(t: nat, bid: int, ask: int) | Trade(t: nat, px: int)

function Lo(R: int): int { R - R * PCT / 100 }

function Hi(R: int): int { R + R * PCT / 100 }

predicate Mono(es: seq<MdEvent>) {
  forall i, j :: 0 <= i < j < |es| ==> es[i].t <= es[j].t
}

predicate AtBand(R: int, e: MdEvent) {
  e.Quote? && (e.ask <= Lo(R) || e.bid >= Hi(R))
}

predicate LimitRun(R: int, es: seq<MdEvent>, k: int, h: int)
  requires 0 <= k <= h < |es|
{
  AtBand(R, es[k]) && forall j :: k <= j <= h && es[j].Quote? ==> AtBand(R, es[j])
}

ghost predicate Expired(R: int, es: seq<MdEvent>, h: int)
  requires 0 <= h < |es|
{
  exists k :: 0 <= k <= h && LimitRun(R, es, k, h) && es[h].t - es[k].t >= PAUSE
}

predicate Tradable(R: int, e: MdEvent) {
  e.Trade? && Lo(R) <= e.px <= Hi(R)
}

method Monitor(R: int, es: seq<MdEvent>) returns (ok: seq<bool>, haltAt: Option<nat>)
  requires R > 0
  requires Mono(es)
  ensures |ok| == |es|
  ensures haltAt.Some? ==> haltAt.v < |es| && Expired(R, es, haltAt.v)
  ensures forall h :: 0 <= h < |es| && Expired(R, es, h) ==> haltAt.Some? && haltAt.v <= h
  ensures forall i :: 0 <= i < |es| ==> (ok[i] <==> (Tradable(R, es[i]) && (haltAt.None? || i < haltAt.v)))
// END SPEC
{
  ok := [];
  haltAt := None;
  var start: Option<nat> := None;  // WHY: untyped, start is inferred Option<int>
  for i := 0 to |es|
    invariant |ok| == i
    invariant start.Some? ==> start.v < i && LimitRun(R, es, start.v, i - 1)
    // WHY: its only term has arithmetic (i - 1), and Dafny picks no such trigger: name it
    invariant forall k {:trigger LimitRun(R, es, k, i - 1)} ::
                0 <= k < i && LimitRun(R, es, k, i - 1) ==> start.Some? && start.v <= k
    invariant haltAt.Some? ==> haltAt.v < i && Expired(R, es, haltAt.v)
    invariant forall h :: 0 <= h < i && Expired(R, es, h) ==> haltAt.Some? && haltAt.v <= h
    invariant forall k :: 0 <= k < i ==> (ok[k] <==> (Tradable(R, es[k]) && (haltAt.None? || k < haltAt.v)))
  {
    forall k | 0 <= k < i { RunShrink(R, es, k, i); }
    var e := es[i];
    if e.Quote? {
      if AtBand(R, e) {
        if start.None? { start := Some(i); }
      } else {
        start := None;
      }
    }
    if haltAt.None? && start.Some? && e.t - es[start.v].t >= PAUSE {
      haltAt := Some(i);
    }
    ok := ok + [Tradable(R, e) && haltAt.None?];
  }
}

lemma RunShrink(R: int, es: seq<MdEvent>, k: int, i: int)
  requires 0 <= k < i < |es|
  ensures LimitRun(R, es, k, i) ==> LimitRun(R, es, k, i - 1)
{
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One pass with three pieces of state: the start of the current run (an Option, like R1's
    Mark), the pause latch haltAt (R1), and ok built by appending (R2). W1 is the run tracker;
    the exercise adds that trades never touch the run, the PAUSE test and ok.
H2. Six invariants (SKELETON step 6). The no-earlier-start one is about i - 1, so it needs the
    R3 trigger, and keeping it needs the R4 forall statement first in the body. Latch when
    haltAt is None, a run is going and it has lasted PAUSE; append ok after that test.
H3. invariant start.Some? ==> start.v < i && LimitRun(R, es, start.v, i - 1)
    invariant forall k {:trigger LimitRun(R, es, k, i - 1)} ::
                0 <= k < i && LimitRun(R, es, k, i - 1) ==> start.Some? && start.v <= k
    the link, stated below Monitor's body (outside the spec region):
              lemma RunShrink(R: int, es: seq<MdEvent>, k: int, i: int)
                requires 0 <= k < i < |es|
                ensures LimitRun(R, es, k, i) ==> LimitRun(R, es, k, i - 1) {}
              and first in the body: forall k | 0 <= k < i { RunShrink(R, es, k, i); }
*/
