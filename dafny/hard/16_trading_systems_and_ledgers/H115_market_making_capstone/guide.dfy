/* Guide for H115 (Market maker against an adversarial market).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/16_trading_systems_and_ledgers/H115_market_making_capstone/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H115` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy problem.dfy or your work to any
    other file name and run `tools/check-file <copy>` on it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a theatre box office).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes and `match`, sequences
and slices), and a recursive lemma call as an induction hypothesis (M185).
*/
module H115Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A theatre box office with CAP seats. A hold reserves some seats in one row for a customer
  // who has not paid yet: the customer may still pay for some or all of them (Pay), or the hold
  // may lapse (Lapse). sold counts the seats paid for, and takings logs each payment's seats.
  // A Req is one request at the window: Reserve(n) seats, Pay(n) of the held seats, or Lapse.
  // Maybe is the guide's own optional value: Empty, or Has(item).
  datatype Maybe<T> = Empty | Has(item: T)
  datatype Hold = Hold(row: int, seats: nat)
  datatype Box = Box(sold: int, hold: Maybe<Hold>, takings: seq<nat>)
  datatype Req = Reserve(n: nat) | Pay(n: nat) | Lapse

  const CAP: int := 8

  function Held(h: Maybe<Hold>): nat { if h.Has? then h.item.seats else 0 }
  function Total(s: seq<nat>): int { if |s| == 0 then 0 else s[0] + Total(s[1..]) }
  function Smaller(x: int, y: int): int { if y < x then y else x }

  // ==== Part R ===============================================================================

  // R1 · a datatype update with a `var` in a function body, `var h := e; b.(hold := h)`,
  // changes the CONTEXT: the result's hold is h, and every field the update does not name
  // (sold, takings) equals b's, with no step. Reading a field of a Maybe, h.item, adds the goal
  // h.Has?: the verifier must know which constructor built h.
  function R1_open(b: Box, n: nat): Box {
    var h := if b.hold.Empty? && 0 < n && b.sold + n <= CAP then Has(Hold(1, n)) else b.hold;
    b.(hold := h)
  }

  lemma R1_probe(b: Box, n: nat)
    requires b.hold.Empty? && 0 < n && b.sold + n <= CAP
  {
    var t := R1_open(b, n);
    // ? assert t.sold == b.sold && t.takings == b.takings;
    // ? assert t.hold.item.seats == n;
    // ? assert R1_open(b, 0).hold.item.seats == 0;
  }

  // R2 · a value stored into a `nat` (a field Hold(row, seats: nat), a `var x: nat`) changes
  // the GOAL: the verifier must prove the value is >= 0. Inside `if room > 0 then … else …` the
  // guard is known in the then-branch, so Smaller(n, room) passes there; computed before the
  // `if`, the same expression has no guard and fails.
  function R2_offer(b: Box, n: nat): Maybe<Hold> {
    var room := CAP - b.sold - Held(b.hold);
    // ? var seats: nat := Smaller(n, room);
    if room > 0 then Has(Hold(1, Smaller(n, room))) else Empty
  }

  // R3 · strengthening an invariant changes the GOAL LIST: the property you want ("never more
  // than CAP seats sold") is not kept by a payment, because a payment turns held seats into
  // sold ones. An invariant that also counts what may still happen (the seats on hold) is kept,
  // and implies the property. Pay_ is the frozen payment: a payment the box office would never
  // see (no hold, 0 seats, more seats than held) changes nothing.
  function Pay_(b: Box, n: nat): Box {
    if b.hold.Empty? || n == 0 || n > b.hold.item.seats then b
    else
      var left := if n == b.hold.item.seats then Empty else Has(Hold(b.hold.item.row, b.hold.item.seats - n));
      b.(sold := b.sold + n, hold := left, takings := b.takings + [n])
  }

  predicate R3_Ok(b: Box) {
    && b.sold <= CAP
    && b.sold + Held(b.hold) <= CAP        // ◀ R3
  }

  lemma R3_pay(b: Box, n: nat)
    requires R3_Ok(b)
    ensures R3_Ok(Pay_(b, n))
  {
  }

  // R4 · a head-first sum on an append, `assert (s + [x])[1..] == s[1..] + [x];` plus the
  // recursive call, changes the CONTEXT. Total peels off the FIRST element, so Total(s + [x])
  // unfolds to s[0] + Total((s + [x])[1..]); the assert rewrites the tail as s[1..] + [x],
  // where the recursive call (the induction hypothesis) applies. {:induction false}: without
  // it Dafny makes the recursive call for you.
  lemma {:induction false} R4_append(s: seq<nat>, x: nat)
    ensures Total(s + [x]) == Total(s) + x
  {
    if |s| > 0 {
      assert (s + [x])[1..] == s[1..] + [x];   // ◀ R4
      R4_append(s[1..], x);                     // ◀ R4
    }
  }

  // R5 · a lemma call inside the branch where the event happens, `L(args);`, changes the
  // CONTEXT: L's ensures holds at exactly those arguments. The arguments must name the same
  // terms the function builds (here the seats paid, n, appended to takings), and may read
  // b.hold.item only where the branch guard says b.hold.Has?.
  lemma R5_books(b: Box, n: nat)
    requires b.sold == Total(b.takings)
    ensures Pay_(b, n).sold == Total(Pay_(b, n).takings)
  {
    // ? R4_append(b.takings, b.hold.item.seats);
    if b.hold.Has? && 0 < n <= b.hold.item.seats {
      R4_append(b.takings, n);                  // ◀ R5
    }
  }

  // R6 · induction over a run defined by its LAST request changes the CONTEXT. Play(b, reqs)
  // applies the requests in order; for a nonempty run it is Do(Play(b, p), reqs[|reqs| - 1])
  // with p the run without its last request. The recursive call on p (the induction
  // hypothesis) gives the fact for Play(b, p); the last request then has to keep it. Here the
  // request keeps it by itself.
  function Do(b: Box, a: Req): Box {
    match a
    case Reserve(n) => b.(hold := if b.hold.Empty? then R2_offer(b, n) else b.hold)
    case Pay(n) => Pay_(b, n)
    case Lapse => b.(hold := Empty)
  }

  function Play(b: Box, reqs: seq<Req>): Box {
    if |reqs| == 0 then b else Do(Play(b, reqs[..|reqs| - 1]), reqs[|reqs| - 1])
  }

  const B0: Box := Box(0, Empty, [])

  lemma {:induction false} R6_takings(reqs: seq<Req>)
    ensures forall k :: 0 <= k < |Play(B0, reqs).takings| ==> Play(B0, reqs).takings[k] > 0
  {
    if |reqs| > 0 {
      R6_takings(reqs[..|reqs| - 1]);           // ◀ R6
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R5 + R6: never more than CAP seats sold, and the books balance, for EVERY
  // sequence of requests. The property alone is not inductive (R3), so the induction is on the
  // stronger W1_Inv; one `match` on the last request gives one goal per kind of request, and only
  // the payment needs a lemma (R5). The property then follows from W1_Inv in one call.
  predicate W1_Inv(b: Box) {
    && b.sold + Held(b.hold) <= CAP
    && b.sold == Total(b.takings)
  }

  lemma {:induction false} W1_run(reqs: seq<Req>)
    ensures W1_Inv(Play(B0, reqs))
  {
    if |reqs| > 0 {
      var p := reqs[..|reqs| - 1];
      W1_run(p);                                // ◀ W1
      var b := Play(B0, p);
      match reqs[|reqs| - 1]
      case Reserve(n) => {}
      case Pay(n) => {
        R5_books(b, n);                         // ◀ W1
      }
      case Lapse => {}
    }
  }

  lemma W1_safe(reqs: seq<Req>)
    ensures Play(B0, reqs).sold <= CAP
  {
    // ? assert Play(B0, reqs).sold <= CAP;
    W1_run(reqs);                               // ◀ W1
  }
}
