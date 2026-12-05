/* Guide for H124 (RC transport with 24-bit PSNs over a lossy fabric).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/18_rdma_and_collectives/H124_rc_transport_psn24/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H124` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no packets, PSNs, ACKs or
queue pairs: a jar of deli tickets, a 2-digit ticket board, and a counter machine).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and datatype update `d.(f := v)`,
sequences, multisets, `%`), and from earlier problems: a protocol as Init, a Step datatype,
NextStep and Next, with `var st :| NextStep(s, s', st); match st` naming the step (M211), one lemma
per step and the induction along a trace (H083).
*/
module H124Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A deli hands out numbered tickets 0, 1, 2, ... but its paper tickets and its board print only
  // the last two digits: ticket n is printed as n % FULL. A Ticket is the printed digits together
  // with the true number num, a ghost field (lemmas and asserts may read it, compiled code may
  // not). AllAbove(m, lo): every ticket in the jar m has number at least lo.
  const FULL: int := 100
  const HALF: int := 50
  datatype Ticket = Ticket(digits: int, ghost num: int)

  ghost predicate AllAbove(m: multiset<Ticket>, lo: int) { forall x :: x in m ==> x.num >= lo }

  // The board shows b (2 digits). Call(r, b) answers a customer holding printed ticket r: Now if
  // r is b, Served if r is one of the HALF numbers just before b (going back past 0), Waiting
  // otherwise. CallInt is the same answer on true numbers.
  datatype Turn = Now | Served | Waiting

  function Call(r: int, b: int): Turn
    requires 0 <= r < FULL && 0 <= b < FULL
  {
    if r == b then Now else if (b - r) % FULL <= HALF then Served else Waiting
  }

  ghost function CallInt(n: int, b: int): Turn
  {
    if n == b then Now else if n < b then Served else Waiting
  }

  // The deli as a machine: the board, the true number being served (ghost), and the jar of
  // tickets people still hold (ghost, because a Ticket has a ghost field). Good(d): the board
  // shows the served number's digits, and every ticket in the jar is printed right and lies
  // within 10 of the served number. Show(d, d', x): someone shows ticket x; on Now the board
  // moves on, on Served the deli prints a "you were number b - 1" slip back into the jar, on
  // Waiting nothing but the ticket's removal happens.
  datatype Deli = Deli(board: int, ghost served: int, ghost jar: multiset<Ticket>)

  ghost predicate TicketOK(d: Deli, x: Ticket)
  {
    && 0 <= x.digits < FULL && x.digits == x.num % FULL
    && d.served - 10 <= x.num             // ◀ W1
    && x.num <= d.served + 10
  }

  ghost predicate Good(d: Deli)
  {
    && 0 <= d.board < FULL && d.board == d.served % FULL
    && (forall x :: x in d.jar ==> TicketOK(d, x))
  }

  ghost predicate Show(d: Deli, d': Deli, x: Ticket)
    requires 0 <= x.digits < FULL && 0 <= d.board < FULL
  {
    match Call(x.digits, d.board)
    case Now => d' == d.(board := (d.board + 1) % FULL, served := d.served + 1,
                         jar := d.jar - multiset{x})
    case Served => d' == d.(jar := d.jar - multiset{x} + multiset{Ticket((d.board - 1) % FULL, d.served - 1)})
    case Waiting => d' == d.(jar := d.jar - multiset{x})
  }

  // A counter machine: it starts at 0 and moves by 2 either way. GTrace(t): t starts at GInit and
  // takes one GNext step at a time.
  datatype G = G(x: int)
  ghost predicate GInit(g: G) { g.x == 0 }
  ghost predicate GNext(g: G, g': G) { g'.x == g.x + 2 || g'.x == g.x - 2 }
  ghost predicate GTrace(t: seq<G>)
  {
    |t| >= 1 && GInit(t[0]) && forall k :: 0 <= k < |t| - 1 ==> GNext(t[k], t[k + 1])
  }

  // ==== Part R ===============================================================================

  // R1 · a per-element fact over a multiset, `forall x :: x in m ==> P(x)`, changes the CONTEXT
  // for every multiset built from m by taking out a copy (m - multiset{x}) or putting in a copy of
  // something already there (m + multiset{x}): both get the fact with no step. A new element y
  // needs P(y) itself. The fact talks about a bound lo; if lo moves up (the probe), nothing old is
  // known to meet the new bound.
  lemma R1_jar(m: multiset<Ticket>, x: Ticket, y: Ticket, lo: int)
    requires x in m
    requires AllAbove(m, lo)              // ◀ R1
    requires y.num >= lo
    ensures AllAbove(m - multiset{x}, lo)
    ensures AllAbove(m + multiset{x}, lo)
    ensures AllAbove(m + multiset{y}, lo)
  {
    // ? assert x.num >= lo;
    // ? assert AllAbove(m, lo + 1);
  }

  // R2 · `%` by a constant, inside a window. Call on printed digits gives the true answer
  // CallInt exactly when the ticket's number lies less than HALF away from the board's number,
  // on both sides. The verifier proves it with no step once both window bounds are in the context.
  // Without the lower bound, n could be b - FULL: the same digits as b, so Call says Now, but
  // that customer was served long ago. The probe: equal digits mean equal numbers, inside the
  // window.
  lemma R2_window(n: int, b: int)
    requires 0 <= n && 0 <= b
    requires b - HALF <= n                // ◀ R2
    requires n < b + HALF
    ensures Call(n % FULL, b % FULL) == CallInt(n, b)
  {
    // ? assert n % FULL == b % FULL ==> n == b;
  }

  // R3 · a distance on the printed digits, measured from a lower bound lo. Tickets lo .. hi - 1
  // are open (hi - lo <= 30), and the printed distance (r - lo % FULL) % FULL from lo to a ticket
  // is its true distance when the ticket is open. A ticket below lo is stale: its printed
  // distance wraps round to near FULL, so it is never below the open span's distance, but only
  // if the ticket is not too old (the step: at most 40 below hi). The probes: the open span's
  // printed distance is its true one, and the stale ticket's is its true one plus FULL.
  lemma R3_stale(n: int, lo: int, hi: int)
    requires 0 <= lo <= hi <= lo + 30
    requires hi - 40 <= n                 // ◀ R3
    requires n < lo
    ensures (n % FULL - lo % FULL) % FULL >= (hi % FULL - lo % FULL) % FULL
  {
    // ? assert (hi % FULL - lo % FULL) % FULL == hi - lo;
    // ? assert (n % FULL - lo % FULL) % FULL == n - lo + FULL;
  }

  // R4 · a fact about `%` as its own lemma, called where it is needed, changes the CONTEXT: the
  // call adds its ensures at the arguments given. Shift alone verifies with an empty body. Inside
  // a step lemma about a whole machine the same fact is one of many things to find, and the
  // verifier runs out of resource before it finds it. Here the Served slip prints
  // (board - 1) % FULL with board == served % FULL, and Good wants (served - 1) % FULL.
  lemma Shift(x: int, k: int)
    ensures (x % FULL + k) % FULL == (x + k) % FULL
  {
  }

  lemma R4_slip(d: Deli, d': Deli, x: Ticket)
    requires Good(d) && x in d.jar && x.num < d.served && Show(d, d', x)
    ensures Good(d')
  {
    Shift(d.served, -1);                  // ◀ R4
  }

  // R5 · `{:induction false}` with a recursive call `R5_at(t, k - 1);` changes the CONTEXT: the
  // lemma's ensures at index k - 1, the induction hypothesis, becomes known, and with
  // GNext(t[k - 1], t[k]) (known from GTrace, the probe) it gives the ensures at k. Without the
  // call nothing is known about t[k - 1]. (`{:induction false}` keeps Dafny from trying an
  // induction of its own; the exercise's TraceSafe carries it.)
  lemma {:induction false} R5_at(t: seq<G>, k: int)
    requires GTrace(t) && 0 <= k < |t|
    ensures t[k].x % 2 == 0
  {
    if k > 0 {
      // ? assert GNext(t[k - 1], t[k]);
      R5_at(t, k - 1);                    // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the board's answer to a ticket in the jar is the true answer. Good says, for
  // every ticket in the jar (R1), that it is printed right and lies within 10 of the served
  // number on both sides, which puts it inside R2's window: the verifier then needs no step. The
  // step is the lower half of that bound, in TicketOK above. Without it, an old ticket with the
  // board's digits would be called Now.
  lemma W1_exact(d: Deli, x: Ticket)
    requires Good(d) && x in d.jar
    ensures Call(x.digits, d.board) == CallInt(x.num, d.served)
  {
    // ? assert d.served - HALF <= x.num < d.served + HALF;
  }

  // W2 · R5 + a forall statement: the fact at every index of a trace. The forall statement proves
  // its ensures for an arbitrary k (here by R5 at k), and then the whole `forall k` is known.
  lemma {:induction false} W2_all(t: seq<G>)
    requires GTrace(t)
    ensures forall k :: 0 <= k < |t| ==> t[k].x % 2 == 0
  {
    forall k | 0 <= k < |t| ensures t[k].x % 2 == 0 {
      R5_at(t, k);                        // ◀ W2
    }
  }
}
