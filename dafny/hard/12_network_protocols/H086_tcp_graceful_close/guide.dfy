/* Guide for H086 (FIN takes a sequence number: graceful close).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/12_network_protocols/H086_tcp_graceful_close/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H086` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy problem.dfy anywhere and run `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no streams, no segments, no
connection states).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and datatype update `d.(f := v)`,
sequences, sets, `exists`/`forall`), and the topic's mediums (a protocol as Init/Next with named
steps, the three obligations of an inductive invariant).
*/
module H086Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A packing box goes Open -> Locked -> Sealed. Fill adds an item while it is Open; Lock closes
  // it once it holds exactly 3 items; Seal seals a Locked box. We want: a sealed box holds 3 items.
  datatype Phase = Open | Locked | Sealed
  datatype Box = Box(ph: Phase, items: int)

  ghost predicate Fill(b: Box, b': Box) { b.ph == Open && b' == b.(items := b.items + 1) }
  ghost predicate Lock(b: Box, b': Box) { b.ph == Open && b.items == 3 && b' == b.(ph := Locked) }
  ghost predicate Seal(b: Box, b': Box) { b.ph == Locked && b' == b.(ph := Sealed) }
  ghost predicate BoxStep(b: Box, b': Box) { Fill(b, b') || Lock(b, b') || Seal(b, b') }

  // A meter with a counter c that only grows (Inc). Report puts the current value into the set
  // reports, where it stays forever. Read sees a reported 5 and sets full. We want: full means
  // the counter has reached 5.
  datatype Meter = Meter(c: int, reports: set<int>, full: bool)

  ghost predicate Inc(m: Meter, m': Meter) { m' == m.(c := m.c + 1) }
  ghost predicate Report(m: Meter, m': Meter) { m' == m.(reports := m.reports + {m.c}) }
  ghost predicate Read(m: Meter, m': Meter, v: int) { v in m.reports && v == 5 && m' == m.(full := true) }
  ghost predicate MeterStep(m: Meter, m': Meter)
  {
    Inc(m, m') || Report(m, m') || exists v: int :: Read(m, m', v)
  }

  // Two slots, 0 and 1, and a named predicate about one slot of two sequences.
  type Two = i: int | 0 <= i < 2

  ghost predicate Below(a: seq<int>, b: seq<int>, i: Two)
    requires |a| == 2 && |b| == 2
  {
    a[i] <= b[i]
  }

  // Two meters side by side: cs[i] is meter i's counter, and reps is the set of every report
  // Rep(i, v) ever made (meter i showed v). Stale(p, i): every report of meter i is at most its
  // counter now.
  datatype Rep = Rep(who: Two, v: int)
  datatype Pair = Pair(cs: seq<int>, reps: set<Rep>)

  ghost predicate PInc(p: Pair, p': Pair, i: Two)
  {
    |p.cs| == 2 && p' == p.(cs := p.cs[i := p.cs[i] + 1])
  }
  ghost predicate PReport(p: Pair, p': Pair, i: Two)
  {
    |p.cs| == 2 && p' == p.(reps := p.reps + {Rep(i, p.cs[i])})
  }
  ghost predicate PStep(p: Pair, p': Pair)
  {
    || (exists i: Two :: PInc(p, p', i))
    || (exists i: Two :: PReport(p, p', i))
  }
  ghost predicate Stale(p: Pair, i: Two)
    requires |p.cs| == 2
  {
    forall r :: r in p.reps && r.who == i ==> r.v <= p.cs[i]
  }
  ghost predicate PInv(p: Pair)
  {
    && |p.cs| == 2
    && (forall i: Two :: Stale(p, i))
  }

  // ==== Part R ===============================================================================

  // R1 · a state-indexed conjunct `ph == P ==> fact` changes the CONTEXT and the GOAL of the step
  // lemma: it may be assumed of the old state, and must be proved again of the new one. "A sealed
  // box holds 3 items" is true on every run but not inductive: from a Locked box with 0 items,
  // which no run reaches, Seal gives a sealed empty box (the first probe). The fix is a fact about
  // the state BEFORE Sealed: every Locked box holds 3 items. Each phase that leads into the one
  // you care about needs its own line, back to a phase where a step establishes the fact.
  ghost predicate BoxInv(b: Box)
  {
    && (b.ph == Sealed ==> b.items == 3)   // what we want
    && (b.ph == Locked ==> b.items == 3)   // ◀ R1
  }

  lemma R1_phase(b: Box, b': Box)
    requires BoxInv(b) && BoxStep(b, b')
    ensures BoxInv(b')
  {
    // ? assert Seal(Box(Locked, 0), Box(Sealed, 0));
    // ? assert BoxInv(Box(Locked, 0));
  }

  // R2 · a conjunct about every member of a set that only grows, `forall v :: v in reports ==>
  // v <= c`, changes the CONTEXT and the GOAL. A report is a stale copy of the counter: it was
  // equal to c when sent, and c only grows, so it stays at most c. Read then turns "a 5 was
  // reported" into "c >= 5". Without the conjunct, a state with a 5 in reports and c == 0 (no run
  // reaches it) lets Read set full early: the first probe.
  ghost predicate MeterInv(m: Meter)
  {
    && (m.full ==> m.c >= 5)                         // what we want
    && (forall v :: v in m.reports ==> v <= m.c)     // ◀ R2
  }

  lemma R2_stale(m: Meter, m': Meter)
    requires MeterInv(m) && MeterStep(m, m')
    ensures MeterInv(m')
  {
    // ? assert Read(Meter(0, {5}, false), Meter(0, {5}, true), 5);
    // ? assert MeterInv(Meter(0, {5}, false));
  }

  // R3 · `r <= d` on sequences (r is a prefix of d) changes the CONTEXT. The verifier knows its
  // length fact, that appending d's next element keeps it a prefix, and that a prefix of full
  // length is d itself, with no step: the three probes that verify. Appending any other value is
  // not known to keep it (the last probe).
  lemma R3_prefix(r: seq<int>, d: seq<int>)
    requires r <= d
  {
    // ? assert |r| <= |d|;
    // ? assert |r| < |d| ==> r + [d[|r|]] <= d;
    // ? assert |r| == |d| ==> r == d;
    // ? assert r + [7] <= d;
  }

  // R4 · `assert Below(a, b, i);` inside a forall statement changes the CONTEXT. A forall fact
  // whose body is a named predicate, `forall i: Two :: Below(a, b, i)`, is used only at a term
  // Below(a, b, t). The goal Below(a, c, i) unfolds to a[i] <= c[i] and mentions no such term, so
  // the fact never fires for it, although a concrete slot does (the probe: the term Below(a, b, 0)
  // is right there). The forall statement names an arbitrary i; the assert puts the term
  // Below(a, b, i) in.
  lemma R4_each(a: seq<int>, b: seq<int>, c: seq<int>)
    requires |a| == 2 && |b| == 2 && |c| == 2
    requires forall i: Two :: Below(a, b, i)
    requires forall i :: 0 <= i < 2 ==> b[i] <= c[i]
    ensures forall i: Two :: Below(a, c, i)
  {
    // ? assert Below(a, b, 0);
    forall i: Two ensures Below(a, c, i) {
      assert Below(a, b, i);   // ◀ R4
    }
  }

  // R5 · a recursive lemma call on an index changes the CONTEXT: R5_at(b, k - 1) is the
  // induction hypothesis, the fact at k - 1, and the requires about neighbours carries it to k.
  // R5_all has the shape of a trace proof: a forall statement WITH an ensures, calling R5_at at
  // every index.
  lemma R5_at(b: seq<int>, k: int)
    requires |b| >= 1 && b[0] % 2 == 0
    requires forall j :: 0 <= j < |b| - 1 ==> b[j + 1] == b[j] + 2
    requires 0 <= k < |b|
    ensures b[k] % 2 == 0
  {
    if k > 0 {
      // ? assert b[k] == b[k - 1] + 2;
      R5_at(b, k - 1);   // ◀ R5
    }
  }

  lemma R5_all(b: seq<int>)
    requires |b| >= 1 && b[0] % 2 == 0
    requires forall j :: 0 <= j < |b| - 1 ==> b[j + 1] == b[j] + 2
    ensures forall k :: 0 <= k < |b| ==> b[k] % 2 == 0
  {
    forall k | 0 <= k < |b| ensures b[k] % 2 == 0 {
      R5_at(b, k);   // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R4: PStep keeps PInv. Stale is R2's stale-copy conjunct, stated once for one meter
  // and quantified over both by PInv. The step lemma proves Stale(p', i) for an arbitrary i in a
  // forall statement, and mentions the old fact Stale(p, i) so that PInv's forall fires (R4).
  lemma W1_pair(p: Pair, p': Pair)
    requires PInv(p) && PStep(p, p')
    ensures PInv(p')
  {
    // ? assert forall i: Two :: Stale(p, i);
    forall i: Two ensures Stale(p', i) {
      // ? assert Stale(p', i);
      assert Stale(p, i);   // ◀ W1
    }
  }
}
