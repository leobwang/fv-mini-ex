/* Guide for H088 (DHCP leases never double-assign an address).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole lemma on one line asks whether that lemma verifies.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/12_network_protocols/H088_dhcp_lease_clock_safety/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H088` runs every experiment and prints what it says.
  To try a change to the exercise itself, copy problem.dfy (or your solution) and run
  `tools/check-file <copy>` on it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no clients, no addresses, no
messages).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and `d.(f := v)`, sequences and
sequence update `s[i := v]`, sets, `forall`/`exists`, `if`), and a protocol as a state machine
with the three obligations of an inductive invariant (M138).
*/
module H088Guide {

  // ---- the guide's own objects -------------------------------------------------------------

  // A meeting room with a clock. Two people (Who: 0 and 1). The desk's record says who booked
  // the room (holder) and until when (until). badge[w] is the time until which w's badge opens
  // the door. GTick advances the clock. GBook(w, d): when the last booking has run out
  // (now >= until), w books the room for d ticks, and w's badge is set to the same end.
  // GSafe: no two people's badges open the door at once.
  type Who = i: int | 0 <= i < 2

  datatype G = G(now: nat, holder: Who, until: nat, badge: seq<nat>)

  ghost predicate GOk(g: G)
  {
    |g.badge| == 2
  }

  ghost predicate GInit(g: G)
  {
    g == G(0, 0, 0, [0, 0])
  }

  ghost predicate GTick(g: G, g': G)
  {
    && GOk(g)
    && g' == g.(now := g.now + 1)
  }

  ghost predicate GBook(g: G, g': G, w: Who, d: nat)
  {
    && GOk(g)
    && g.now >= g.until
    && g' == g.(holder := w, until := g.now + d, badge := g.badge[w := g.now + d])
  }

  ghost predicate GNext(g: G, g': G)
  {
    || GTick(g, g')
    || (exists w: Who, d: nat :: GBook(g, g', w, d))
  }

  ghost predicate Opens(g: G, w: Who)
    requires GOk(g)
  {
    g.now < g.badge[w]
  }

  ghost predicate GSafe(g: G)
  {
    && GOk(g)
    && forall v: Who, w: Who :: Opens(g, v) && Opens(g, w) ==> v == w
  }

  // The room's invariant: the badge of anyone but the holder has run out, and the holder's badge
  // ends no later than the booking.
  ghost predicate RoomInv(g: G)
  {
    && GOk(g)
    && (forall w: Who :: w != g.holder ==> g.badge[w] <= g.now)   // ◀ R1
    && g.badge[g.holder] <= g.until                              // ◀ R1
  }

  // GTrace(t): t starts at GInit and each state is one GNext step after the one before.
  ghost predicate GTrace(t: seq<G>)
  {
    |t| >= 1 && GInit(t[0]) && forall k :: 0 <= k < |t| - 1 ==> GNext(t[k], t[k + 1])
  }

  // A tag with a number id and a value v.
  datatype Tag = Tag(id: int, v: int)

  // A stopwatch: now is the clock, start the time the button was last pressed, lap the last
  // reading. WTick and WJump(d) advance the clock (by 1, by d), WPress restarts, WRead reads.
  datatype W = W(now: int, start: int, lap: int)

  ghost predicate WTick(w: W, w': W)
  {
    w' == w.(now := w.now + 1)
  }

  ghost predicate WJump(w: W, w': W, d: nat)
  {
    w' == w.(now := w.now + d)
  }

  ghost predicate WPress(w: W, w': W)
  {
    w' == w.(start := w.now)
  }

  ghost predicate WRead(w: W, w': W)
  {
    w' == w.(lap := w.now - w.start)
  }

  ghost predicate WNext(w: W, w': W)
  {
    || WTick(w, w')
    || (exists d: nat :: WJump(w, w', d))
    || WPress(w, w')
    || WRead(w, w')
  }

  ghost predicate WInv(w: W)
  {
    && w.lap >= 0
    && w.start <= w.now     // ◀ R3
  }

  // Doubling(t): t starts at 0 and each element is 2 more than the one before.
  ghost predicate Doubling(t: seq<int>)
  {
    |t| >= 1 && t[0] == 0 && forall k :: 0 <= k < |t| - 1 ==> t[k + 1] == t[k] + 2
  }

  // ==== Part R ===============================================================================

  // R1 · a timed fact, "each value is past, or backed by the current record" (see RoomInv),
  // changes the GOAL of the next-state lemma: after each step every value must again be past or
  // backed. Being past is about the clock alone, and a tick keeps it by itself, because now only
  // grows. Being backed ties the value to a record (here the desk's holder and until). When a
  // step replaces the record, its guard (GBook's now >= until) makes every value backed by the
  // old record past: it ends no later than until, which is no later than now. RoomInv splits the
  // two cases by person (whoever is not the holder is past); other models need a different split.
  // Without the past case, nothing covers a badge after its booking is replaced; without the
  // backed case, a fresh booking is covered by nothing.
  // ? lemma R1_safe_only(g: G, g': G) requires GSafe(g) && GNext(g, g') ensures GSafe(g') {}
  // ? lemma R1_no_guard(g: G, g': G, w: Who, d: nat) requires RoomInv(g) && g' == g.(holder := w, until := g.now + d, badge := g.badge[w := g.now + d]) ensures RoomInv(g') {}
  lemma R1_init(g: G)
    requires GInit(g)
    ensures RoomInv(g)
  {
  }

  lemma R1_next(g: G, g': G)
    requires RoomInv(g) && GNext(g, g')
    ensures RoomInv(g')
  {
  }

  lemma R1_safe(g: G)
    requires RoomInv(g)
    ensures GSafe(g)
  {
  }

  // R2 · a bound on ids, `forall x :: x in S ==> x.id < next`, changes the CONTEXT: no member
  // has the id next, so every fact keyed on `x.id == next` holds vacuously, whatever it says.
  // The bound is kept by a step that hands out next and then raises it by 1 (the probe). This
  // is how a fresh id works: a new record keyed on next cannot pick up an old member.
  lemma R2_fresh(S: set<Tag>, next: int, cap: int)
    requires forall x :: x in S ==> x.id < next      // ◀ R2
    ensures forall x :: x in S && x.id == next ==> x.v <= cap
  {
    // ? assert forall x :: x in S + {Tag(next, cap + 1)} ==> x.id < next + 1;
  }

  // R3 · a supporting conjunct changes the GOAL LIST of the next-state lemma: the lemma may
  // assume it before the step and must prove it after. `w.lap >= 0` alone is not kept: WRead
  // stores now - start, and nothing says start is in the past. The conjunct marked R3 says so.
  // When it is missing, the error's related location names the conjunct the step BROKE
  // (`w.lap >= 0`), not the one that is missing: read it as "what must be true before the step
  // for it to keep this line?".
  lemma R3_next(w: W, w': W)
    requires WInv(w) && WNext(w, w')
    ensures WInv(w')
  {
  }

  // R4 · one `if Step(w, w') { assert P(w'); }` per step changes the GOAL LIST: each branch is
  // its own goal, and the failing assert sits in the branch of the step that breaks P. A step
  // with a parameter gets `if exists d: nat :: Step(w, w', d) { … }`, the same form as in Next.
  // A failed assert is assumed after it, so the next-state lemma's own error goes away; delete
  // the branches once you have read them.
  lemma R4_which(w: W, w': W)
    requires w.lap >= 0 && WNext(w, w')
  {
    // ? if WTick(w, w') { assert w'.lap >= 0; }
    // ? if exists d: nat :: WJump(w, w', d) { assert w'.lap >= 0; }
    // ? if WPress(w, w') { assert w'.lap >= 0; }
    // ? if WRead(w, w') { assert w'.lap >= 0; }
  }

  // R5 · an induction over an index, `lemma {:induction false} L(t, k)` with the call L(t, k - 1),
  // changes the CONTEXT: L's `ensures` at k - 1 becomes known (the induction hypothesis), and
  // with the link between t[k - 1] and t[k] Dafny gets it at k. `{:induction false}` stops Dafny
  // from looking for the hypothesis by itself, so the call is visibly the step. Then
  // `forall k | R(k) ensures Q(k) { L(t, k); }` gives the fact at every index at once.
  lemma {:induction false} R5_even(t: seq<int>, k: nat)
    requires Doubling(t) && k < |t|
    ensures t[k] % 2 == 0
  {
    if k > 0 {
      // ? assert t[k - 1] % 2 == 0;
      R5_even(t, k - 1);   // ◀ R5
    }
  }

  lemma {:induction false} R5_all(t: seq<int>)
    requires Doubling(t)
    ensures forall k :: 0 <= k < |t| ==> t[k] % 2 == 0
  {
    forall k | 0 <= k < |t| ensures t[k] % 2 == 0 { R5_even(t, k); }   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R5: GSafe holds in every state of every run of the room. W1_inv: RoomInv at every
  // index, by induction on k: at 0 from GInit, at k from k - 1 and the GNext step between them
  // (R1_init and R1_next say both hold; Dafny unfolds them here by itself). W1_safe: at every
  // index at once.
  lemma {:induction false} W1_inv(t: seq<G>, k: nat)
    requires GTrace(t) && k < |t|
    ensures RoomInv(t[k])
  {
    if k > 0 {
      W1_inv(t, k - 1);   // ◀ W1
    }
  }

  lemma {:induction false} W1_safe(t: seq<G>)
    requires GTrace(t)
    ensures forall k :: 0 <= k < |t| ==> GSafe(t[k])
  {
    forall k | 0 <= k < |t| ensures GSafe(t[k]) { W1_inv(t, k); }   // ◀ W1
  }
}
