/* Guide for H113 (Feed recovery with reorder buffer and snapshot).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe may also be
    an alternative line (an invariant, say) that shows what goes wrong without the step.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/16_trading_systems_and_ledgers/H113_feed_recovery_reorder_buffer/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H113` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a trail of flags, a stamp
album and raffle tickets; no feed, no order book, no log).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` and `for` loops with invariants,
datatypes, sequences and slices `s[..k]`, sets and maps `m[k := v]`, `k in m`, `m - {k}`), and
classes with `var` fields, `reads this` and `modifies this` (M192).
*/
module H113Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A ballot count. A vote is a candidate number; Bump adds one vote for candidate c to the map
  // from candidate to votes. Tally(vs) is the count after the votes vs, starting from the empty
  // map. Like most recursive spec functions on sequences it peels off the LAST vote.
  function Bump(m: map<nat, nat>, c: nat): map<nat, nat> {
    m[c := (if c in m then m[c] else 0) + 1]
  }

  ghost function Tally(vs: seq<nat>): map<nat, nat> {
    if |vs| == 0 then map[] else Bump(Tally(vs[..|vs| - 1]), vs[|vs| - 1])
  }

  // A trail with numbered posts 0..last. A hiker stands at post at; flags is the set of posts
  // that still have a flag planted. Walking on collects the flag at the hiker's post and moves on.
  class Trail {
    ghost const last: nat
    var at: nat
    var flags: set<nat>
  }

  // A raffle ticket: its number no and the row of its holder. Nums(ts) is the set of numbers
  // drawn in ts.
  datatype Ticket = Ticket(no: nat, row: nat)

  function Nums(ts: seq<Ticket>): set<nat> {
    set k | 0 <= k < |ts| :: ts[k].no
  }

  // ==== Part R ===============================================================================

  // R1 · `assert vs[..k + 1][..k] == vs[..k];` changes the CONTEXT. To unfold Tally(vs[..k + 1])
  // one vote, the verifier needs "vs[..k + 1] without its last element is vs[..k]". It does not
  // see that by itself: the assert makes it compare the two sequences element by element
  // (extensionality), and afterwards Tally(vs[..k + 1]) unfolds to Bump(Tally(vs[..k]), vs[k]).
  lemma R1_unfold(vs: seq<nat>, k: nat)
    requires k < |vs|
    ensures Tally(vs[..k + 1]) == Bump(Tally(vs[..k]), vs[k])
  {
    assert vs[..k + 1][..k] == vs[..k];   // ◀ R1
  }

  // R2 · `decreases e` on a loop changes the GOAL LIST. Dafny guesses a measure only from a
  // comparison guard (`i < n` gives n - i); for a membership guard `h in rungs` it guesses none
  // and reports that it cannot prove termination. With `decreases top + 1 - h` it proves that
  // every pass lowers the measure and that the measure is >= 0 at the start of a pass: the guard
  // and the requires give h <= top there (the probe).
  method R2_ladder(rungs: set<nat>, top: nat) returns (h: nat)
    requires forall r :: r in rungs ==> r <= top
    ensures h !in rungs
  {
    h := 0;
    while h in rungs
      decreases top + 1 - h   // ◀ R2
    {
      // ? assert h <= top;
      h := h + 1;
    }
  }

  // R3 · a loose loop invariant changes the GOAL LIST. The postcondition says every flag left is
  // strictly ahead of q, but that is false at entry when q itself has a flag, and false again
  // after any pass that lands on a flag: it holds only once the loop stops. The invariant is the
  // loose form (q <= t); the negated guard, q !in left, turns it into the strict form at the
  // exit. Its bound `<= top` is also what keeps the measure >= 0. The probe adds the strict
  // form as an invariant: it fails on entry.
  method R3_loose(flags: set<nat>, p: nat, top: nat) returns (q: nat, left: set<nat>)
    requires forall t :: t in flags ==> p <= t <= top
    ensures forall t :: t in left ==> q < t
  {
    q, left := p, flags;
    while q in left
      invariant forall t :: t in left ==> q <= t <= top   // ◀ R3
      // ? invariant forall t :: t in left ==> q < t
      decreases top + 1 - q
    {
      left := left - {q};
      q := q + 1;
    }
  }

  // R4 · `old(e)` in a loop invariant changes the GOAL LIST. In a method, old(tr.flags) is the
  // field's value when the METHOD started, also inside a loop. So an invariant can relate the
  // current state to the entry state, here: every flag planted at entry is behind the hiker or
  // still planted. A loop that writes tr forgets every fact about tr's fields that no invariant
  // keeps, old(tr.at) <= tr.at included (the probe).
  method R4_pick(tr: Trail, n: nat)
    modifies tr
    ensures forall t :: t in old(tr.flags) ==> t < tr.at || t in tr.flags
  {
    for j := 0 to n
      invariant forall t :: t in old(tr.flags) ==> t < tr.at || t in tr.flags   // ◀ R4
    {
      tr.flags := tr.flags - {tr.at};
      tr.at := tr.at + 1;
    }
    // ? assert old(tr.at) <= tr.at;
  }

  // R5 · a call `a.Stick(x);` on an object changes the CONTEXT: afterwards the caller knows
  // Stick's `ensures` about a's fields, and nothing else (`modifies this` lets Stick change every
  // field, and the caller never sees the body). So a fact the caller needs about the old contents,
  // here that the stamps already stuck stay stuck, must be an ensures. A stamp album: stamps is
  // the set of stamp numbers stuck in; number 0 is never used, which is the class invariant.
  class Album {
    var stamps: set<nat>

    ghost predicate Valid()
      reads this
    {
      0 !in stamps
    }

    constructor ()
      ensures Valid() && stamps == {}
    {
      stamps := {};
    }

    method Stick(x: nat)
      requires Valid() && x > 0
      modifies this
      ensures Valid()
      ensures x in stamps
      ensures old(stamps) <= stamps    // ◀ R5
    {
      stamps := stamps + {x};
    }
  }

  // The caller. Stamp 1 stays stuck through the second call only because of the R5 ensures. The
  // first probe holds: it is Stick's `x in stamps` for the last call. The second does not: no
  // ensures says what else is in the album.
  method R5_call(a: Album)
    requires a.Valid()
    modifies a
    ensures 1 in a.stamps
  {
    a.Stick(1);
    a.Stick(2);
    // ? assert 2 in a.stamps;
    // ? assert a.stamps == {1, 2};
  }

  // R6 · a map comprehension `map d | d in shelf && d > today :: shelf[d]` changes the CONTEXT:
  // its keys are exactly the d with d in shelf && d > today, and each key keeps shelf's value.
  // The range must bound d (here by shelf's keys). A pantry shelf maps a best-before day to the
  // number of jars with that date; keep is the shelf without the jars that are out of date.
  method R6_prune(shelf: map<nat, nat>, today: nat) returns (keep: map<nat, nat>)
    ensures forall d :: d in keep ==> d in shelf && today < d && keep[d] == shelf[d]
    ensures forall d :: d in shelf && today < d ==> d in keep
  {
    keep := map d | d in shelf && d > today :: shelf[d];
    // ? assert today !in keep;
    // ? assert keep == shelf;
  }

  // R7 · `assert n in Nums(ts);` changes the CONTEXT. A requires `forall m :: … ==> m in Nums(ts)`
  // is used only at a term `m in Nums(ts)` already in the proof, and the goal never mentions one.
  // The assert puts it in at n. Membership in a set comprehension then gives an index k with
  // ts[k].no == n (the probe), and that term ts[k] instantiates the second requires.
  lemma R7_drawn(ts: seq<Ticket>, used: set<nat>, n: nat)
    requires forall m :: 1 <= m <= 9 ==> m in Nums(ts)
    requires forall k :: 0 <= k < |ts| ==> ts[k].no in used
    requires n !in used
    ensures n == 0 || n > 9
  {
    if 1 <= n <= 9 {
      assert n in Nums(ts);   // ◀ R7
      // ? assert exists k :: 0 <= k < |ts| && ts[k].no == n;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4: walk on while the hiker's post has a flag, collecting each one. At entry
  // the hiker may stand on a flag (at <= t); at the end every flag is strictly ahead (at < t).
  // The measure is the distance past the last post (R2), the first invariant is the loose form
  // (R3), and the no-loss clause uses old (R4). Unlike R4's for loop, the probe holds here with
  // no invariant: Dafny knows a loop's measure, last + 1 - at, never exceeds its value on entry.
  method W1_walk(tr: Trail)
    requires forall t :: t in tr.flags ==> tr.at <= t <= tr.last
    modifies tr
    ensures forall t :: t in tr.flags ==> tr.at < t <= tr.last
    ensures forall t :: t in old(tr.flags) ==> t < tr.at || t in tr.flags
  {
    while tr.at in tr.flags
      invariant forall t :: t in tr.flags ==> tr.at <= t <= tr.last               // ◀ W1
      invariant forall t :: t in old(tr.flags) ==> t < tr.at || t in tr.flags     // ◀ W1
      decreases tr.last + 1 - tr.at                                              // ◀ W1
    {
      tr.flags := tr.flags - {tr.at};
      tr.at := tr.at + 1;
    }
    // ? assert tr.at >= old(tr.at);
  }

  // W2 · R5 + R7: stick every drawn ticket's number into a new album. The loop calls a method on
  // the album, so it forgets the album's fields except what an invariant keeps: Valid() (Stick
  // requires it) and "every ticket so far is stuck", which Stick's ensures keep (R5). At the end
  // one membership assert brings in a ticket numbered 7 (R7).
  method W2_collect(ts: seq<Ticket>) returns (a: Album)
    requires forall k :: 0 <= k < |ts| ==> ts[k].no > 0
    requires forall m :: 1 <= m <= 9 ==> m in Nums(ts)
    ensures 7 in a.stamps
  {
    a := new Album();
    for i := 0 to |ts|
      invariant a.Valid()                                          // ◀ W2
      invariant forall k :: 0 <= k < i ==> ts[k].no in a.stamps    // ◀ W2
    {
      a.Stick(ts[i].no);
    }
    assert 7 in Nums(ts);                                          // ◀ W2
  }
}
