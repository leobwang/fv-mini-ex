/* Guide for H144 (Directory rename keeps the tree acyclic).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal:
    `tools/check-file dafny/hard/21_file_systems/H144_rename_directory_acyclic/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H144` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no inodes, no paths).
Assumed: Dafny basics (methods and lemmas, `requires`/`ensures`, `while` loops with invariants,
sequences and slices, maps and `m[k := v]`, datatypes and `match`, `exists`).
*/
module H144Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A lift (elevator) in a building with floors 0 .. TOP. Car is where it is: Jammed, or At a
  // floor. Press(f, m) moves the lift m floors (m < 0 goes down) from floor f; a move that would
  // leave 0 .. TOP jams it.
  const TOP: int := 9
  datatype Car = Jammed | At(floor: int)

  function Press(f: int, m: int): Car
  {
    if 0 <= f + m <= TOP then At(f + m) else Jammed
  }

  // Ride(f, ms): the presses ms, FRONT to back, from floor f. A jam ends the ride.
  ghost function Ride(f: int, ms: seq<int>): Car
    decreases |ms|
  {
    if |ms| == 0 then At(f)
    else match Press(f, ms[0])
      case Jammed => Jammed
      case At(g) => Ride(g, ms[1..])
  }

  // Reach(f, g): some presses take the lift from floor f to floor g.
  ghost predicate Reach(f: int, g: int)
  {
    exists ms: seq<int> :: Ride(f, ms) == At(g)
  }

  // A river system. down maps a stream to the stream it flows into. The sea is 0 and flows
  // nowhere. Alt(down, h): h gives the sea and every stream an altitude (in metres), water only
  // flows downhill, and a stream flows into the sea or into another stream. Such an h exists
  // only when no stream flows round in a circle.
  ghost predicate Alt(down: map<int, int>, h: map<int, nat>)
  {
    && 0 in h && 0 !in down
    && (forall s: int :: s in down ==> s in h && down[s] in h && h[down[s]] < h[s])
    && (forall s: int :: s in down ==> down[s] == 0 || down[s] in down)
  }

  ghost predicate Flows(down: map<int, int>)
  {
    exists h: map<int, nat> :: Alt(down, h)
  }

  // Inside: a ride that starts inside the building never reports a floor outside it. (A helper
  // for R9 and W3; its recursive call is the induction, as in R1.)
  lemma {:induction false} Inside(f: int, ms: seq<int>)
    requires 0 <= f <= TOP
    ensures Ride(f, ms).At? ==> 0 <= Ride(f, ms).floor <= TOP
    decreases |ms|
  {
    if |ms| > 0 && Press(f, ms[0]).At? {
      Inside(Press(f, ms[0]).floor, ms[1..]);
    }
  }

  // ==== Part R ===============================================================================

  // R1 · a lemma about `ms + [m]`, by induction on ms, changes the CONTEXT where it is called:
  // Ride works on the FRONT of the list, so one more press at the BACK needs its own lemma. Two
  // steps: the slice identity (dropping the first press of ms + [m] gives ms[1..] + [m], which
  // Dafny does not see by itself) and the recursive call on the rest (the induction hypothesis).
  // `decreases |ms|`: the call changes f, which comes before ms among the parameters.
  lemma {:induction false} R1_oneMore(f: int, ms: seq<int>, m: int, e: int)
    requires Ride(f, ms) == At(e)
    ensures Ride(f, ms + [m]) == Press(e, m)
    decreases |ms|
  {
    if |ms| > 0 {
      assert (ms + [m])[1..] == ms[1..] + [m];              // ◀ R1
      R1_oneMore(Press(f, ms[0]).floor, ms[1..], m, e);     // ◀ R1
    }
  }

  // R2 · `assert s == s[..|s| - 1] + [s[|s| - 1]];` changes the CONTEXT: a nonempty sequence is
  // its front part plus its last element. A lemma about `q + [m]` (R1) speaks about the written
  // sequence q + [m]; to use it on a given ms, the verifier must see ms in that form. Naming the
  // two parts (q, m) keeps the terms short.
  lemma R2_last(f: int, ms: seq<int>, e: int, g: int)
    requires |ms| > 0 && Ride(f, ms[..|ms| - 1]) == At(e) && Press(e, ms[|ms| - 1]) == At(g)
    ensures Ride(f, ms) == At(g)
  {
    var q, m := ms[..|ms| - 1], ms[|ms| - 1];
    R1_oneMore(f, q, m, e);
    // ? assert Ride(f, q + [m]) == At(g);
    assert ms == q + [m];         // ◀ R2
  }

  // R3 · `assert P(t);` before an `exists x :: P(x)` goal changes the CONTEXT: the verifier never
  // invents a witness; it looks for a term P(t) already in the proof. Here the witness is the
  // empty ride: staying put reaches your own floor.
  lemma R3_stay(f: int)
    ensures Reach(f, f)
  {
    assert Ride(f, []) == At(f);   // ◀ R3
  }

  // R4 · `map k | k in m :: e` (a map comprehension) changes the CONTEXT: the new map has the
  // keys of m, and at each key k the value e. It builds a witness from an old map in one
  // expression. Here: raise every stream by K metres and keep the sea where it is; water still
  // flows downhill, and every stream is now at least K high.
  lemma R4_raise(down: map<int, int>, h: map<int, nat>, K: nat)
    requires Alt(down, h)
    ensures exists h2: map<int, nat> :: Alt(down, h2) && forall s: int :: s in down ==> h2[s] >= K
  {
    // ? assert forall s: int :: s in h ==> s in (map s | s in h :: if s == 0 then h[s] else h[s] + K);
    assert Alt(down, map s | s in h :: if s == 0 then h[s] else h[s] + K);   // ◀ R4
  }

  // R5 · `forall x | R(x) ensures Q(x) { … }` changes the CONTEXT: it proves Q(x) for an
  // arbitrary x with R(x) (inside, x is a fixed name, so `:|` and lemma calls at x work), then
  // `forall x :: R(x) ==> Q(x)` is known. Here: the floors reachable from f are closed under
  // one more press; inside, name a ride to g and extend it by R1.
  lemma R5_closed(f: int, m: int)
    ensures forall g: int :: Reach(f, g) && Press(g, m).At? ==> Reach(f, Press(g, m).floor)
  {
    forall g: int | Reach(f, g) && Press(g, m).At? ensures Reach(f, Press(g, m).floor) {
      var ms :| Ride(f, ms) == At(g);
      R1_oneMore(f, ms, m, g);   // ◀ R5
    }
  }

  // R6 · `assert forall x :: P(x);` with no body changes the CONTEXT: the verifier proves the
  // quantified fact once, by itself, and then knows it. A stepping stone: it splits one large
  // goal into a fact about each piece, then the goal. Here: after one stream s is redirected
  // into t, every other stream flows where it did. No step here (this goal is small enough to
  // need none), only probes.
  lemma R6_redirect(down: map<int, int>, s: int, t: int)
    requires s in down
  {
    var down2 := down[s := t];
    // ? assert forall r: int :: r in down2 && r != s ==> r in down && down2[r] == down[r];
    // ? assert forall r: int :: r in down ==> r in down2;
  }

  // R7 · `ghost var h :| P(h);` in a METHOD changes the CONTEXT: from a known `exists h :: P(h)`
  // (here Flows, in the requires) it takes a name h with P(h) known, and nothing else about h.
  // `ghost` makes h a variable for the verifier only: specs, invariants, asserts and a loop's
  // `decreases` may read it; compiled code may not. No step here, only probes.
  method R7_name(down: map<int, int>, s: int) returns (n: nat)
    requires Flows(down) && s in down
  {
    ghost var h :| Alt(down, h);
    // ? assert h[down[s]] < h[s];
    // ? assert s in h;
    // ? n := h[s];
    n := 0;
  }

  // R8 · `decreases h[x]` on a loop changes the GOAL LIST: every pass must make h[x] smaller, and
  // h may be ghost (a measure is never compiled). Dafny guesses no measure for a guard such as
  // x != 0, so without it the loop fails its termination goal. Here: follow the water from s to
  // the sea; the altitude of the current stream drops at every pass.
  method R8_toSea(down: map<int, int>, s: int) returns (n: nat)
    requires Flows(down) && (s == 0 || s in down)
  {
    ghost var h :| Alt(down, h);
    var x := s;
    n := 0;
    while x != 0
      invariant x == 0 || x in down
      decreases h[x]          // ◀ R8
    {
      x := down[x];
      n := n + 1;
    }
  }

  // R9 · `forall x ensures Q(x) { L(x); }` changes the CONTEXT: afterwards `forall x :: Q(x)` is
  // known. That is how to prove that NO witness exists: `!exists ms :: Ride(f, ms) == At(g)` is
  // `forall ms :: Ride(f, ms) != At(g)`, so prove it for an arbitrary ride, with a lemma about
  // that one ride. Here: from inside the building, floor TOP + 1 is out of reach.
  lemma R9_roof(f: int)
    requires 0 <= f <= TOP
    ensures !Reach(f, TOP + 1)
  {
    forall ms: seq<int> ensures Ride(f, ms) != At(TOP + 1) {
      // ? assert Ride(f, ms) != At(TOP + 1);
      Inside(f, ms);   // ◀ R9
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3 + R5 on another shape: Reach is transitive. Two rides, one after the other: the
  // lemma is about a whole second list ns appended (not one press), so its slice identity is
  // (ms + ns)[1..] == ms[1..] + ns; the witness is the joined ride ms + ns.
  lemma {:induction false} W1_then(f: int, ms: seq<int>, ns: seq<int>, e: int)
    requires Ride(f, ms) == At(e)
    ensures Ride(f, ms + ns) == Ride(e, ns)
    decreases |ms|                                              // ◀ W1
  {
    if |ms| > 0 {
      assert (ms + ns)[1..] == ms[1..] + ns;                    // ◀ W1
      W1_then(Press(f, ms[0]).floor, ms[1..], ns, e);           // ◀ W1
    } else {
      assert ms + ns == ns;                                     // ◀ W1
    }
  }

  lemma W1_trans(f: int, g: int, k: int)
    requires Reach(f, g) && Reach(g, k)
    ensures Reach(f, k)
  {
    var ms :| Ride(f, ms) == At(g);
    var ns :| Ride(g, ns) == At(k);
    W1_then(f, ms, ns, g);                                      // ◀ W1
  }

  // W2 · R7 + R8 on another shape: count the hops from s to the sea. A hop drops at least one
  // metre, so the count is at most the altitude of s, for EVERY altitude map. That needs an
  // extra invariant, quantified over all altitude maps (hops so far plus the height still to
  // lose fit under h[s]); the measure is one named map h0 (R7, R8).
  method W2_hops(down: map<int, int>, s: int) returns (n: nat)
    requires Flows(down) && s in down
    ensures forall h: map<int, nat> :: Alt(down, h) ==> n <= h[s]
  {
    ghost var h0 :| Alt(down, h0);
    var x := s;
    n := 0;
    while x != 0
      invariant x == 0 || x in down
      invariant forall h: map<int, nat> :: Alt(down, h) ==> n + h[x] <= h[s]   // ◀ W2
      decreases h0[x]                                                         // ◀ W2
    {
      x := down[x];
      n := n + 1;
    }
  }

  // W3 · R3 + R9 on another shape: an exact description of an `exists`. From a floor inside the
  // building, the reachable floors are exactly 0 .. TOP. One direction needs a witness (a single
  // press of g - f floors); the other refutes every ride, here by contradiction: name the ride
  // that would exist, and a lemma about it gives false.
  lemma W3_exact(f: int, g: int)
    requires 0 <= f <= TOP
    ensures Reach(f, g) <==> 0 <= g <= TOP
  {
    if 0 <= g <= TOP {
      assert Ride(f, [g - f]) == At(g);                         // ◀ W3
    } else if Reach(f, g) {
      var ms :| Ride(f, ms) == At(g);
      Inside(f, ms);                                            // ◀ W3
    }
  }
}
