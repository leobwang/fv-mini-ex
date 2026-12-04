/* Guide for H031 (Mark phase of a mark-sweep collector).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/04_objects_and_dynamic_frames/H031_gc_mark_phase/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H031` runs every experiment and prints what it says.
    tools/check-file takes only the repo's own problem, solution and guide files. To verify a
    scratch copy elsewhere, call Dafny directly from the repo root:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (rooms and doors; no collector,
no roots). W1 lights one room and goes one door further; W2 shows that a set of rooms closed under
doors contains every room joined from x. R5's loop has the pop / test / light / ghost-update shape
on purpose, but it refills work with all of s and proves only termination: no soundness or
nothing-lost invariants.
Assumed: Dafny basics (classes, methods, lemmas, `requires`/`ensures`, `modifies`, `while` loops
with invariants, sets and sequences) and E088's field frames (`reads s`f`, `modifies s`f`).
*/
module H031Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A Room has doors, the rooms it opens onto, and a light, lit. Walk(w, s): w is a nonempty
  // sequence of rooms of s, each one a door of the room before (a walk through s). `older w`
  // lets Joined quantify over sequences of objects. Joined(x, y, s): some walk through s goes
  // from x to y. Joined is opaque, so its body (an exists) is known only after
  // `reveal Joined();`. JoinedWide is the same predicate with the whole-object frame `reads s`:
  // it exists only to show, in R1, what the field frame buys.
  class Room {
    var doors: seq<Room>
    var lit: bool
  }

  ghost predicate Walk(older w: seq<Room>, s: set<Room>)
    reads s`doors
  {
    |w| > 0 && (forall i :: 0 <= i < |w| ==> w[i] in s) &&
    (forall i :: 0 <= i < |w| - 1 ==> w[i + 1] in w[i].doors)
  }

  opaque ghost predicate Joined(x: Room, y: Room, s: set<Room>)
    reads s`doors
  {
    exists w :: Walk(w, s) && w[0] == x && w[|w| - 1] == y
  }

  opaque ghost predicate JoinedWide(x: Room, y: Room, s: set<Room>)
    reads s
  {
    exists w :: Walk(w, s) && w[0] == x && w[|w| - 1] == y
  }

  // ==== Part R ===============================================================================

  // R1 · a field frame `reads s`doors` on an opaque predicate changes the CONTEXT: after a
  // write to another field (z.lit := true), Joined(x, y, s) keeps its value, because the
  // verifier knows that nothing Joined reads has changed. With the whole-object frame
  // `reads s`, the write to z (a room of s) makes it forget JoinedWide(x, y, s): the body is
  // hidden, so it cannot re-check it either. On the method side, `modifies z`lit` allows the
  // write to lit and no other write to z.
  method R1_LightOne(x: Room, y: Room, z: Room, s: set<Room>)
    requires z in s && Joined(x, y, s) && JoinedWide(x, y, s)
    modifies z`lit
  {
    z.lit := true;
    // ? assert Joined(x, y, s);
    // ? assert JoinedWide(x, y, s);
    // ? z.doors := [];
  }

  // R2 · `reveal Joined();` and a witness change the CONTEXT and then the GOAL. reveal makes
  // the body of the opaque predicate known: the goal Joined(x, x, s) becomes "exists w :: …".
  // The verifier never invents the walk: `assert Walk([x], s);` puts the one-room walk into the
  // proof, and the exists follows from it.
  lemma R2_Here(x: Room, s: set<Room>)
    requires x in s
    ensures Joined(x, x, s)
  {
    reveal Joined();            // ◀ R2
    assert Walk([x], s);        // ◀ R2
  }

  // R3 · `var w :| P(w);` changes the CONTEXT: from a known exists (here Joined(x, y, s),
  // revealed) it names one walk w with P(w), and nothing else about w. Extending it by one room
  // is then the witness for the goal: `assert Walk(w + [z], s);`.
  lemma R3_OneMore(x: Room, y: Room, z: Room, s: set<Room>)
    requires z in s && z in y.doors && Joined(x, y, s)
    ensures Joined(x, z, s)
  {
    reveal Joined();
    var w :| Walk(w, s) && w[0] == x && w[|w| - 1] == y;
    // ? assert Joined(x, z, s);
    assert Walk(w + [z], s);    // ◀ R3
  }

  // R4 · a recursive lemma call on a walk without its last room changes the CONTEXT: it is the
  // induction hypothesis. Here: a set t of rooms that every door of a room of t leads back into
  // contains the whole walk once it contains the first room. The call needs Walk(w[..|w| - 1], s),
  // which the verifier knows by itself.
  lemma R4_Inside(w: seq<Room>, s: set<Room>, t: set<Room>)
    requires Walk(w, s) && w[0] in t
    requires forall r, d :: r in t && d in r.doors ==> d in t
    ensures w[|w| - 1] in t
  {
    if |w| > 1 {
      // ? assert Walk(w[..|w| - 1], s);
      R4_Inside(w[..|w| - 1], s, t);   // ◀ R4
    }
  }

  // R5 · `decreases dark, |work|` with a ghost set dark changes the GOAL LIST: each pass must
  // make the pair smaller, either dark shrinks (a proper subset), or dark stays the same and
  // work gets smaller. Here work refills completely each time a room is lit, so |work| alone
  // does not go down; dark, the ghost set of the rooms still unlit, does. A ghost variable
  // exists only for the verifier, so a measure may use it. `var r :| r in work;` picks any
  // element of a set; the loop guard `work != {}` says there is one.
  method R5_Flicker(s: set<Room>)
    modifies s`lit
  {
    // ? var q :| q in s;
    var work := s;
    ghost var dark := set r | r in s && !r.lit;
    while work != {}
      invariant work <= s
      invariant forall r :: r in s ==> (r in dark <==> !r.lit)
      decreases dark, |work|           // ◀ R5
    {
      var r :| r in work;
      work := work - {r};
      if !r.lit {
        r.lit := true;
        dark := dark - {r};            // ◀ R5
        work := s;
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: light y, then go one door further. The write to y.lit does not change
  // Joined(x, y, s) (R1), so R3's lemma still applies after it.
  method W1_LightAndGo(x: Room, y: Room, z: Room, s: set<Room>)
    requires y in s && z in s && z in y.doors && Joined(x, y, s)
    modifies s`lit
    ensures Joined(x, z, s) && y.lit
  {
    y.lit := true;
    // ? assert Joined(x, y, s) && y.lit;
    R3_OneMore(x, y, z, s);     // ◀ W1
  }

  // W2 · R3 + R4: every room joined from x lies in t, if t contains x and is closed under
  // doors. For each such y: reveal, name a walk (R3), then R4 along it.
  lemma W2_StaysInside(x: Room, s: set<Room>, t: set<Room>)
    requires x in t
    requires forall r, d :: r in t && d in r.doors ==> d in t
    ensures forall y :: y in s && Joined(x, y, s) ==> y in t
  {
    forall y | y in s && Joined(x, y, s) ensures y in t {
      reveal Joined();
      var w :| Walk(w, s) && w[0] == x && w[|w| - 1] == y;
      R4_Inside(w, s, t);                                  // ◀ W2
    }
  }
}
