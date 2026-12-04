/* Guide for M129 (Lock server refines one lock).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/11_distributed_protocols/M129_lock_refines_atomic_lock/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M129` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no locks, no epochs, no network).
Assumed: M127 (witnesses for an `exists` goal, naming a known `exists` with `:|`, splitting a
step relation into its steps), and Dafny basics (lemmas, datatypes, sequences).
*/
module M129Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A strip of tiles in a sliding puzzle: cells holds one number per tile, and 0 is the blank.
  // BlankAt(t, k): cell k is the one and only blank (two conjuncts, one per line).
  // OneBlank(t): some k has BlankAt(t, k), an invariant that is an `exists`, like the exercise's Inv.
  // Two kinds of move: Slide(i, j) moves the blank from cell i to cell j (tile j goes to cell i);
  // Paint(i, v) writes a new nonzero number v on tile i, so the blank stays where it is.
  datatype Strip = Strip(cells: seq<int>)

  ghost predicate BlankAt(t: Strip, k: nat)
  {
    && k < |t.cells|
    && (forall i :: 0 <= i < |t.cells| ==> (t.cells[i] == 0 <==> i == k))
  }

  ghost predicate OneBlank(t: Strip)
  {
    exists k: nat :: BlankAt(t, k)
  }

  ghost predicate Slide(t: Strip, t': Strip, i: nat, j: nat)
  {
    && i < |t.cells| && j < |t.cells|
    && t.cells[i] == 0
    && t' == t.(cells := t.cells[i := t.cells[j]][j := 0])
  }

  ghost predicate Paint(t: Strip, t': Strip, i: nat, v: int)
  {
    && i < |t.cells|
    && t.cells[i] != 0 && v != 0
    && t' == t.(cells := t.cells[i := v])
  }

  ghost predicate Move(t: Strip, t': Strip)
  {
    || (exists i: nat, j: nat :: Slide(t, t', i, j))
    || (exists i: nat, v: int :: Paint(t, t', i, v))
  }

  // The spec machine: only the blank's position p. Go(p, p', j): the blank goes to cell j.
  ghost predicate Go(p: nat, p': nat, j: nat)
  {
    p' == j
  }

  ghost predicate SpecMove(p: nat, p': nat)
  {
    exists j: nat :: Go(p, p', j)
  }

  // Given, as InvStep is in the exercise: every move keeps OneBlank (proved as in M127).
  lemma Keeps(t: Strip, t': Strip)
    requires OneBlank(t) && Move(t, t')
    ensures OneBlank(t')
  {
    var k: nat :| BlankAt(t, k);
    if exists i: nat, j: nat :: Slide(t, t', i, j) {
      var i: nat, j: nat :| Slide(t, t', i, j);
      assert BlankAt(t', j);
    } else {
      var i: nat, v: int :| Paint(t, t', i, v);
      assert BlankAt(t', k);
    }
  }

  // ==== Part R ===============================================================================

  // R1 · `var k: nat :| BlankAt(t, k); k` in a function body changes the CONTEXT at every use
  // Blank(t): Blank(t) is some k with BlankAt(t, k), always the same one for the same t, and that
  // is all the verifier knows about it. The `:|` needs its `exists` known, which is what the
  // function's `requires` supplies. This is an abstraction function: it reads the witness of the
  // invariant and returns the spec state (here the blank's position).
  ghost function Blank(t: Strip): nat
    requires OneBlank(t)
  {
    var k: nat :| BlankAt(t, k); k
  }

  lemma R1_blank(t: Strip)
    requires OneBlank(t)
  {
    // ? assert BlankAt(t, Blank(t));
    // ? assert t.cells[Blank(t)] == 0;
    // ? assert Blank(t) == 0;
  }

  // R2 · a function's `requires` changes the GOAL LIST at every use: writing Blank(t') adds the
  // goal OneBlank(t'). A lemma call that ensures it (Keeps, which plays the part of an InvStep)
  // supplies it.
  lemma R2_defined(t: Strip, t': Strip)
    requires OneBlank(t) && Move(t, t')
  {
    Keeps(t, t');   // ◀ R2
    assert Blank(t') < |t'.cells|;
  }

  // R3 · a pinning lemma call `BlankIs(t', 2);` changes the CONTEXT: its `ensures` says what the
  // function's value is at that state. The verifier knows Blank(t') only as "some k with
  // BlankAt(t', k)"; to conclude k == 2 it must use the forall of BlankAt at cell 2, and it uses a
  // forall only at terms already in the proof. Here nothing mentions t'.cells[2]. The lemma's
  // `requires` mentions it, and its `ensures` gives the value outright.
  lemma BlankIs(t: Strip, k: nat)
    requires OneBlank(t) && k < |t.cells| && t.cells[k] == 0
    ensures Blank(t) == k
  {
  }

  lemma R3_pin(t: Strip, t': Strip)
    requires OneBlank(t') && |t.cells| == 3 && t'.cells == t.cells[2 := 0]
    ensures Blank(t') == 2
  {
    // ? assert Blank(t') == 2;
    BlankIs(t', 2);   // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 (+ M127's split and witness): the strip refines the spec machine. Every move is
  // a spec move or leaves Blank unchanged (a stutter). OneBlank(t') first (R2); split Move into
  // its two kinds; a Slide(i, j) is Go to cell j: pin Blank(t') (R3), then give the spec move's
  // parameter. A Paint is a stutter: pin Blank(t') at the old blank's cell.
  lemma W1_refines(t: Strip, t': Strip)
    requires OneBlank(t) && Move(t, t')
    ensures OneBlank(t')
    ensures SpecMove(Blank(t), Blank(t')) || Blank(t) == Blank(t')
  {
    Keeps(t, t');                        // ◀ W1
    if exists i: nat, j: nat :: Slide(t, t', i, j) {
      var i: nat, j: nat :| Slide(t, t', i, j);
      BlankIs(t', j);                    // ◀ W1
      // ? assert SpecMove(Blank(t), Blank(t'));
      assert Go(Blank(t), Blank(t'), j);   // ◀ W1
    } else {
      var i: nat, v: int :| Paint(t, t', i, v);
      var k: nat :| BlankAt(t, k);
      BlankIs(t', k);                    // ◀ W1
    }
  }
}
