/* Guide for M132 (Lamport clocks respect happens-before).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/11_distributed_protocols/M132_lamport_clock_condition/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M132` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no events, no clocks, no
messages).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `if`, `exists`/`forall`), a `least
predicate` and a `least lemma` with a recursive call (E072).
*/
module M132Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Chain(x, y): y is reached from x by one jump of +2, then any number of jumps of +3. The
  // second rule's premise sits under an `exists`: SOME middle point z was reached first. As a
  // `least predicate`, Chain(x, y) holds only when finitely many rule uses derive it.
  least predicate Chain(x: int, y: int)
  {
    || y == x + 2
    || (exists z :: Chain(x, z) && y == z + 3)
  }

  // For Part W: positions of a sequence h. Link(h, i, j): i before j, at most two apart.
  // Path(h, i, j): a chain of one or more links from i to j. `h <= h'` says h is a prefix of h'.
  ghost predicate Link(h: seq<int>, i: int, j: int)
  {
    && 0 <= i < j < |h|
    && j <= i + 2
  }

  least predicate Path(h: seq<int>, i: int, j: int)
  {
    || Link(h, i, j)
    || (exists k :: Path(h, i, k) && Link(h, k, j))
  }

  // ==== Part R ===============================================================================

  // R1 · `if !Base { var z :| Premise(z); … }` changes the CONTEXT. From Chain(x, y) the verifier
  // knows only that one of the two rules fired. Ruling out the first (y != x + 2) leaves the
  // second, an `exists`, and `:|` names its middle point z with Chain(x, z) && y == z + 3 known.
  // Before the `if`, the same `:|` fails (the first probe). The lemma returns that middle point;
  // z starts at 0 only so that the file still resolves when the step is commented out.
  lemma R1_premise(x: int, y: int) returns (z: int)
    requires Chain(x, y)
    ensures y == x + 2 || (Chain(x, z) && y == z + 3)
  {
    z := 0;
    // ? var z0 :| Chain(x, z0) && y == z0 + 3;
    if y != x + 2 {
      // ? assert Chain(x, z) && y == z + 3;
      z :| Chain(x, z) && y == z + 3;   // ◀ R1
    }
  }

  // R2 · a recursive call at the named premise, in a `least lemma {:induction false}`, changes
  // the CONTEXT: it is the induction hypothesis for the shorter derivation Chain(x, z), so the
  // lemma's ensures at (x, z) becomes known. No decreases clause: the derivation shrinks.
  // `{:induction false}` turns off Dafny's own induction, which proves R2_auto with an empty body.
  least lemma {:induction false} R2_up(x: int, y: int)
    requires Chain(x, y)
    ensures x < y
  {
    if y != x + 2 {
      var z :| Chain(x, z) && y == z + 3;
      // ? assert x < z;
      R2_up(x, z);   // ◀ R2
    }
  }

  // The same statement without the attribute: automatic induction proves it alone.
  least lemma R2_auto(x: int, y: int)
    requires Chain(x, y)
    ensures x < y
  {
  }

  // R3 · `forall x, y | R(x, y) ensures Q(x, y) { … }` changes the CONTEXT. The body proves
  // Q(x, y) for an arbitrary x, y in the range (here with an `if`, a `:|` and a call), and then
  // `forall x, y :: R(x, y) ==> Q(x, y)` is known. A body that is more than one lemma call says
  // nothing by itself, so the statement's own `ensures` names what it proves.
  lemma R3_gap()
    ensures forall x, y :: Chain(x, y) ==> x + 2 <= y
  {
    // ? assert forall x, y :: Chain(x, y) ==> x + 2 <= y;
    forall x, y | Chain(x, y)
      ensures x + 2 <= y   // ◀ R3
    {
      if y != x + 2 {
        var z :| Chain(x, z) && y == z + 3;
        R2_up(x, z);
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 on a longer sequence: a path of h is still a path of any h' that extends h.
  // The first rule is a single link, which h' has too. Otherwise name the middle position k
  // (R1); the call at (h, h', i, k) gives Path(h', i, k) (R2), and the last link finishes it.
  least lemma {:induction false} W1_grow(h: seq<int>, h': seq<int>, i: int, j: int)
    requires h <= h'
    requires Path(h, i, j)
    ensures Path(h', i, j)
  {
    if !Link(h, i, j) {
      var k :| Path(h, i, k) && Link(h, k, j);
      // ? assert Path(h', i, k);
      W1_grow(h, h', i, k);   // ◀ W1
    }
  }

  // W2 · R3 on W1: the pairs of h + [v] made of an old path or a link into the new last
  // position are all paths of h + [v]. The range has two kinds of pair, so the body splits:
  // an old path needs W1; a link into the new position is a path by the first rule.
  lemma W2_grow(h: seq<int>, v: int)
    ensures forall i, j :: Path(h, i, j) || (Link(h + [v], i, j) && j == |h|) ==> Path(h + [v], i, j)
  {
    forall i, j | Path(h, i, j) || (Link(h + [v], i, j) && j == |h|)
      ensures Path(h + [v], i, j)
    {
      if Path(h, i, j) {
        // ? assert Path(h + [v], i, j);
        W1_grow(h, h + [v], i, j);   // ◀ W2
      }
    }
  }
}
