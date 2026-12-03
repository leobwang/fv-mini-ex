/* Guide for H025 (Circular buffer queue).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/04_objects_and_dynamic_frames/H025_circular_buffer/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H025` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no queue, no ring of slots).
Assumed: Dafny basics (classes, methods, `requires`/`ensures`, `modifies`, arrays, sequences).
*/
module H025Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Down(k, n): step an index BACKWARDS around 0 .. n - 1. For -n <= k < n it is k mod n, using one
  // conditional addition instead of %.
  function Down(k: int, n: int): int { if k < 0 then k + n else k }

  // ==== Part R ===============================================================================

  // R1 · `ghost var Repr` and `ghost predicate Inv() reads this, Repr ensures Inv() ==> this in Repr`
  // change the GOAL LIST. Repr is the set of objects the class owns; Inv() is the class invariant
  // and may read only those objects. Its `ensures` is a goal for Inv's own body: the body must say
  // `this in Repr`. In return, every caller that knows c.Inv() knows c in c.Repr.
  class R1_Cell {
    var v: int
    ghost var Model: int
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      ensures Inv() ==> this in Repr
    {
      this in Repr &&              // ◀ R1
      Model == v
    }
  }

  method R1_client(c: R1_Cell)
    requires c.Inv()
  {
    // ? assert c in c.Repr;
    // ? assert c.Model == c.v;
  }

  // R2 · a constructor that fills the ghost fields changes the CONTEXT for its `ensures`. Objects
  // made with `new` are fresh, and `Repr := {this, a};` makes them the object's footprint, so
  // `fresh(Repr)` and Inv()'s `this in Repr && a in Repr` hold at the end. Ghost fields are
  // assigned like any other field.
  class R2_Box {
    var a: array<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      ensures Inv() ==> this in Repr
    {
      this in Repr && a in Repr && a.Length == 3
    }

    constructor ()
      ensures Inv() && fresh(Repr)
    {
      a := new int[3];
      Repr := {this, a};           // ◀ R2
    }
  }

  // R3 · a ghost update `Items := Items + [x];` or `Items := Items[1..];` changes the CONTEXT: the
  // ghost model now describes the new state. The verifier never updates a ghost field by itself;
  // a method that changes the concrete state and forgets the ghost one breaks Inv() or its
  // `ensures`. A method that allocates nothing keeps Repr, so `fresh(Repr - old(Repr))` holds
  // (the difference is empty).
  class R3_Tape {
    var n: nat
    ghost var Items: seq<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      ensures Inv() ==> this in Repr
    {
      this in Repr && |Items| == n
    }

    method Add(x: int)
      requires Inv()
      modifies Repr
      ensures Inv() && fresh(Repr - old(Repr))
      ensures Items == old(Items) + [x]
    {
      n := n + 1;
      // ? assert |Items| == n;
      Items := Items + [x];        // ◀ R3
      // ? assert fresh(Repr - old(Repr));
    }

    method Drop()
      requires Inv() && n > 0
      modifies Repr
      ensures Inv() && Items == old(Items)[1..]
    {
      n := n - 1;
      Items := Items[1..];         // ◀ R3
    }
  }

  // R4 · an abstraction forall in Inv(), `forall i :: 0 <= i < |Items| ==> Items[i] == a[f(i)]`,
  // changes the CONTEXT of every method that requires Inv(): element i of the ghost model sits at
  // concrete index f(i). A method that returns real data proves `x == Items[i]` from it; the
  // verifier picks the right i by itself when the goal mentions Items[i]. Writing one slot keeps
  // the forall when the ghost model gets the same update (`Items[i := v]`).
  class R4_Evens {
    var a: array<int>
    ghost var Items: seq<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      ensures Inv() ==> this in Repr
    {
      this in Repr && a in Repr && 2 * |Items| <= a.Length
      && forall i :: 0 <= i < |Items| ==> Items[i] == a[2 * i]    // ◀ R4
    }

    method Get(i: nat) returns (x: int)
      requires Inv() && i < |Items|
      ensures x == Items[i]
    {
      x := a[2 * i];
    }

    method Set(i: nat, v: int)
      requires Inv() && i < |Items|
      modifies Repr
      ensures Inv() && Items == old(Items)[i := v]
    {
      a[2 * i] := v;
      Items := Items[i := v];
      // ? assert Items[i] == a[2 * i];
    }
  }

  // R5 · one conditional step instead of % changes the GOAL: index facts stay linear, so the
  // verifier proves them under a forall without help (here: moving the start h back by one turns
  // index i - 1 into index i). One addition (Down) is enough only while the index stays within
  // one turn, -n <= k < n, so the start must be in range: without that bound, a[Down(h - i, n)]
  // is not known to be a valid index.
  lemma R5_back(b: seq<int>, a: seq<int>, h: nat)
    requires 0 < |a| == |b|
    requires h < |a|                                                          // ◀ R5
    requires forall i :: 0 <= i < |a| ==> b[i] == a[Down(h - i, |a|)]
    ensures forall i :: 1 <= i < |a| ==> b[i] == a[Down(Down(h - 1, |a|) - (i - 1), |a|)]
  {
    // ? assert b[0] == a[h];
  }

  // R6 · `seq(n, i requires 0 <= i < n => e)` changes the GOAL: it builds the sequence of length n
  // whose element i is e. Inside the lambda, the verifier knows nothing about i unless the lambda
  // says so with `requires`; with it, an index such as s[i] is in range.
  function R6_doubled(s: seq<int>): seq<int>
    ensures |R6_doubled(s)| == |s|
    ensures forall i :: 0 <= i < |s| ==> R6_doubled(s)[i] == 2 * s[i]
  {
    seq(|s|, i
      requires 0 <= i < |s|        // ◀ R6
      => 2 * s[i])
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R4 + R2 + R3: a bounded stack stored from the END of its array: element i of Items
  // sits at a[a.Length - 1 - i], so pushing writes the next free slot from the right.
  //   Inv(): footprint (R1), ranges, length tie, and the abstraction forall (R4);
  //   constructor: allocate, set the ghost fields (R2);
  //   Push: write one slot, then the same ghost update (R3); Top: read real data (R4).
  class W1_Pile {
    var a: array<int>
    var n: nat
    ghost var Items: seq<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      ensures Inv() ==> this in Repr
    {
      this in Repr && a in Repr &&
      n <= a.Length && |Items| == n
      && forall i :: 0 <= i < n ==> Items[i] == a[a.Length - 1 - i]   // ◀ W1
    }

    constructor (cap: nat)
      ensures Inv() && fresh(Repr) && Items == [] && a.Length == cap
    {
      a := new int[cap];
      n := 0;
      Items := [];                 // ◀ W1
      Repr := {this, a};           // ◀ W1
    }

    method Push(x: int)
      requires Inv() && n < a.Length
      modifies Repr
      ensures Inv() && fresh(Repr - old(Repr)) && Items == old(Items) + [x]
    {
      a[a.Length - 1 - n] := x;
      n := n + 1;
      Items := Items + [x];        // ◀ W1
      // ? assert Items[n - 1] == a[a.Length - n];
    }

    method Top() returns (x: int)
      requires Inv() && n > 0
      ensures x == Items[n - 1]
    {
      x := a[a.Length - n];
    }
  }
}
