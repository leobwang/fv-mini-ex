/* Guide for H029 (Mutable binary search tree with object nodes).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/04_objects_and_dynamic_frames/H029_mutable_bst/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H029` runs every experiment and prints what it says.
    tools/check-file takes only the repo's own problem, solution and guide files. To verify a
    scratch copy elsewhere, call Dafny directly from the repo root:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (the largest value of a chain).
Assumed: Dafny basics (classes, constructors, methods, `requires`/`ensures`, `modifies`, `old`,
`fresh`, sets, `while` loops) and M048's recursive invariant over a chain of objects (a ghost
footprint `Repr`, `decreases Repr`, `this !in next.Repr`, `Repr := Repr + next.Repr` after a
recursive call).
*/
module H029Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Each class below is a BOX with an int `w`. Most boxes have one nullable link `nxt` to the
  // next box, so they form a CHAIN; only R2's box has two links, `lo` and `hi`, and its
  // invariant looks one level down only. Every box has a ghost footprint `Repr` (this box and
  // every box after it) and an invariant Inv(). R1's boxes keep a ghost `Total` (the sum of the
  // w's from this box on); R2's, R5's and W1's keep a ghost `Vals` (the set of those w's). Every
  // entry has its own copy of the class, so its errors stay local.

  // ==== Part R ===============================================================================

  // R1 · `a.Repr !! b.Repr` (disjoint footprints) changes the CONTEXT after a call on one of
  // the two. The call a.BumpLast(k) may write every object in a.Repr. b's invariant reads
  // b.Repr, so it survives the call only when the verifier knows that no object is in both
  // footprints. Here the fact is a `requires`; an object that owns two others states it in its
  // invariant instead. (`A !! B` means the sets A and B have no element in common.)
  class R1_Link {
    var w: int
    var nxt: R1_Link?
    ghost var Total: int
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      decreases Repr
      ensures Inv() ==> this in Repr
    {
      this in Repr &&
      (nxt != null ==> nxt in Repr && nxt.Repr <= Repr && this !in nxt.Repr && nxt.Inv()) &&
      Total == w + (if nxt == null then 0 else nxt.Total)
    }

    // adds k to the w of the last box of the chain
    method BumpLast(k: int)
      requires Inv()
      modifies Repr
      decreases Repr
      ensures Inv() && fresh(Repr - old(Repr))
      ensures Total == old(Total) + k
    {
      if nxt == null {
        w := w + k;
      } else {
        nxt.BumpLast(k);
        Repr := Repr + nxt.Repr;
      }
      Total := Total + k;
    }
  }

  method R1_bump(a: R1_Link, b: R1_Link, k: int)
    requires a.Inv() && b.Inv()
    requires a.Repr !! b.Repr                                          // ◀ R1
    modifies a.Repr
    ensures a.Inv()
    ensures b.Total == old(b.Total)
  {
    a.BumpLast(k);
    // ? assert b.Inv();
  }

  // R2 · an order conjunct `forall x :: x in hi.Vals ==> w < x` in the invariant changes the
  // CONTEXT: wherever Inv() is known, a value below w cannot be in hi's values, so a search for
  // it may ignore hi. Without the conjunct the verifier knows only Vals's equation, which says
  // what the values are, not where they sit. (This box's invariant looks one level down only.)
  class R2_Box {
    var w: int
    var lo: R2_Box?
    var hi: R2_Box?
    ghost var Vals: set<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
    {
      this in Repr &&
      (lo != null ==> lo in Repr) &&
      (hi != null ==> hi in Repr) &&
      (hi != null ==> forall x :: x in hi.Vals ==> w < x) &&            // ◀ R2
      Vals == (if lo == null then {} else lo.Vals) + {w} + (if hi == null then {} else hi.Vals)
    }
  }

  lemma R2_side(b: R2_Box, v: int)
    requires b.Inv() && v < b.w
    ensures v in b.Vals <==> (b.lo != null && v in b.lo.Vals)
  {
    // ? assert b.hi != null ==> v !in b.hi.Vals;
  }

  // R3 · `decreases if p == null then {} else p.Repr` on a loop changes the GOAL LIST: the
  // loop must terminate, and Dafny cannot guess a measure for a guard like `p != null`. The
  // footprint of the current box is a measure: a set decreases when it gets strictly smaller
  // (a proper subset), and Inv() gives nxt.Repr < Repr (nxt.Repr <= Repr, with this in Repr and
  // not in nxt.Repr). When p becomes null the measure is the empty set, smaller than any
  // footprint, which contains its box.
  class R3_Box {
    var w: int
    var nxt: R3_Box?
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      decreases Repr
      ensures Inv() ==> this in Repr
    {
      this in Repr &&
      (nxt != null ==> nxt in Repr && nxt.Repr <= Repr && this !in nxt.Repr && nxt.Inv())
    }
  }

  // how many boxes the chain has
  method R3_length(b: R3_Box) returns (d: nat)
    requires b.Inv()
  {
    var p: R3_Box? := b;
    d := 0;
    while p != null
      invariant p != null ==> p.Inv()
      decreases if p == null then {} else p.Repr                       // ◀ R3
    {
      // ? assert p.nxt != null ==> p.nxt.Repr < p.Repr;
      p := p.nxt;
      d := d + 1;
    }
  }

  // R4 · `invariant p.Inv()` on a walk along the links changes the CONTEXT at the loop head. The
  // loop changes p, so at the head the verifier knows only the invariants about p. b.Inv() is
  // still known (the walk writes nothing), but nothing ties p to b. Without the invariant the
  // footprint measure is not known to shrink. Declaring p with the non-null type
  // (`var p: R4_Box := b;`) lets the guard read p.nxt with no null test; the loop then stops at
  // the last box, not after it.
  class R4_Box {
    var w: int
    var nxt: R4_Box?
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      decreases Repr
      ensures Inv() ==> this in Repr
    {
      this in Repr &&
      (nxt != null ==> nxt in Repr && nxt.Repr <= Repr && this !in nxt.Repr && nxt.Inv())
    }
  }

  // the w of the last box of the chain
  method R4_last(b: R4_Box) returns (x: int)
    requires b.Inv()
  {
    var p: R4_Box := b;
    // ? var q: R4_Box := b.nxt;
    while p.nxt != null
      invariant p.Inv()                                                // ◀ R4
      decreases p.Repr
    {
      p := p.nxt;
    }
    x := p.w;
  }

  // R5 · a loop invariant that carries the question, `v in b.Vals <==> (p != null && v in
  // p.Vals)`, changes the GOAL LIST: one pass must keep it (moving p to the next box keeps the
  // answer the same), and after the loop it turns the question about all of b into a question
  // about p alone. Here the boxes form a chain sorted upward (every value after a box is above
  // its w), so the search stops at the first box whose w is not below v.
  class R5_Box {
    var w: int
    var nxt: R5_Box?
    ghost var Vals: set<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      decreases Repr
      ensures Inv() ==> this in Repr
    {
      this in Repr &&
      (nxt != null ==>
         nxt in Repr && nxt.Repr <= Repr && this !in nxt.Repr && nxt.Inv() &&
         (forall x :: x in nxt.Vals ==> w < x)) &&
      Vals == {w} + (if nxt == null then {} else nxt.Vals)
    }
  }

  method R5_has(b: R5_Box, v: int) returns (r: bool)
    requires b.Inv()
    ensures r <==> v in b.Vals
  {
    var p: R5_Box? := b;
    while p != null && p.w < v
      invariant p != null ==> p.Inv()
      invariant v in b.Vals <==> (p != null && v in p.Vals)          // ◀ R5
      decreases if p == null then {} else p.Repr
    {
      p := p.nxt;
    }
    // ? assert v in b.Vals ==> p != null;
    r := p != null && p.w == v;
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4: the largest value of a chain sorted upward, by walking to its last box.
  //   invariant: the current box is valid (R4) and its values are among b's;
  //   invariant: every value of b is in p's values or below p.w (the walk left it behind, and
  //     by R2's ordering everything it left behind is below the box it moved to);
  //   measure: p's footprint (R3);
  //   after the loop: p has no next box, so p.w is the largest of p's values.
  class W1_Box {
    var w: int
    var nxt: W1_Box?
    ghost var Vals: set<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      decreases Repr
      ensures Inv() ==> this in Repr
    {
      this in Repr &&
      (nxt != null ==>
         nxt in Repr && nxt.Repr <= Repr && this !in nxt.Repr && nxt.Inv() &&
         (forall x :: x in nxt.Vals ==> w < x)) &&
      Vals == {w} + (if nxt == null then {} else nxt.Vals)
    }
  }

  method W1_largest(b: W1_Box) returns (x: int)
    requires b.Inv()
    ensures x in b.Vals && forall y :: y in b.Vals ==> y <= x
  {
    var p: W1_Box := b;
    while p.nxt != null
      invariant p.Inv() && p.Vals <= b.Vals
      invariant forall y :: y in b.Vals ==> y in p.Vals || y < p.w       // ◀ W1
      decreases p.Repr
    {
      p := p.nxt;
    }
    // ? assert forall y :: y in p.Vals ==> y <= p.w;
    x := p.w;
  }
}
