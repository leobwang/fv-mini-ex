/* Guide for M049 (Iterator over a linked list).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/04_objects_and_dynamic_frames/M049_linked_list_iterator/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M049` runs every experiment and prints what it says.
    tools/check-file takes only the repo's own problem, solution and guide files. To verify a
    scratch copy elsewhere, call Dafny directly from the repo root:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no stack, no sums).
Assumed: Dafny basics (classes, constructors, methods, `requires`/`ensures`, `modifies`, `old`,
`fresh`, `while` loops with invariants, sequences and slices) and M044/M045's dynamic-frames shape
(a ghost footprint `Repr`, an invariant that reads `this, Repr`, ghost updates).
*/
module M049Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Pos(s) = how many elements of s are positive. Like the exercise's spec function it peels off
  // the FIRST element: Pos(s) is defined from Pos(s[1..]).
  ghost function Pos(s: seq<int>): nat {
    if |s| == 0 then 0 else (if s[0] > 0 then 1 else 0) + Pos(s[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `ghost const k: T` (a ghost constant field) changes the CONTEXT: it is assigned once, in
  // the constructor, and never changes afterwards. So after any call (even one that `modifies`
  // the object) and at every loop head, `b.k` still has its value, with no `ensures` and no
  // invariant. A `ghost var` field of a modified object is forgotten instead. Never write
  // `old(b.k)`: it is a warning ("does not dereference the mutable heap"), an error here.
  class R1_Box {
    ghost const Start: int
    var w: int
    ghost var Tag: int

    constructor (v: int)
      ensures Start == v && w == v && Tag == v
    {
      Start := v;
      w := v;
      Tag := v;
    }

    method Bump()
      modifies this
      ensures w == old(w) + 1 && Tag == old(Tag)
    {
      w := w + 1;
    }
  }

  method R1_loop(b: R1_Box, n: nat)
    modifies b
    ensures b.Tag == old(b.Tag)
  {
    ghost var s0 := b.Start;
    for i := 0 to n
      invariant b.Tag == old(b.Tag)        // ◀ R1
    {
      b.Bump();
    }
    // ? assert b.Start == s0;
  }

  // R2 · an invariant that reads ANOTHER object's footprint (`reads this, box, box.Repr`) together
  // with the conjunct `this !in box.Repr` changes the CONTEXT of every method that writes only
  // `this`. The object does not own the box, but its invariant includes `box.Inv()`. Writing a
  // field of `this` can change `box.Inv()` only if `this` is one of the objects `box.Inv()` reads,
  // and `this !in box.Repr` rules that out, so `box.Inv()` survives by its reads clause (the frame).
  // An object made by `new` is never in an older footprint, so a constructor gets the conjunct for
  // free. Here the box's Inv is `opaque` (its body is hidden from callers), so the reads clause is
  // all the verifier has, as with the exercise's recursive Valid, which unfolds only two levels (R3).
  class R2_Box {
    var cell: array<int>
    ghost var Val: int
    ghost var Repr: set<object>

    opaque ghost predicate Inv()
      reads this, Repr
    {
      this in Repr && cell in Repr && cell.Length == 1 && Val == cell[0]
    }

    constructor (v: int)
      ensures Inv() && Val == v && fresh(Repr)
    {
      cell := new int[1](_ => v);
      Val := v;
      Repr := {this, cell};
      reveal Inv();
    }
  }

  class R2_Watch {
    ghost const box: R2_Box
    var seen: int

    ghost predicate Inv()
      reads this, box, box.Repr
    {
      box.Inv() &&
      this !in box.Repr &&                 // ◀ R2
      seen >= 0
    }

    constructor (b: R2_Box)
      requires b.Inv()
      ensures Inv() && box == b
    {
      box := b;
      seen := 0;
    }

    method Look()
      requires Inv()
      modifies this
      ensures Inv() && seen == old(seen) + 1
    {
      seen := seen + 1;
    }
  }

  method R2_make(b: R2_Box) returns (w: R2_Watch)
    requires b.Inv()
    ensures w.Inv() && w.box == b
  {
    w := new R2_Watch(b);
    // ? assert w !in b.Repr;
  }

  // R3 · one step down a recursive invariant changes the CONTEXT: from p.Inv() and
  // p.link != null the verifier unfolds Inv by itself and knows p.link.Inv(), that p.link's
  // footprint lies inside p's, and that p.link.Vals is p.Vals without its first element. No step
  // is needed. A cursor that moves from p to p.link keeps everything it needs. The unfolding stops
  // after two levels (p.Inv() and p.link.Inv()): here the chain has at least three links, but
  // |p.Vals| >= 3 also needs p.link.link.Vals != [], a third unfolding. An assert that names
  // p.link.link.Inv() makes the verifier unfold that one too.
  class R3_Link {
    var v: int
    var link: R3_Link?
    ghost var Vals: seq<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      decreases Repr
    {
      this in Repr &&
      (link == null ==> Vals == [v]) &&
      (link != null ==>
        link in Repr && link.Repr <= Repr && this !in link.Repr &&
        link.Inv() && Vals == [v] + link.Vals)
    }
  }

  method R3_step(p: R3_Link)
    requires p.Inv() && p.link != null && p.link.link != null
  {
    // ? assert p.link.Inv();
    // ? assert p.link.Repr <= p.Repr;
    // ? assert p.link.Vals == p.Vals[1..];
    // ? assert p.Vals[0] == p.v;
    // ? assert |p.Vals| >= 2;
    // ? assert |p.Vals| >= 3;
    // ? assert p.link.link.Inv() && |p.Vals| >= 3;
  }

  // R4 · a loop that calls methods of an object made in this method changes the GOAL LIST. At the
  // loop head the verifier forgets every field of every object allocated in the method (the loop
  // may write them), so the object's invariant, and every fact about its ghost fields, must be
  // loop invariants. A method call may not appear in a loop guard ("expression is not allowed to
  // invoke a method"), so the guard is a bool local that the body refreshes, tied to the ghost
  // state by an invariant. Dafny guesses no termination measure for a bare bool guard: name a
  // ghost one with `decreases`.
  class R4_Tape {
    var n: nat
    ghost var Left: seq<int>

    ghost predicate Inv()
      reads this
    {
      |Left| == n
    }

    constructor (s: seq<int>)
      ensures Inv() && Left == s
    {
      n := |s|;
      Left := s;
    }

    method More() returns (b: bool)
      requires Inv()
      ensures b <==> Left != []
    {
      b := n > 0;
    }

    method Drop()
      requires Inv() && Left != []
      modifies this
      ensures Inv() && Left == old(Left)[1..]
    {
      n := n - 1;
      Left := Left[1..];
    }
  }

  method R4_drain(s: seq<int>)
  {
    var t := new R4_Tape(s);
    var more := t.More();
    while more
      invariant t.Inv()                    // ◀ R4
      invariant more <==> t.Left != []     // ◀ R4
      decreases |t.Left|                   // ◀ R4
    {
      t.Drop();
      more := t.More();
    }
  }

  // R5 · for a function that peels off the FIRST element, the loop invariant that works is about
  // what is LEFT: `c + Pos(a[i..]) == Pos(a)` changes the GOAL LIST. It holds at i = 0
  // (`a[0..]` is `a`), one pass keeps it because Pos(a[i..]) unfolds at its front by itself, and at
  // the end `a[|a|..]` is empty, so c == Pos(a). The other form, "c counts the part already
  // scanned", needs Pos(a[..i + 1]) unfolded at its BACK, which the verifier cannot do without an
  // induction lemma.
  method R5_count(a: seq<int>) returns (c: nat)
    ensures c == Pos(a)
  {
    c := 0;
    for i := 0 to |a|
      invariant c + Pos(a[i..]) == Pos(a)  // ◀ R5
    {
      // ? assert Pos(a[i..]) == (if a[i] > 0 then 1 else 0) + Pos(a[i + 1..]);
      // ? assert Pos(a[..i + 1]) == Pos(a[..i]) + (if a[i] > 0 then 1 else 0);
      if a[i] > 0 { c := c + 1; }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: a cursor over a chain of links that it does not own. Its invariant reads the
  // chain's footprint and says `this !in top.Repr` (R2); `at` points into the chain (R3). Its ghost
  // model is an index, not a sequence: Done counts the links already skipped, and `at` holds the
  // values from position Done on (`at.Vals == top.Vals[Done..]`). Skip moves `at` one link along
  // and adds 1 to Done: a real move and a ghost update, and the chain's invariant survives because
  // Skip writes only `this`.
  class W1_Link {
    var v: int
    var link: W1_Link?
    ghost var Vals: seq<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      decreases Repr
    {
      this in Repr &&
      (link == null ==> Vals == [v]) &&
      (link != null ==>
        link in Repr && link.Repr <= Repr && this !in link.Repr &&
        link.Inv() && Vals == [v] + link.Vals)
    }
  }

  class W1_Cursor {
    ghost const top: W1_Link
    var at: W1_Link?
    ghost var Done: nat

    ghost predicate Inv()
      reads this, top, top.Repr
    {
      top.Inv() && this !in top.Repr && Done <= |top.Vals| &&
      (at == null ==> Done == |top.Vals|) &&
      (at != null ==>
        at in top.Repr && at.Repr <= top.Repr && at.Inv() && at.Vals == top.Vals[Done..])
    }

    constructor (t: W1_Link)
      requires t.Inv()
      ensures Inv() && top == t && Done == 0
    {
      top := t;
      at := t;
      Done := 0;
    }

    method Peek() returns (b: bool)
      requires Inv()
      ensures b <==> Done < |top.Vals|
    {
      b := at != null;
    }

    method Skip() returns (y: int)
      requires Inv() && Done < |top.Vals|
      modifies this
      ensures Inv() && y == top.Vals[old(Done)] && Done == old(Done) + 1
    {
      y := at.v;
      at := at.link;                       // ◀ W1
      Done := Done + 1;                    // ◀ W1
    }
  }

  // W2 · R4 + R5: count the positive values of a chain by driving a cursor made in this method.
  //   the guard: a bool local refreshed by Peek (R4);
  //   invariants: the cursor's Inv (R4), the bool's meaning (R4), and the count of what is left
  //   (R5): c plus Pos of the values from position Done on is Pos of the whole chain;
  //   decreases: how many values are left, |t.Vals| - k.Done (R4).
  method W2_count(t: W1_Link) returns (c: nat)
    requires t.Inv()
    ensures c == Pos(t.Vals)
  {
    var k := new W1_Cursor(t);
    c := 0;
    var more := k.Peek();
    while more
      invariant k.Inv()
      invariant more <==> k.Done < |t.Vals|
      invariant c + Pos(t.Vals[k.Done..]) == Pos(t.Vals)   // ◀ W2
      decreases |t.Vals| - k.Done
    {
      var y := k.Skip();
      if y > 0 { c := c + 1; }
      more := k.Peek();
    }
    // ? assert k.Done == |t.Vals|;
  }
}
