/* Guide for M048 (Linked nodes with a recursive Valid).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/04_objects_and_dynamic_frames/M048_node_chain_recursive_valid/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M048` runs every experiment and prints what it says.
    tools/check-file takes only the repo's own problem, solution and guide files. To verify a
    scratch copy elsewhere, call Dafny directly from the repo root:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a pair of chains, no stack).
Assumed: Dafny basics (classes, constructors, methods, `requires`/`ensures`, `modifies`, `old`,
`fresh`, sequences) and the dynamic-frames shape of M044 and M045 (a ghost footprint `Repr`, an
invariant that reads `this, Repr`, ghost updates, a mutator's `fresh(Repr - old(Repr))`).
*/
module M048Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Each class below is a BOX in a chain: an int `w` and a nullable `link` to the following box. From
  // R2 on, a box also has a ghost `Total` (the sum of the w's from this box to the end of the
  // chain) and a ghost footprint `Repr` (this box and every box after it), and a recursive
  // invariant Inv(). Every entry has its own copy of the class, so its errors stay local.

  // ==== Part R ===============================================================================

  // R1 · `p: R1_Box?` (a nullable class type) changes the GOAL LIST: every field access p.w
  // must prove p != null. Without the `?` the type excludes null. Inside `if p != null` the
  // verifier knows it; so it does after any fact that rules null out, such as a requires
  // `p == null ==> n == 0` together with n != 0, with no test on p at all.
  class R1_Box {
    var w: int
    var link: R1_Box?
  }

  method R1_peek(p: R1_Box?, n: int) returns (x: int)
    requires p == null ==> n == 0
  {
    x := 0;
    // ? x := p.w;
    if n != 0 {
      // ? assert p != null;
      x := p.w;
      // ? x := p.link.w;
    }
  }

  // R2 · a recursive invariant `Inv() reads this, Repr decreases Repr` that calls link.Inv()
  // changes the GOAL LIST: Dafny must prove that each call is on a strictly smaller footprint.
  // link.Repr <= Repr alone allows link.Repr == Repr; `this !in link.Repr` (with this in Repr)
  // makes it strictly smaller. In return, wherever Inv() is known, the verifier unfolds it: it
  // knows link.Inv(), the link's footprint inside this one, and Total's equation.
  class R2_Box {
    var w: int
    var link: R2_Box?
    ghost var Total: int
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      decreases Repr
    {
      this in Repr &&
      (link == null ==> Total == w) &&
      (link != null ==>
         link in Repr && link.Repr <= Repr &&
         this !in link.Repr &&               // ◀ R2
         link.Inv() && Total == w + link.Total)
    }
  }

  method R2_peek(p: R2_Box)
    requires p.Inv() && p.link != null
  {
    // ? assert p.link.Inv();
    // ? assert p.Total == p.w + p.link.Total;
    // ? assert p.link.Repr < p.Repr;
  }

  // R3 · a constructor that puts a new box in front of an existing chain, with
  // `Repr := {this} + rest.Repr;`, changes the CONTEXT: the new box's footprint is itself plus
  // the WHOLE footprint of the chain behind it. `this !in rest.Repr` needs no proof, since this is
  // new. Its caller learns only what the ensures say: fresh(Repr - rest.Repr) (everything that
  // is not rest's is new), NOT that Repr == {this} + rest.Repr. A `new;` line divides a
  // constructor body in two: before it this's fields are being set up, after it this is a
  // finished object. This body has no `new;`, so all of it is the first part: use this only to
  // assign its fields, and test and read rest, never link.
  class R3_Box {
    var w: int
    var link: R3_Box?
    ghost var Total: int
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      decreases Repr
    {
      this in Repr &&
      (link == null ==> Total == w) &&
      (link != null ==>
         link in Repr && link.Repr <= Repr && this !in link.Repr &&
         link.Inv() && Total == w + link.Total)
    }

    constructor (x: int, rest: R3_Box)
      requires rest.Inv()
      ensures Inv() && Total == x + rest.Total
      ensures fresh(Repr - rest.Repr)
    {
      w := x;
      link := rest;
      Total := x + rest.Total;
      Repr := {this} + rest.Repr;          // ◀ R3
    }
  }

  method R3_front(q: R3_Box)
    requires q.Inv()
  {
    var p := new R3_Box(1, q);
    // ? assert p !in q.Repr;
    // ? assert p.Repr == {p} + q.Repr;
    // ? assert q.Inv() && p.Total == 1 + q.Total;
  }

  // R4 · a recursive mutator `link.BumpLast(k)` with `decreases Repr` changes the GOAL LIST and
  // then the CONTEXT. The goals: the call must be on a smaller footprint (decreases Repr, which
  // Inv's link.Repr < Repr gives) and inside the caller's modifies (link.Repr <= Repr). After
  // the call the caller knows only the callee's ensures: link.Inv(), its new Total, and that
  // link.Repr gained only fresh objects. So link.Repr <= Repr is LOST (even if nothing was
  // allocated), and the caller restores it with `Repr := Repr + link.Repr;`, then updates its
  // own ghost Total from the link's new one. this !in link.Repr survives: this is not fresh.
  class R4_Box {
    var w: int
    var link: R4_Box?
    ghost var Total: int
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      decreases Repr
      ensures Inv() ==> this in Repr
    {
      this in Repr &&
      (link == null ==> Total == w) &&
      (link != null ==>
         link in Repr && link.Repr <= Repr && this !in link.Repr &&
         link.Inv() && Total == w + link.Total)
    }

    // adds k to the w of the LAST box of the chain
    method BumpLast(k: int)
      requires Inv()
      modifies Repr
      decreases Repr                       // ◀ R4
      ensures Inv() && fresh(Repr - old(Repr))
      ensures Total == old(Total) + k
    {
      if link == null {
        w := w + k;
        Total := w;
      } else {
        link.BumpLast(k);
        // ? assert link.Repr <= Repr;
        // ? assert this !in link.Repr;
        Repr := Repr + link.Repr;          // ◀ R4
        Total := w + link.Total;           // ◀ R4
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R4 one level up: a PAIR that owns two disjoint chains (R4_Box) and keeps their sum.
  //   BumpBoth calls BumpLast on each chain. The first call leaves the second chain valid: its
  //   footprint is disjoint from the first's, and the first's grew only by fresh objects.
  //   Afterwards both footprints may have grown: add them to the pair's Repr, then update the
  //   pair's ghost Sum from the chains' new Totals.
  class W1_Pair {
    var left: R4_Box
    var right: R4_Box
    ghost var Sum: int
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
    {
      this in Repr &&
      left in Repr && left.Repr <= Repr && this !in left.Repr &&
      right in Repr && right.Repr <= Repr && this !in right.Repr &&
      left.Repr !! right.Repr &&
      left.Inv() && right.Inv() && Sum == left.Total + right.Total
    }

    constructor (a: R4_Box, b: R4_Box)
      requires a.Inv() && b.Inv() && a.Repr !! b.Repr
      ensures Inv() && Sum == a.Total + b.Total
    {
      left := a;
      right := b;
      Sum := a.Total + b.Total;
      Repr := {this} + a.Repr + b.Repr;
    }

    method BumpBoth(k: int)
      requires Inv()
      modifies Repr
      ensures Inv() && fresh(Repr - old(Repr)) && Sum == old(Sum) + 2 * k
    {
      left.BumpLast(k);
      // ? assert right.Inv();
      right.BumpLast(k);
      Repr := Repr + left.Repr + right.Repr;   // ◀ W1
      Sum := left.Total + right.Total;         // ◀ W1
    }
  }
}
