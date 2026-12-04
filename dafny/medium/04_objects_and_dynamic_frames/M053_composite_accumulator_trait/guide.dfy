/* Guide for M053 (Composite accumulator through a trait).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/04_objects_and_dynamic_frames/M053_composite_accumulator_trait/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M053` runs every experiment and prints what it says.
    tools/check-file takes only the repo's own problem, solution and guide files. To verify a
    scratch copy elsewhere, call Dafny directly from the repo root:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no accumulators, no pairs).
Assumed: Dafny basics (classes, constructors, methods, `requires`/`ensures`, `modifies`, `old`,
`fresh`), M052's traits (`extends`, bodies for the trait's members, calls through the trait) and
M044/M045's dynamic-frames shape (a ghost footprint `Repr`, an invariant that reads `this, Repr`,
`fresh(Repr - old(Repr))`).
*/
module M053Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Box: anything with a ghost value Val, a ghost footprint Repr and an invariant Inv() that
  // reads only `this, Repr`. Bump() raises Val by 1 and lets Repr grow only by new objects.
  // Slot is the simplest box: Val is its one field v. A WRAP (the R classes below) is a box that
  // owns one inner box and has the same Val; every entry has its own copy, so its errors stay
  // local.
  trait Box {
    ghost var Val: int
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
      decreases Repr, 1
      ensures Inv() ==> this in Repr

    method Bump()
      requires Inv()
      modifies Repr
      decreases Repr
      ensures Inv() && fresh(Repr - old(Repr)) && Val == old(Val) + 1
  }

  class Slot extends Box {
    var v: int

    ghost predicate Inv()
      reads this, Repr
      decreases Repr, 1
      ensures Inv() ==> this in Repr
    {
      this in Repr && Val == v
    }

    constructor ()
      ensures Inv() && fresh(Repr) && Val == 0
    {
      v := 0;
      Val := 0;
      Repr := {this};
    }

    method Bump()
      requires Inv()
      modifies Repr
      decreases Repr
      ensures Inv() && fresh(Repr - old(Repr)) && Val == old(Val) + 1
    {
      v := v + 1;
      Val := Val + 1;
    }
  }

  // ==== Part R ===============================================================================

  // R1 · calling a sub-object's Inv() inside Inv() changes the GOAL LIST: the call must stay
  // inside Inv's frame (`reads this, Repr`) and must terminate. So, BEFORE the call, earlier
  // conjuncts must say inner in Repr and inner.Repr <= Repr (&& reads left to right), and
  // this !in inner.Repr makes inner.Repr strictly smaller than Repr (this is in one, not the
  // other), which is what `decreases Repr, 1` compares. inner has the trait's type, so the call
  // runs whichever class inner really is.
  class R1_Wrap extends Box {
    const inner: Box

    ghost predicate Inv()
      reads this, Repr
      decreases Repr, 1
      ensures Inv() ==> this in Repr
    {
      this in Repr &&
      // ? inner.Inv() &&
      inner in Repr &&
      inner.Repr <= Repr &&
      this !in inner.Repr &&                 // ◀ R1
      inner.Inv() &&
      Val == inner.Val
    }

    constructor (i: Box)
      requires i.Inv()
      ensures Inv() && fresh(Repr - i.Repr) && inner == i
    {
      inner := i;
      Val := i.Val;
      Repr := {this} + i.Repr;
    }

    method Bump()
      requires Inv()
      modifies Repr
      decreases Repr
      ensures Inv() && fresh(Repr - old(Repr)) && Val == old(Val) + 1
    {
      inner.Bump();
      Repr := Repr + inner.Repr;
      Val := Val + 1;
    }
  }

  // R2 · `inner.Bump();` on an owned sub-object changes the CONTEXT by the TRAIT's ensures:
  // inner.Inv() again, inner.Val one higher, and fresh(inner.Repr - old(inner.Repr)), so every
  // object that joined inner.Repr is new; in particular this is still not in it. But inner.Repr
  // may have grown, so `inner.Repr <= Repr` is lost until the owner adds inner.Repr to its own
  // Repr. Only new objects join, so the owner's fresh(Repr - old(Repr)) still holds.
  class R2_Wrap extends Box {
    const inner: Box

    ghost predicate Inv()
      reads this, Repr
      decreases Repr, 1
      ensures Inv() ==> this in Repr
    {
      this in Repr &&
      inner in Repr &&
      inner.Repr <= Repr &&
      this !in inner.Repr &&
      inner.Inv() &&
      Val == inner.Val
    }

    constructor (i: Box)
      requires i.Inv()
      ensures Inv() && fresh(Repr - i.Repr) && inner == i
    {
      inner := i;
      Val := i.Val;
      Repr := {this} + i.Repr;
    }

    method Bump()
      requires Inv()
      modifies Repr
      decreases Repr
      ensures Inv() && fresh(Repr - old(Repr)) && Val == old(Val) + 1
    {
      inner.Bump();
      // ? assert this !in inner.Repr;
      // ? assert inner.Repr <= Repr;
      Repr := Repr + inner.Repr;             // ◀ R2
      Val := Val + 1;
    }
  }

  // R3 · a constructor that takes ownership of a given object i, with
  // `ensures fresh(Repr - i.Repr)`, changes the GOAL LIST: Repr must hold this and everything
  // i owns, and nothing else that is old. `Repr := {this} + i.Repr;` does it: this is the only
  // new object, and this !in i.Repr holds with no step, because this is being allocated now and
  // i.Repr existed before. i.Inv() still holds at the end: the constructor writes nothing it
  // was given.
  class R3_Wrap extends Box {
    const inner: Box

    ghost predicate Inv()
      reads this, Repr
      decreases Repr, 1
      ensures Inv() ==> this in Repr
    {
      this in Repr &&
      inner in Repr &&
      inner.Repr <= Repr &&
      this !in inner.Repr &&
      inner.Inv() &&
      Val == inner.Val
    }

    constructor (i: Box)
      requires i.Inv()
      ensures Inv() && fresh(Repr - i.Repr) && inner == i
    {
      inner := i;
      Val := i.Val;
      Repr := {this} + i.Repr;               // ◀ R3
    }

    method Bump()
      requires Inv()
      modifies Repr
      decreases Repr
      ensures Inv() && fresh(Repr - old(Repr)) && Val == old(Val) + 1
    {
      inner.Bump();
      Repr := Repr + inner.Repr;
      Val := Val + 1;
    }
  }

  // R4 · disjoint footprints, `requires a.Repr !! b.Repr` (no object in both), change the
  // CONTEXT after a.Bump(): a.Bump() may write only a.Repr, and b.Inv() reads only b and b.Repr,
  // so b.Inv() and b.Val keep their values. b in b.Repr (from b.Inv()'s ensures) puts b itself
  // out of a's reach too. Without !! the two may share an object, and b is forgotten.
  method R4_keep(a: Box, b: Box)
    requires a.Inv() && b.Inv()
    requires a.Repr !! b.Repr                // ◀ R4
    modifies a.Repr
    ensures b.Inv() && b.Val == old(b.Val)
  {
    a.Bump();
    // ? a.Bump();
  }

  // R5 · `decreases Repr` on the trait's method changes the GOAL LIST of every call through the
  // trait: `inner.Bump()` inside a Bump must have a smaller inner.Repr. Each class repeats the
  // clause, because a class method's measure must be at most the trait's; without it the class
  // method gets a default measure that is not.
  class R5_Slot extends Box {
    var v: int

    ghost predicate Inv()
      reads this, Repr
      decreases Repr, 1
      ensures Inv() ==> this in Repr
    {
      this in Repr && Val == v
    }

    method Bump()
      requires Inv()
      modifies Repr
      decreases Repr                         // ◀ R5
      ensures Inv() && fresh(Repr - old(Repr)) && Val == old(Val) + 1
    {
      v := v + 1;
      Val := Val + 1;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R4: a wrap around a slot, and a second slot made after it, both bumped through a
  // seq<Box>, then the wrap bumped directly. The second slot's footprint is fresh, so it is
  // disjoint from the wrap's (R3, R4), and Bump's fresh(Repr - old(Repr)) keeps them disjoint.
  // The inner slot x belongs to w: change it only through w.
  method W1_client() returns (w: R3_Wrap, s: Slot)
    ensures w.Inv() && w.Val == 2 && s.Inv() && s.Val == 1
  {
    var x := new Slot();
    w := new R3_Wrap(x);
    s := new Slot();
    // ? assert w.Repr !! s.Repr;
    var bs: seq<Box> := [w as Box, s as Box];
    bs[0].Bump();
    bs[1].Bump();                            // ◀ W1
    w.Bump();
    // ? x.Bump();
  }
}
