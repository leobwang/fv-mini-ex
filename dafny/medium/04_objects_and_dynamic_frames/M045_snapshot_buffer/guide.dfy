/* Guide for M045 (Snapshot keeps its own frame).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/04_objects_and_dynamic_frames/M045_snapshot_buffer/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M045` runs every experiment and prints what it says.
    tools/check-file takes only the repo's own problem, solution and guide files. To verify a
    scratch copy elsewhere, call Dafny directly from the repo root:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no buffer, no Set, no Snapshot).
Assumed: Dafny basics (classes, constructors, methods, `requires`/`ensures`, `modifies`, `old`,
`fresh`, arrays, sequences and slices) and M044's dynamic-frames shape (a ghost footprint `Repr`,
an invariant that reads `this, Repr`, ghost updates).
*/
module M045Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Each class below is a BOX: one slot `cell` (an array of length 1) and a ghost copy `Val` of
  // what it holds. Its footprint Repr holds the box and its array, and its invariant Inv() reads
  // only `this, Repr`. Every entry has its own copy of the class, so its errors stay local.

  // ==== Part R ===============================================================================

  // R1 · `a := new int[n](_ => e);` (an array with an initializer) changes the CONTEXT: every
  // element is known to be e, so `a[..] == seq(n, _ => e)` holds. A plain `new int[n]` gives
  // elements with NO known value (not 0). `seq(n, f)` (a sequence comprehension) is the sequence
  // [f(0), ..., f(n-1)], so `seq(n, _ => e)` is n copies of e: the matching ghost sequence, for a
  // model that must equal the new array's contents.
  method R1_ones(n: nat) returns (a: array<int>)
    ensures fresh(a) && a[..] == seq(n, _ => 1)
  {
    a := new int[n](_ => 1);
    // ? a := new int[n];
  }

  // R2 · `ensures fresh(Repr)` on a constructor changes the CONTEXT of every caller: after
  // `r := new C(..)`, the whole footprint r.Repr is new, so none of it is an object the caller
  // already had. That is what lets a method promise `fresh(r.Repr)` about an object it returns.
  // Without that ensures the caller knows only fresh(r) (the object itself), not its array.
  class R2_Box {
    var cell: array<int>
    ghost var Val: int
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
    {
      this in Repr && cell in Repr && cell.Length == 1 && Val == cell[0]
    }

    constructor (v: int)
      ensures Inv() && Val == v
      ensures fresh(Repr)                  // ◀ R2
    {
      cell := new int[1](_ => v);
      Val := v;
      Repr := {this, cell};
    }
  }

  method R2_make(o: R2_Box) returns (r: R2_Box)
    requires o.Inv()
    ensures r.Inv() && r.Val == o.Val
    ensures fresh(r.Repr)
  {
    r := new R2_Box(o.cell[0]);
    // ? r := o;
  }

  // R3 · writing the fields of an object made in this method (`c.cell[0] := 7;`, `c.Val := 7;`)
  // changes the CONTEXT and needs no `modifies` clause: c is fresh, and c.cell is fresh too,
  // because c.Inv() puts it in c.Repr and the constructor promises fresh(c.Repr) (R2). Ghost
  // fields of c are written the same way. A write to an object the method was GIVEN is rejected
  // unless the method's `modifies` names it.
  class R3_Box {
    var cell: array<int>
    ghost var Val: int
    ghost var Repr: set<object>

    ghost predicate Inv()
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
    }
  }

  method R3_seven(o: R3_Box) returns (c: R3_Box)
    requires o.Inv()
    ensures c.Inv() && c.Val == 7
  {
    c := new R3_Box(0);
    // ? assert fresh(c.cell);
    // ? o.cell[0] := 7;
    c.cell[0] := 7;                        // ◀ R3
    // ? assert c.Inv();
    c.Val := 7;                            // ◀ R3
  }

  // R4 · `forall k | 0 <= k < n { b[k] := a[k]; }` (a forall statement) changes the CONTEXT: all
  // the writes happen at once, and afterwards `b[k] == a[k]` is known for every k in the range.
  // No loop and no invariant. b is fresh, so a is unchanged. (A `for` loop that writes the array
  // of an object made in the method needs invariants about that object's fields, because the
  // loop may write any object made in the method; the forall statement has no loop head.)
  method R4_copy(a: array<int>) returns (b: array<int>)
    ensures fresh(b) && b[..] == a[..]
  {
    b := new int[a.Length];
    forall k | 0 <= k < a.Length { b[k] := a[k]; }   // ◀ R4
    // ? assert a[..] == old(a[..]);
  }

  // R5 · `ensures fresh(Repr - old(Repr))` on a mutator changes the CONTEXT of its callers: every
  // object that JOINED the footprint is new. So if b's and s's footprints were disjoint before
  // `b.Grow()`, they still are after it, and the caller may call b.Grow() again knowing s is out
  // of reach. Without it the footprint could have swallowed s's objects. (One call alone never
  // reaches s: a call's modifies clause is read before the call. The SECOND call is the danger.)
  class R5_Box {
    var cell: array<int>
    ghost var Val: int
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
    {
      this in Repr && cell in Repr && cell.Length == 1 && Val == cell[0]
    }

    method Grow()
      requires Inv()
      modifies Repr
      ensures Inv() && Val == old(Val)
      ensures fresh(Repr - old(Repr))      // ◀ R5
    {
      var c := new int[1];
      c[0] := cell[0];
      cell := c;
      Repr := Repr + {c};
    }
  }

  method R5_keep(b: R5_Box, s: R5_Box)
    requires b.Inv() && s.Inv() && b.Repr !! s.Repr
    modifies b.Repr
    ensures b.Repr !! s.Repr
  {
    b.Grow();
    // ? b.Grow(); assert s.Inv() && s.Val == old(s.Val);
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R5: a box with a mutator Bump, then a client with two boxes.
  //   Bump: write the slot, then the ghost update; Repr does not change, so
  //   fresh(Repr - old(Repr)) holds (the difference is empty);
  //   the client: two boxes made by the constructor have fresh, so disjoint, footprints (R2), and
  //   b's footprint never grows by an old object (R5), so s survives two Bumps of b.
  class W1_Box {
    var cell: array<int>
    ghost var Val: int
    ghost var Repr: set<object>

    ghost predicate Inv()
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
    }

    method Bump()
      requires Inv()
      modifies Repr
      ensures Inv() && fresh(Repr - old(Repr)) && Val == old(Val) + 1
    {
      cell[0] := cell[0] + 1;
      Val := Val + 1;                      // ◀ W1
    }
  }

  method W1_client()
  {
    var b := new W1_Box(1);
    var s := new W1_Box(1);
    b.Bump();
    b.Bump();
    // ? assert s.Inv() && s.Val == 1 && b.Val == 3;
  }
}
