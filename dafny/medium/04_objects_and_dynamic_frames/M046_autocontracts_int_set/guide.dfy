/* Guide for M046 (Array-backed set with autocontracts).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/04_objects_and_dynamic_frames/M046_autocontracts_int_set/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M046` runs every experiment and prints what it says.
    tools/check-file takes only the repo's own problem, solution and guide files. To verify a
    scratch copy elsewhere, call Dafny directly from the repo root:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no set of values, no Add, no
Contains).
Assumed: Dafny basics (classes, constructors, methods, `requires`/`ensures`, `modifies`, `old`,
`fresh`, arrays, `while` loops with invariants, forall statements) and M044/M045's dynamic-frames
shape (a ghost footprint `Repr`, an invariant that reads `this, Repr`, ghost updates).
One exception to "the guide never uses the exercise's names": {:autocontracts} works only with an
invariant named `Valid()`, so the boxes below name theirs `Valid` too.
*/
module M046Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Each class below is a BOX: an array `cell` and a ghost copy `Val` of its slot 0. It carries
  // {:autocontracts}, so it declares no Repr and no frame clauses: Dafny writes them. Every entry
  // has its own copy of the class, so its errors stay local.

  // ==== Part R ===============================================================================

  // R1 · `class {:autocontracts} C` changes the GOAL LIST of every member and the CONTEXT of every
  // caller. Dafny declares `ghost var Repr: set<object?>` and writes M044's contract for you:
  //   Valid(): adds `reads this, Repr` and `ensures Valid() ==> this in Repr`, and puts
  //     `this in Repr && null !in Repr && cell in Repr` (one conjunct per array or object field)
  //     in front of the body you wrote;
  //   constructor: adds `ensures Valid() && fresh(Repr)`, and at the end of the body a `new;`
  //     line and `Repr := {this, cell}`;
  //   a method that writes fields: adds `requires Valid()`, `modifies Repr`,
  //     `ensures Valid() && fresh(Repr - old(Repr))`, and a Repr update at the end of the body;
  //   a query (a method that assigns only locals and out-parameters): adds `requires Valid()`.
  // It never updates YOUR ghost fields: `Val` is yours to keep in step.
  class {:autocontracts} R1_Box {
    var cell: array<int>
    ghost var Val: int

    ghost predicate Valid()
    {
      cell.Length == 1 && Val == cell[0]
    }

    constructor (v: int)
      ensures Val == v
    {
      cell := new int[1](_ => v);
      Val := v;
    }

    method Bump()
      ensures Val == old(Val) + 1
    {
      // ? assert this in Repr && cell in Repr;
      cell[0] := cell[0] + 1;
      Val := Val + 1;                      // ◀ R1
    }
  }

  method R1_client()
  {
    var b := new R1_Box(1);
    var s := new R1_Box(1);
    // ? assert b.Repr !! s.Repr;
    b.Bump();
    b.Bump();
    // ? assert s.Valid() && s.Val == 1 && b.Val == 3;
  }

  // R2 · the generated Repr update runs at the END of a method body. So when a method points a field
  // at a new array (`cell := c;`), you write no `Repr := Repr + {c};`: autocontracts adds it. But
  // until that end, the new array is not in Repr and Valid() is false, so a call that requires
  // Valid() (any other method of the class) must come BEFORE the swap `cell := c;`. Allocating
  // and filling the new array c changes nothing Valid() reads.
  class {:autocontracts} R2_Box {
    var cell: array<int>
    ghost var Val: int

    ghost predicate Valid()
    {
      cell.Length >= 1 && Val == cell[0]
    }

    constructor (v: int)
      ensures Val == v
    {
      cell := new int[1](_ => v);
      Val := v;
    }

    method Peek() returns (r: int)
      ensures r == Val
    {
      r := cell[0];
    }

    method Grow()
      ensures Val == old(Val)
    {
      // ? var r0 := Peek();
      var c := new int[2 * cell.Length];
      c[0] := cell[0];
      cell := c;
      // ? assert cell in Repr;
      // ? var r1 := Peek();
    }
  }

  method R2_client()
  {
    var b := new R2_Box(1);
    var s := new R2_Box(1);
    b.Grow();
    b.Grow();
    // ? assert b.Repr !! s.Repr && s.Valid() && s.Val == 1;
  }

  // R3 · `(set i | 0 <= i < n :: a[i])` (a set comprehension over an array prefix) is the set of the
  // values a[0], ..., a[n-1]. y is a member exactly when y == a[i] for some i in the range, so a
  // proof of `y in S` needs a term a[t] with a[t] == y (the witness). Every a[i] it reads must be
  // in range: a bound such as `n <= a.Length` must come BEFORE it in the same && chain.
  ghost predicate R3_Holds(a: array<int>, n: nat, S: set<int>)
    reads a
  {
    n <= a.Length &&                       // ◀ R3
    S == (set i | 0 <= i < n :: a[i])
  }

  method R3_members(a: array<int>, S: set<int>)
    requires a.Length == 2 && R3_Holds(a, 2, S)
    requires forall i :: 0 <= i < 2 ==> a[i] == 7
  {
    // ? assert a[1] in S;
    // ? assert 7 in S;
    // ? assert a[0] == 7 && 7 in S;
    // ? assert 8 !in S;
  }

  // R4 · `assert forall i :: 0 <= i < n ==> a[i] == old(a[i]);` (after writing a[n]) changes the
  // CONTEXT. The comprehension over a's cells is used only at terms a[i] read in the CURRENT heap.
  // After a write, the old set is about the cells before the write, and the verifier does not
  // connect the two by itself. This assert mentions every cell in both heaps and equates them;
  // afterwards the new comprehension is the old one plus the written value.
  method R4_write(a: array<int>, n: nat, x: int, ghost S: set<int>)
    requires R3_Holds(a, n, S) && n < a.Length
    modifies a
    ensures R3_Holds(a, n + 1, S + {x})
  {
    a[n] := x;
    // ? assert a[n] == x;
    assert forall i :: 0 <= i < n ==> a[i] == old(a[i]);   // ◀ R4
  }

  // R5 · a scan loop with the invariant "no cell scanned so far holds x" changes the GOAL LIST:
  // after the loop, x is in no cell of the prefix, so x is not in the comprehension. A hit
  // returns early, and `x in S` follows with no step: a[i] is the witness (R3).
  method R5_find(a: array<int>, n: nat, x: int, ghost S: set<int>) returns (b: bool)
    requires n <= a.Length && S == (set i | 0 <= i < n :: a[i])
    ensures b <==> x in S
  {
    var i := 0;
    while i < n
      invariant i <= n
      invariant forall k :: 0 <= k < i ==> a[k] != x      // ◀ R5
    {
      if a[i] == x { return true; }
      i := i + 1;
    }
    return false;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: a row of lamps, where Lit is the set of the INDICES of the lamps that are
  // on (a comprehension that filters indices, not one that collects values). Light(k) switches
  // lamp k on, growing the array first when k is past its end.
  //   the class: autocontracts, so no Repr and no frame clauses (R1);
  //   Light: grow and swap the field, no Repr update (R2); write, then the ghost update (R1);
  //   the client: two rows, interleaved calls, both keep their values.
  // No R4 bridge is needed here: membership of index i reads lamp[i] directly. A set of VALUES
  // (R3, R4) needs an index as witness, which is why the bridge is needed there.
  class {:autocontracts} W1_Lamps {
    var lamp: array<int>
    ghost var Lit: set<int>

    ghost predicate Valid()
    {
      Lit == (set i | 0 <= i < lamp.Length && lamp[i] == 1)
    }

    constructor ()
      ensures Lit == {}
    {
      lamp := new int[2](_ => 0);
      Lit := {};
    }

    method Light(k: nat)
      ensures Lit == old(Lit) + {k}
    {
      if k >= lamp.Length {
        var c := new int[k + 1](_ => 0);
        forall i | 0 <= i < lamp.Length { c[i] := lamp[i]; }   // ◀ W1
        lamp := c;                                             // ◀ W1
      }
      lamp[k] := 1;
      Lit := Lit + {k};                                        // ◀ W1
    }
  }

  method W1_client()
  {
    var b := new W1_Lamps();
    var s := new W1_Lamps();
    b.Light(5);
    s.Light(0);
    b.Light(1);
    // ? assert b.Valid() && b.Lit == {1, 5};
    // ? assert s.Valid() && s.Lit == {0};
  }
}
