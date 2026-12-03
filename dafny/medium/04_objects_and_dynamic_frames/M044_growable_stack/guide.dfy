/* Guide for M044 (Growable stack).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/04_objects_and_dynamic_frames/M044_growable_stack/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M044` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no stack, no push or pop).
Assumed: Dafny basics (classes, constructors, methods, `requires`/`ensures`, `modifies`, arrays,
sequences and slices).
*/
module M044Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Each class below owns some arrays. It lists them, and itself, in a ghost field Repr (its
  // footprint), and its invariant Inv() reads only `this, Repr`. Inv() checks that an array is in
  // Repr BEFORE it reads the array's elements: that is what makes `reads this, Repr` enough.

  // ==== Part R ===============================================================================

  // R1 · `Repr := {this, a};` in a constructor changes the CONTEXT for the constructor's `ensures`.
  // A ghost field starts with no known value, so the constructor must set Repr. `this` (the new
  // object) and every array made with `new` are fresh, so `fresh(Repr)` holds, and Inv()'s
  // `this in Repr && a in Repr` hold. Ghost fields are assigned like any other field (and cost
  // nothing at run time: they are erased).
  class R1_Pair {
    var a: array<int>
    var b: array<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
    {
      this in Repr && a in Repr && b in Repr && a.Length == b.Length == 2
    }

    constructor ()
      ensures Inv() && fresh(Repr)
    {
      a := new int[2];
      b := new int[2];
      Repr := {this, a, b};            // ◀ R1
      // ? Repr := {this, a};
    }
  }

  // R2 · a ghost update (`Items := Items[..k];`, `Items := Items[i := v];`, `Items := Items + [x];`)
  // changes the CONTEXT: the ghost model now describes the new concrete state. The verifier never
  // updates a ghost field by itself. Here the abstraction is `Items == a[..n]`: the first n slots
  // of a ARE the model. After changing n or a slot, the matching ghost update keeps it; the
  // verifier compares the two sequences (a[..n] and the new Items) by itself.
  class R2_Tape {
    var a: array<int>
    var n: nat
    ghost var Items: seq<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
    {
      this in Repr && a in Repr && n <= a.Length && Items == a[..n]
    }

    method Truncate(k: nat)
      requires Inv() && k <= n
      modifies Repr
      ensures Inv() && Items == old(Items)[..k]
    {
      n := k;
      // ? assert Items == a[..n];
      Items := Items[..k];             // ◀ R2
    }

    method SetFirst(v: int)
      requires Inv() && n > 0
      modifies Repr
      ensures Inv() && Items == old(Items)[0 := v]
    {
      a[0] := v;
      // ? assert Items[0] == a[0];
      Items := Items[0 := v];          // ◀ R2
    }
  }

  // R3 · `Repr := Repr + {c};` after `a := c;` with c fresh changes the CONTEXT, and
  // `ensures fresh(Repr - old(Repr))` changes the GOAL LIST. When a method replaces an owned array
  // by a new one, the new array must join Repr, or Inv()'s `a in Repr` fails. A caller knows only
  // the objects in Repr can change (`modifies Repr`); `fresh(Repr - old(Repr))` promises that
  // everything that JOINED Repr is new, so it is none of the caller's other objects. Adding an
  // object that already existed breaks that promise. Writing c's elements needs no `modifies`:
  // c is fresh.
  class R3_Slot {
    var a: array<int>
    ghost var Val: int
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
    {
      this in Repr && a in Repr && a.Length == 1 && Val == a[0]
    }

    method Move(stranger: array<int>)
      requires Inv()
      modifies Repr
      ensures Inv() && fresh(Repr - old(Repr)) && Val == old(Val)
    {
      var c := new int[1];
      c[0] := a[0];
      a := c;
      Repr := Repr + {c};              // ◀ R3
      // ? Repr := Repr + {stranger};
      // ? assert old(a) in Repr;
    }
  }

  // R4 · `forall i | 0 <= i < n { b[i] := e; }` (a forall statement) changes the CONTEXT: it does
  // every assignment at once, and afterwards the verifier knows `b[i] == e` for every i in the
  // range, and that the other elements of b kept their values. It needs no loop and no invariant.
  // The right-hand sides read the state from before the statement. Pointwise facts are enough
  // for sequence equalities: the verifier then proves `b[1..] == a[..]` by itself.
  method R4_shift(a: array<int>) returns (b: array<int>)
    ensures b.Length == a.Length + 1
    ensures forall k :: 0 <= k < a.Length ==> b[k + 1] == a[k]
  {
    b := new int[a.Length + 1];
    forall k | 0 <= k < a.Length { b[k + 1] := a[k]; }   // ◀ R4
    // ? assert b[1..] == a[..];
    // ? assert b[0] == 0;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R4 + R3 + R2: a row of numbers that grows at the FRONT. Its model is the whole array,
  // `Vals == buf[..]`, so adding an element needs a new, longer array every time.
  //   constructor: allocate, set the ghost fields (R1);
  //   Prepend: allocate a longer array, copy the old elements one slot to the right (R4), swap it
  //   in and add it to Repr (R3), then the ghost update (R2).
  class W1_Row {
    var buf: array<int>
    ghost var Vals: seq<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
    {
      this in Repr && buf in Repr && Vals == buf[..]
    }

    constructor ()
      ensures Inv() && fresh(Repr) && Vals == []
    {
      buf := new int[0];
      Vals := [];
      Repr := {this, buf};             // ◀ W1
    }

    method Prepend(x: int)
      requires Inv()
      modifies Repr
      ensures Inv() && fresh(Repr - old(Repr))
      ensures Vals == [x] + old(Vals)
    {
      var nb := new int[buf.Length + 1];
      nb[0] := x;
      forall i | 0 <= i < buf.Length { nb[i + 1] := buf[i]; }   // ◀ W1
      // ? assert nb[1..] == buf[..];
      buf := nb;
      Repr := Repr + {nb};             // ◀ W1
      Vals := [x] + Vals;              // ◀ W1
    }
  }
}
