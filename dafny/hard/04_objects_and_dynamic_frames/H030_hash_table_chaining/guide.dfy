/* Guide for H030 (Hash table with chaining refines a map).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/04_objects_and_dynamic_frames/H030_hash_table_chaining/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H030` runs every experiment and prints what it says.
    tools/check-file takes only the repo's own problem, solution and guide files. To verify a
    scratch copy elsewhere, call Dafny directly from the repo root:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (cards sorted into rows by
id, a list of every value in some rows, a shelf that doubles its array; no map, no rehash).
Assumed: Dafny basics (classes, constructors, methods, `requires`/`ensures`, `modifies`, `old`,
`fresh`, `while` and `for` loops, sequences and slices) and M044/M045's dynamic-frames shape (a
ghost footprint `Repr`, an invariant that reads `this, Repr`, ghost updates,
`fresh(Repr - old(Repr))`).
*/
module H030Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A ROW array is an array<seq<T>>: every cell holds a whole sequence (a value, like an int:
  // writing one cell replaces its sequence). A Card has a number id and a flag up (c.id and
  // c.up read them). Unique(s) says no two cards of s have the same id. The classes (Box, Shelf)
  // appear in R7, R8 and W3; each entry has its own copy.
  datatype Card = Card(id: int, up: bool)

  ghost predicate Unique(s: seq<Card>)
  {
    forall i, j :: 0 <= i < j < |s| ==> s[i].id != s[j].id
  }

  // ==== Part R ===============================================================================

  // R1 · `new seq<int>[n](_ => [])` changes the CONTEXT: every cell of the new array is known
  // to be the empty sequence. Without the initializer the cells hold some sequence the verifier
  // knows nothing about. (An initializer `(_ => e)` ignores its index: every cell is e.)
  method R1_rows(n: nat) returns (a: array<seq<int>>)
    requires n > 0
    ensures fresh(a) && a.Length == n
  {
    a := new seq<int>[n](_ => []);
    // ? assert a[0] == [];
    // ? assert forall h :: 0 <= h < a.Length ==> |a[h]| == 0;
    // ? var c := new seq<int>[n]; assert c[0] == [];
  }

  // R2 · a ghost map `m: map<int, int>` with `m[k := v]` and `m - {k}` changes the CONTEXT: the
  // verifier knows, key by key, what is in the result. `m[k := v]` has key k with value v, and
  // every other key keeps its membership and value; `m - {k}` lacks k and keeps the rest. Two
  // maps are equal when they have the same keys and values (it compares them key by key, so
  // map literals need no step). `map[]` is the empty map. These are the ghost updates of the
  // exercise's abstract state.
  method R2_map(m: map<int, int>, k: int, v: int)
  {
    var m1 := m[k := v];
    // ? assert k in m1 && m1[k] == v;
    // ? assert forall j :: j in m && j != k ==> j in m1 && m1[j] == m[j];
    var m2 := m1 - {k};
    // ? assert k !in m2 && m2 == m - {k};
    // ? assert map[][1 := 5][2 := 6] - {1} == map[2 := 6];
    // ? assert m2 == m;
  }

  // R3 · the home cell a[Slot(x, a.Length)] needs `requires a.Length > 0`: it changes the
  // CONTEXT, and with it known, Slot's own precondition holds and its result is an index.
  // Slot(x, n) is x % n; Dafny's % is Euclidean (the remainder is never negative), so for
  // n > 0 it is in 0 .. n - 1 even for a negative x. Slot needs n > 0 (no % by zero).
  function Slot(x: int, n: int): int
    requires n > 0
  {
    x % n
  }

  method R3_home(a: array<seq<int>>, x: int) returns (row: seq<int>)
    requires a.Length > 0   // ◀ R3
  {
    var h := Slot(x, a.Length);
    // ? assert 0 <= h < a.Length;
    // ? assert Slot(-7, 3) == 2;
    // ? assert h <= x;
    row := a[h];
  }

  // R4 · a search loop `while i < |s| && s[i] >= 0` changes the CONTEXT after the loop: the
  // guard is false, so either i == |s| or s[i] < 0 (when i < |s|, the second conjunct was
  // evaluated and failed). The invariant "nothing scanned so far matches" is what gives the
  // i == |s| case its meaning: no element of s matches. At i == |s| the scanned part is all of s.
  method R4_first_negative(s: seq<int>) returns (i: nat)
    ensures i <= |s|
    ensures i < |s| ==> s[i] < 0
    ensures i == |s| ==> forall y :: y in s ==> y >= 0
  {
    i := 0;
    while i < |s| && s[i] >= 0
      invariant i <= |s|
      invariant forall j :: 0 <= j < i ==> s[j] >= 0   // ◀ R4
    {
      i := i + 1;
    }
    // ? assert i < |s| ==> s[i] < 0;
  }

  // R5 · writing one cell, `a[h] := a[h] + [x]`, changes the CONTEXT: cell h is the old
  // sequence plus x at the end, and every other cell keeps its sequence. So a fact about EVERY
  // cell ("each value in row h has remainder h") survives the write with no step: the other
  // rows are unchanged, and in row h the old values keep it and x has it. The probes show
  // what is known after the write.
  method R5_add(a: array<seq<int>>, x: int)
    requires a.Length > 0
    requires forall h, y :: 0 <= h < a.Length && y in a[h] ==> y % a.Length == h
    modifies a
    ensures forall h, y :: 0 <= h < a.Length && y in a[h] ==> y % a.Length == h
  {
    var h := x % a.Length;
    a[h] := a[h] + [x];
    // ? assert a[h] == old(a[h]) + [x];
    // ? assert forall g :: 0 <= g < a.Length && g != h ==> a[g] == old(a[g]);
    // ? assert a[..] == old(a[..]);
  }

  // R6 · a membership `ensures` on a recursive function changes the CONTEXT of its own body: at
  // the recursive call R6_Up(s[1..]) the verifier knows every ensures of the shorter call (an
  // induction it does by itself). The second ensures, "no repeated id in, none out", needs the
  // first: [s[0]] + R6_Up(s[1..]) repeats no id only if no card of R6_Up(s[1..]) has s[0]'s id,
  // and that follows from "every card of R6_Up(s[1..]) is a card of s[1..]" plus Unique(s).
  function R6_Up(s: seq<Card>): seq<Card>
    ensures forall c :: c in R6_Up(s) <==> c in s && c.up   // ◀ R6
    ensures Unique(s) ==> Unique(R6_Up(s))
  {
    if |s| == 0 then []
    else if s[0].up then [s[0]] + R6_Up(s[1..])
    else R6_Up(s[1..])
  }

  // R7 · `modifies c` on a loop changes the GOAL LIST and the CONTEXT: the loop may write only
  // c, so at the loop head the verifier still knows every field of this and every other object.
  // Without the clause a loop in a method with `modifies this` may write anything the method may
  // write, and at the loop head Dafny forgets all of it: here this.w, which the ensures needs.
  // c may be listed although the method's own modifies clause does not name it: it is fresh.
  class R7_Box {
    var w: int

    method Fill(n: nat) returns (c: array<int>)
      modifies this
      ensures fresh(c) && c.Length == n && w == old(w)
    {
      c := new int[n];
      for i := 0 to n
        modifies c   // ◀ R7
      {
        // ? assert w == old(w);
        c[i] := w;
      }
    }
  }

  // R8 · `Repr := Repr + {c}` after `cell := c` changes the GOAL LIST: the invariant asks for
  // cell in Repr, and the new array is not in Repr until you add it. Because c is fresh,
  // fresh(Repr - old(Repr)) still holds (the only object that joined is new). The old array
  // may stay in Repr: an unused object in the footprint is harmless.
  class R8_Box {
    var cell: array<int>
    ghost var Val: int
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
    {
      this in Repr && cell in Repr && cell.Length == 1 && cell[0] == Val
    }

    constructor ()
      ensures Inv() && fresh(Repr) && Val == 0
    {
      cell := new int[1](_ => 0);
      Val := 0;
      Repr := {this, cell};
    }

    method Renew()
      requires Inv()
      modifies Repr
      ensures Inv() && fresh(Repr - old(Repr)) && Val == old(Val)
    {
      var v := cell[0];
      var c := new int[1](_ => v);
      cell := c;
      Repr := Repr + {c};   // ◀ R8
      // ? assert fresh(Repr - old(Repr));
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3 + R5: sort the cards of s into n rows by id % n, one pass. The invariants are
  // the two halves of "the rows describe s[..i]":
  //   soundness: every card in row h has h == c.id % n and comes from the scanned part;
  //   completeness: every scanned card is in its row.
  // The loop writes only a, which is fresh, so it needs no modifies clause of its own.
  method W1_spread(s: seq<Card>, n: nat) returns (a: array<seq<Card>>)
    requires n > 0
    ensures fresh(a) && a.Length == n
    ensures forall h, c :: 0 <= h < n && c in a[h] ==> c.id % n == h && c in s
    ensures forall c :: c in s ==> c in a[c.id % n]
  {
    a := new seq<Card>[n](_ => []);
    for i := 0 to |s|
      invariant forall h, c :: 0 <= h < n && c in a[h] ==> c.id % n == h && c in s[..i]   // ◀ W1
      invariant forall c :: c in s[..i] ==> c in a[c.id % n]                              // ◀ W1
    {
      a[s[i].id % n] := a[s[i].id % n] + [s[i]];
    }
  }

  // W2 · nested loops: collect every value of the rows of a into out. The processed part is
  // "the rows before i" (outer loop) and "the rows before i, plus row i up to j" (inner loop).
  // The inner loop needs the outer fact again (it is about out, which the inner loop changes;
  // here with r for g), and its own fact about the prefix row[..j]. At j == |row| the prefix
  // is the whole row, which gives the outer fact at i + 1.
  method W2_collect(a: array<seq<int>>) returns (out: seq<int>)
    ensures forall g, y :: 0 <= g < a.Length && y in a[g] ==> y in out
  {
    out := [];
    for i := 0 to a.Length
      invariant forall g, y :: 0 <= g < i && y in a[g] ==> y in out   // ◀ W2
    {
      var row := a[i];
      for j := 0 to |row|
        invariant forall r, y :: 0 <= r < i && y in a[r] ==> y in out   // ◀ W2
        invariant forall y :: y in row[..j] ==> y in out                // ◀ W2
      {
        out := out + [row[j]];
      }
    }
  }

  // W3 · R7 + R8 on a class: a shelf of ints doubles its array. The new array is fresh, a loop
  // that may write only it copies the old slots (R7), and then it replaces the old array and
  // joins the footprint (R8). Vals is the shelf's ghost model, its slots in order.
  class W3_Shelf {
    var slots: array<int>
    ghost var Vals: seq<int>
    ghost var Repr: set<object>

    ghost predicate Inv()
      reads this, Repr
    {
      this in Repr && slots in Repr && Vals == slots[..]
    }

    constructor ()
      ensures Inv() && fresh(Repr) && Vals == [0]
    {
      slots := new int[1](_ => 0);
      Vals := [0];
      Repr := {this, slots};
    }

    method Double()
      requires Inv()
      modifies Repr
      ensures Inv() && fresh(Repr - old(Repr))
      ensures Vals == old(Vals) + seq(|old(Vals)|, _ => 0)
    {
      var n := slots.Length;
      var c := new int[2 * n](_ => 0);
      for i := 0 to n
        modifies c                                                   // ◀ W3
        invariant forall k :: 0 <= k < i ==> c[k] == slots[k]         // ◀ W3
        invariant forall k :: i <= k < 2 * n ==> c[k] == 0
      {
        c[i] := slots[i];
      }
      slots := c;
      Vals := c[..];
      Repr := Repr + {c};                                            // ◀ W3
    }
  }
}
