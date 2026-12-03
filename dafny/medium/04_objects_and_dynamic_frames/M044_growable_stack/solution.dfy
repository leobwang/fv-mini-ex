// M044 | Growable stack | 15-20 min | Valid, Repr, ghost Contents, dynamic frames
// GOAL
//   Implement a stack backed by an array that doubles when full. Clients see only the ghost
//   Contents; Valid() ties it to the array. Keep Valid() and Repr up to date in every method.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · Valid is frozen; the hole is constructor (Stack), which must establish it
  Read Valid first: the constructor and every method must leave all its conjuncts true.
  1. Allocate data with a positive length: Valid needs 0 < data.Length (doubling 0 gives 0).
  2. size := 0, and the ghost model is empty: Contents := [].                              R2
  3. The footprint: Repr holds this and data. Both are fresh, so fresh(Repr) holds.        R1
  Checkpoints. Without step 3: three "a postcondition could not be proved on this return
  path" errors (Valid's this in Repr and data in Repr, and fresh(Repr)). Without
  Contents := []: one, on Valid's Contents == data[..size].
*/

// BEGIN SPEC
class Stack {
  ghost var Contents: seq<int>
  ghost var Repr: set<object>
  var data: array<int>
  var size: nat

  ghost predicate Valid()
    reads this, Repr
    ensures Valid() ==> this in Repr
  {
    this in Repr && data in Repr &&
    0 < data.Length && size <= data.Length &&
    Contents == data[..size]
  }

  constructor ()
    ensures Valid() && fresh(Repr) && Contents == []
// END SPEC
  {
    data := new int[4];
    size := 0;
    Contents := [];
    Repr := {this, data};
  }

/* SKELETON · Push
  1. Grow when full (size == data.Length), as in W1:
       allocate nd with twice data.Length slots;
       copy data[..size] (slots 0 to size - 1) into nd with ONE forall statement;          R4
       point data at nd and add nd to Repr. nd is fresh, so fresh(Repr - old(Repr)) holds. R3
  2. Now size < data.Length: write x into slot size, then size := size + 1.
  3. The ghost update: x joins the end of Contents. The verifier then proves
     Contents == data[..size] by itself, from the pointwise facts.                         R2
  Checkpoints. Without step 1, or without data := nd in it: "index out of range" at the
  write data[size] := x. Without adding nd to Repr: one "a postcondition could not be proved
  on this return path", on Valid's data in Repr. Without the forall copy, or without step 3:
  the same error, on Valid's Contents == data[..size].
*/

// BEGIN SPEC
  method Push(x: int)
    requires Valid()
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures Contents == old(Contents) + [x]
// END SPEC
  {
    if size == data.Length {
      var nd := new int[2 * data.Length];
      forall i | 0 <= i < size { nd[i] := data[i]; }
      data := nd;
      Repr := Repr + {nd};
    }
    data[size] := x;
    size := size + 1;
    Contents := Contents + [x];
  }

/* SKELETON · Pop
  1. size := size - 1; then x is the element in slot size (the old last one).
  2. The ghost update: Contents keeps its first size elements.                              R2
  Pop allocates nothing and keeps Repr, so fresh(Repr - old(Repr)) holds (the difference is
  empty).
  Checkpoint. Without step 2: "a postcondition could not be proved on this return path", on
  Valid's Contents == data[..size].
*/

// BEGIN SPEC
  method Pop() returns (x: int)
    requires Valid() && |Contents| > 0
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures x == old(Contents)[|old(Contents)| - 1]
    ensures Contents == old(Contents)[..|old(Contents)| - 1]
// END SPEC
  {
    size := size - 1;
    x := data[size];
    Contents := Contents[..size];
  }
}

// BEGIN SPEC
method Client()
{
  var s := new Stack();
  s.Push(1); s.Push(2); s.Push(3); s.Push(4); s.Push(5);
  var x := s.Pop();
  assert x == 5 && s.Contents == [1, 2, 3, 4];
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The constructor sets all four fields, ghost ones included (R1, R2). Pop is three
    assignments (R2). Push has a "grow" branch shaped like W1's Prepend.
H2. In Push, when full: copy into a fresh array nd with a forall statement (R4), point data at nd
    and add nd to Repr (R3); then write, bump size, extend Contents (R2). The verifier proves
    Contents == data[..size] from the pointwise facts.
H3. if size == data.Length { var nd := new int[2 * data.Length];
      forall i | 0 <= i < size { nd[i] := data[i]; } data := nd; Repr := Repr + {nd}; }
*/
