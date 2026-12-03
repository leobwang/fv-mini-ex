// E065 | A cell object | 1-2 min | class, field, constructor, new, modifies this, old
// GOAL
//   Cell is a class: each Cell object holds one integer field val that can change. Write the body
//   of the constructor (a new Cell holds v) and of the method Add (it adds x to val; old(val) is
//   val's value when the call started). The frozen TestCell makes a Cell, calls Add, and checks it.
//
// GUIDE
//   Entries R1–R2 (the construct) and W1–W2 (it seen from a caller): experiments (toggle a step,
//   see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The class below has a SKELETON before each hole: the order in which those entries are used.

/* SKELETON · constructor
  1. Assign the field: val := …; (in a constructor, val means this.val, the new object's field).
     Its ensures is about that field. (The body's opening brace is inside the frozen region:
     write the line between END SPEC and the closing brace.)                                 R1
  Checkpoints. An empty body: "a postcondition could not be proved on this return path", on
  ensures val == v (a field never assigned has no known value). Reading val in the body
  (val := val + v;, even after val := v;) is a resolution error: "in the first division of the
  constructor body (before 'new;'), 'this' can only be used to assign to its fields"; so is
  calling Add(v) there.
*/

// BEGIN SPEC
class Cell {
  var val: int

  constructor (v: int)
    ensures val == v
  {
// END SPEC
    val := v;
  }

/* SKELETON · Add
  1. Assign the field from its current value: val := … val …; modifies this (frozen) is what
     allows the write. At the end, old(val) is still the value at the call's start.         R2
  TestCell (frozen) is the caller's side, as in W2: new Cell(3) gives c.val == 3 (R1), and Add's
  ensures then gives c.val == 7.
  Checkpoints. An empty body: "a postcondition could not be proved on this return path", on
  ensures val == old(val) + x. val := x; gives the same error.
*/

// BEGIN SPEC
  method Add(x: int)
    modifies this
    ensures val == old(val) + x
// END SPEC
  {
    val := val + x;
  }
}

// BEGIN SPEC
method TestCell()
{
  var c := new Cell(3);
  c.Add(4);
  assert c.val == 7;
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each body is one assignment to the field val (R1 for the constructor, R2 for Add).
H2. The constructor makes val equal to its argument (R1: reading := start). Add makes val its
    own old value plus x; on the right-hand side, val is still the old value (R2: Double).
H3. constructor: val := v;   Add: val := val + x;
*/
