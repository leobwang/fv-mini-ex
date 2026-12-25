// M052 | Shapes trait | 10-15 min | trait, extends, override specs, dynamic dispatch
// GOAL
//   Implement Square and Rect so they meet the Shape trait's contract. Client (frozen) must
//   then verify using only the trait's specification for the dispatched call. AnySize (frozen)
//   checks both Perimeter bodies for every size. The check does not see how Rect.Grow shares the
//   growth between w and h: it asks only that the perimeter grows by 4 * d.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · constructor (Square)
  The hole is Square's constructor body, at the end of the region below (after the trait).
  1. Give the field its start value from the parameter: the ensures is about side.           R1
  Checkpoint. Without the assignment: "a postcondition could not be proved on this return
  path" on ensures side == s (an unassigned field holds an arbitrary nat, not 0).
*/

// BEGIN SPEC
trait Shape {
  function Perimeter(): nat
    reads this

  method Grow(d: nat)
    modifies this
    ensures Perimeter() == old(Perimeter()) + 4 * d
}

class Square extends Shape {
  var side: nat

  constructor (s: nat)
    ensures side == s
// END SPEC
  // the constructor's body
  {
    side := s;
  }

  /* SKELETON · Perimeter (Square)
    1. Return the perimeter as an expression over the field side (reads this allows it).    R2
    Checkpoint, with the other bodies filled in: returning 0 (the stub) gives "a postcondition
    could not be proved on this return path" on Grow's ensures, and "assertion might not hold"
    on the Client's assert sq.Perimeter() == 12 and on AnySize's first assert.
  */

// BEGIN SPEC
  function Perimeter(): nat
    reads this
// END SPEC
  {
    4 * side
  }

  /* SKELETON · Grow (Square)
    The ensures is the trait's, restated (R3). Inside Square, Perimeter() unfolds to your
    body, so the ensures is a fact about side before and after (R2).
    1. Change side so that your Perimeter grows by exactly 4 * d.                           R2
    Checkpoint. An empty body: "a postcondition could not be proved on this return path" on
    the ensures.
  */

// BEGIN SPEC
  method Grow(d: nat)
    modifies this
    ensures Perimeter() == old(Perimeter()) + 4 * d
// END SPEC
  {
    side := side + d;
  }
}

/* SKELETON · constructor (Rect)
  1. Set both fields from the parameters, in one simultaneous assignment or two.             R1
  Checkpoint. Without it: two "a postcondition could not be proved on this return path"
  errors, one on each conjunct of ensures w == w0 && h == h0.
*/

// BEGIN SPEC
class Rect extends Shape {
  var w: nat
  var h: nat

  constructor (w0: nat, h0: nat)
    ensures w == w0 && h == h0
// END SPEC
  // the constructor's body
  {
    w, h := w0, h0;
  }

  /* SKELETON · Perimeter (Rect)
    1. Return the perimeter as an expression over w and h.                                  R2
    Checkpoint, with the other bodies filled in: returning w + h (half the perimeter) gives
    "a postcondition could not be proved on this return path" on Grow's ensures, and
    "assertion might not hold" on the Client's assert r.Perimeter() == 18 and on AnySize's
    second assert.
  */

// BEGIN SPEC
  function Perimeter(): nat
    reads this
// END SPEC
  {
    2 * (w + h)
  }

  /* SKELETON · Grow (Rect)
    1. Change w and h so that your Perimeter grows by exactly 4 * d; how the 4 * d is
       shared between w and h is H3.                                                       R2, W1
    The frozen Client then calls Grow through the seq<Shape>: it uses only the trait's
    ensures (R4, W2), and sq keeps its perimeter because Grow modifies only this (R5).
    Checkpoint. Growing only w by d: "a postcondition could not be proved on this return
    path" on the ensures.
  */

// BEGIN SPEC
  method Grow(d: nat)
    modifies this
    ensures Perimeter() == old(Perimeter()) + 4 * d
// END SPEC
  {
    w, h := w + d, h + d;
  }
}

// BEGIN SPEC
method Client()
{
  var sq := new Square(3);
  var r := new Rect(2, 5);
  var shapes: seq<Shape> := [sq as Shape, r as Shape];
  shapes[1].Grow(1);
  assert r.Perimeter() == 18;
  assert sq.Perimeter() == 12;
}

// The perimeters of a square and a rectangle of any size: the sum of the four sides.
method AnySize(s: nat, w: nat, h: nat)
{
  var sq := new Square(s);
  var r := new Rect(w, h);
  assert sq.Perimeter() == s + s + s + s;
  assert r.Perimeter() == w + h + w + h;
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every body is one line: the constructors assign the fields (R1), Perimeter is written from
    the fields (R2), and Grow changes the fields so the restated ensures holds (R2, R3).
H2. Square: Perimeter is 4 * side, and Grow adds d to side. Rect: Perimeter is 2 * (w + h), and
    Grow must add 4 * d to it in total: grow both w and h by d (as W1's Tick moves its field to
    match its Reading).
H3. Rect.Grow: w, h := w + d, h + d;   (2 * ((w + d) + (h + d)) == 2 * (w + h) + 4 * d)
*/
