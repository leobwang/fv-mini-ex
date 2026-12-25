// M047 | Grow-and-shrink vector: amortized copy cost | 15-20 min | dynamic frames, ghost cost counter, two-state ensures, potential function, amortized bound
// GOAL
//   Implement a vector of ints on an array that doubles when full (Push) and halves when at most
//   a quarter full (Pop), and prove what it costs. Two ghost counters instrument it: ops counts
//   the calls to Push and Pop, copies counts the elements moved into a new array. The frozen
//   accounting ensures tie copies to real work: if data names a different array after the call,
//   copies grew by the number of elements moved; if not, copies is unchanged. The check does not
//   see any other move of elements: copying them to a scratch array and back inside a call costs
//   nothing here. Prove the amortized bound copies <= 2 * ops (at most 2 moves per call on average,
//   though one call may move every element) and the space bound data.Length <= 4 * |Contents| + 3.
//   You write CostInv(), the cost part of the frozen invariant Valid(). The space bound is kept by
//   every call as it stands, but the cost bound is not: CostInv needs a potential, a ghost quantity
//   that cheap calls build up and a resize spends. Contents (a seq<int>) is the abstract state and
//   Repr (a set<object>) the footprint, as in M044.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · CostInv
  Write this first: the constructor, Push and Pop must all keep it. Valid (just below) already
  has the representation facts; CostInv adds the cost facts, over size, data.Length (the
  capacity), copies and ops. |Contents| == size follows from Valid's Contents == data[..size]
  (equal sequences have equal lengths), so no assert is needed for it.
  1. Space: two implications, one for a nonempty vector (data.Length at most 4 * size) and one
     for an empty one (data.Length at most 3). With |Contents| == size they give the public
     bound data.Length <= 4 * |Contents| + 3, with no assert. This is one convenient form, not
     a forced one: the single conjunct data.Length <= 4 * size + 3 also verifies, since every
     call keeps the space bound by itself (each resize restores it). The checkpoints below
     use the two implications.
  2. Cost: copies <= 2 * ops alone holds in every reachable state but is not kept by one call:
     a Push that doubles moves size elements at once, and the verifier checks each call from
     ANY state that satisfies Valid, not only from reachable ones.                            R2
     Strengthen it to copies + Phi <= 2 * ops, where Phi >= 0 is a potential that every call
     keeps in step with its share 2 of 2 * ops: (elements the call moves) + (Phi after) <=
     (Phi before) + 2. So a call that does not resize raises Phi by at most 2, and a resize
     needs Phi before, plus the 2 the call itself pays, to cover its moves and Phi after
     (small, since a resize lands the vector near half full). Test a candidate Phi on whole
     calls, before to after: a Pop that shrinks from size 2 and capacity 4 starts at Phi 0
     with H3's Phi and moves 1, which the call's own 2 pays. Phi is a piecewise expression
     (if … then … else) in size and data.Length; dividing by the literal 2 is fine.            R3
     The public copies <= 2 * ops then follows, with no assert.
  Checkpoints, measured on the solution. CostInv as copies <= 2 * ops plus step 1 (no
  potential): two errors, "a postcondition could not be proved on this return path", one at
  Push and one at Pop, on CostInv's copies <= 2 * ops. Without step 1: two such errors, at
  Push and at Pop, on the ensures copies <= 2 * ops && data.Length <= 4 * |Contents| + 3 (its
  space half). CostInv as true (the stub): four such errors, two at Push and two at Pop, on
  that ensures line (one for each half).
*/

// BEGIN SPEC
class Vec {
  var data: array<int>
  var size: nat
  ghost var Contents: seq<int>
  ghost var copies: nat
  ghost var ops: nat
  ghost var Repr: set<object>

  ghost predicate CostInv()
    reads this, Repr
// END SPEC
  {
    copies + (if 2 * size >= data.Length then 2 * size - data.Length else data.Length / 2 - size)
      <= 2 * ops &&
    (size > 0 ==> data.Length <= 4 * size) &&
    (size == 0 ==> data.Length <= 3)
  }

/* SKELETON · Valid is frozen; the hole is constructor (Vec), which must establish it
  Read Valid first: the constructor and every method must leave all its conjuncts true,
  CostInv included.
  1. Allocate data with ONE slot. With copies == 0 and ops == 0, CostInv forces Phi of the
     starting state to be 0. With the usual potential (H3's), an empty vector has
     Phi == data.Length / 2, which is 0 only for one slot. Two slots would be a sound design
     for the real cost bound; only this choice of Phi rejects it.
  2. size := 0, Contents := [], copies := 0, ops := 0.
  3. The footprint: Repr holds this and data. Both are new, so fresh(Repr) holds.
  Checkpoints. Starting with two (or three) slots: one "a postcondition could not be proved
  on this return path", on CostInv's potential inequality (the line ending <= 2 * ops).
  Without step 3: three such errors (Valid's this in Repr and data in Repr, and fresh(Repr)).
*/

// BEGIN SPEC
  ghost predicate Valid()
    reads this, Repr
    ensures Valid() ==> this in Repr
  {
    this in Repr && data in Repr &&
    0 < data.Length && size <= data.Length &&
    Contents == data[..size] &&
    CostInv()
  }

  constructor ()
    ensures Valid() && fresh(Repr) && Contents == []
    ensures copies == 0 && ops == 0
// END SPEC
  {
    data := new int[1];
    size := 0;
    Contents := [];
    copies := 0;
    ops := 0;
    Repr := {this, data};
  }

/* SKELETON · Push
  1. Grow when full (size == data.Length), as in M044: allocate nd with TWICE data.Length
     slots, copy the size elements with one forall statement, point data at nd and add nd to
     Repr. In the same branch, the payment: copies goes up by size, the elements moved.      R1
     nd is fresh, so the verifier knows data != old(data) on this path and holds you to the
     first accounting clause; on the other path data == old(data) and copies must not move.
  2. Write x into slot size, size := size + 1, and the ghost updates: x joins the end of
     Contents, ops goes up by 1. The write is in range with no assert: either size was
     already below data.Length, or step 1 made data.Length == 2 * size > size.
  Checkpoints. Without the payment in step 1: one "a postcondition could not be proved on
  this return path", on data != old(data) ==> copies == old(copies) + |old(Contents)|.
  Growing by one slot (data.Length + 1) instead of doubling: one such error, on CostInv's
  potential inequality. Without ops := ops + 1: two such errors, on ops == old(ops) + 1 and
  on CostInv's potential inequality.
*/

// BEGIN SPEC
  method Push(x: int)
    requires Valid()
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures Contents == old(Contents) + [x]
    ensures ops == old(ops) + 1
    ensures data != old(data) ==> copies == old(copies) + |old(Contents)|
    ensures data == old(data) ==> copies == old(copies)
    ensures copies <= 2 * ops && data.Length <= 4 * |Contents| + 3
// END SPEC
  {
    if size == data.Length {
      var nd := new int[2 * data.Length];
      forall i | 0 <= i < size { nd[i] := data[i]; }
      data := nd;
      Repr := Repr + {nd};
      copies := copies + size;
    }
    data[size] := x;
    size := size + 1;
    Contents := Contents + [x];
    ops := ops + 1;
  }

/* SKELETON · Pop
  1. size := size - 1; x is the element in slot size; Contents keeps its first size elements;
     ops goes up by 1.
  2. Shrink when at most a quarter full, 4 * size <= data.Length with the NEW size, and only
     if data.Length >= 2 (halving one slot gives zero, and Valid needs 0 < data.Length).     R3
     Allocate nd with data.Length / 2 slots, copy the size elements with a forall statement,
     point data at nd, add nd to Repr, and pay size copies. The accounting ensures counts
     |Contents|, the size AFTER the pop, so pay after step 1.                                 R1
     The copy is in range with no assert: 4 * size <= data.Length gives
     size <= data.Length / 2 == nd.Length.
  Checkpoints. Without step 2: three "a postcondition could not be proved on this return
  path" errors: two on CostInv's space implications (size > 0 ==> … and size == 0 ==> …) and
  one on the ensures copies <= 2 * ops && data.Length <= 4 * |Contents| + 3. Shrinking without
  data.Length >= 2: one such error, on Valid's 0 < data.Length. Paying size + 1 (the size
  before the pop): one, on data != old(data) ==> copies == old(copies) + |Contents|.
  Shrinking at half full (2 * size <= data.Length): one, on CostInv's potential inequality;
  a Push right after such a shrink would double again (thrashing).
*/

// BEGIN SPEC
  method Pop() returns (x: int)
    requires Valid() && |Contents| > 0
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures x == old(Contents)[|old(Contents)| - 1]
    ensures Contents == old(Contents)[..|old(Contents)| - 1]
    ensures ops == old(ops) + 1
    ensures data != old(data) ==> copies == old(copies) + |Contents|
    ensures data == old(data) ==> copies == old(copies)
    ensures copies <= 2 * ops && data.Length <= 4 * |Contents| + 3
// END SPEC
  {
    size := size - 1;
    x := data[size];
    Contents := Contents[..size];
    ops := ops + 1;
    if 4 * size <= data.Length && data.Length >= 2 {
      var nd := new int[data.Length / 2];
      forall i | 0 <= i < size { nd[i] := data[i]; }
      data := nd;
      Repr := Repr + {nd};
      copies := copies + size;
    }
  }
}

// BEGIN SPEC
method Client()
{
  var b := new Vec();
  var s := new Vec();
  b.Push(1);
  s.Push(7);
  b.Push(2);
  b.Push(3);
  var x := b.Pop();
  s.Push(8);
  var y := s.Pop();
  assert x == 3 && y == 8;
  assert b.copies <= 2 * b.ops && s.copies <= 2 * s.ops;
  assert b.Valid() && b.Contents == [1, 2];
  assert s.Valid() && s.Contents == [7];
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Push and Pop are M044's Push and Pop plus a ghost payment in each resize branch (R1) and
    ops := ops + 1; Pop also shrinks. The real work is CostInv: the bound copies <= 2 * ops is
    not inductive (R2), so add a potential, as W1 adds the pending count p.
H2. Potential method: copies + Phi <= 2 * ops. Phi measures how far the vector is from half
    full: at least half full, Phi grows by 2 per Push and must reach data.Length when full (that
    pays the doubling's size == data.Length moves); below half full, Phi grows by 1 per Pop and,
    measured right after Pop's decrement, must reach size when a quarter full (the halving's
    size moves; the call's own 2 covers the step before). Each call needs only
    moved + Phi after <= Phi before + 2. Add the two space implications of SKELETON step 1.
H3. CostInv body:
      copies + (if 2 * size >= data.Length then 2 * size - data.Length else data.Length / 2 - size)
        <= 2 * ops &&
      (size > 0 ==> data.Length <= 4 * size) && (size == 0 ==> data.Length <= 3)
    Constructor: data := new int[1]; then size, Contents, copies, ops, Repr := {this, data}.
    Pop's shrink: if 4 * size <= data.Length && data.Length >= 2 { var nd := new int[data.Length / 2];
      forall i | 0 <= i < size { nd[i] := data[i]; } data := nd; Repr := Repr + {nd}; copies := copies + size; }
*/
