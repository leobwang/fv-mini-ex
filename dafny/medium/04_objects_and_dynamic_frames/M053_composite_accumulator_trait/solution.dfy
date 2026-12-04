// M053 | Composite accumulator through a trait | 15-20 min | trait, dynamic frames, Valid by dispatch, decreases Repr, disjoint footprints
// GOAL
//   An accumulator keeps a running total of the ints added to it. The trait Accumulator says what
//   every accumulator promises: a ghost Total (the sum of everything added so far), a ghost
//   footprint Repr (the object and every object it owns), an invariant Valid() that reads only
//   this and Repr, and Add(x), which raises Total by x and lets Repr grow only by new objects.
//   Leaf (frozen) keeps its total in one int field t. Implement Pair, an accumulator made of two
//   accumulators it owns, left and right: design its Valid() body, then write its constructor and
//   its Add. Pair promises, after every Add, that both children are valid and Total ==
//   left.Total + right.Total, so Add must raise the children's totals by x in sum: the simplest
//   way is to hand x on to one child, through the trait. A !! B means the sets A and B
//   have no element in common. `decreases Repr, 1` is Valid's termination measure: a call on a
//   child must have a strictly smaller Repr. The constructor takes ownership of l and r, so its
//   footprint is fresh except for theirs: fresh(Repr - l.Repr - r.Repr).
//
// GUIDE
//   Entries R1–R5 and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each hole below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
trait Accumulator {
  ghost var Total: int
  ghost var Repr: set<object>

  ghost predicate Valid()
    reads this, Repr
    decreases Repr, 1
    ensures Valid() ==> this in Repr

  method Add(x: int)
    requires Valid()
    modifies Repr
    decreases Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures Total == old(Total) + x
}

class Leaf extends Accumulator {
  var t: int

  ghost predicate Valid()
    reads this, Repr
    decreases Repr, 1
    ensures Valid() ==> this in Repr
  {
    this in Repr && Total == t
  }

  constructor ()
    ensures Valid() && fresh(Repr) && Total == 0
  {
    t := 0;
    Total := 0;
    Repr := {this};
  }

  method Add(x: int)
    requires Valid()
    modifies Repr
    decreases Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures Total == old(Total) + x
  {
    t := t + x;
    Total := Total + x;
  }
}
// END SPEC

/* SKELETON · Valid (Pair)
  Valid is the hole you design: the constructor must make it true, and Add both relies on it
  and must make it true again. Write one conjunct per line, joined by &&. Order matters: &&
  is read left to right, and a conjunct may read a child's fields, or call its Valid(), only
  after earlier conjuncts have put that child and its Repr inside this Repr.
  1. this in Repr (the trait's ensures needs it).
  2. For each child c, first left, then right: c in Repr, c.Repr <= Repr, this !in c.Repr.
     The first two let Valid read c.Repr and call c.Valid(), since Valid reads only this and
     Repr. The third keeps this Pair out of the child's footprint, for two reasons. It makes
     left.Repr strictly smaller than Repr (this is in one, not the other), which the call
     left.Valid() needs to terminate. And Add writes this Pair's own fields (Repr, Total)
     and calls left.Add(x): with this !in c.Repr, the first cannot change c.Valid(), and
     the second cannot write this Pair's fields.                                           R1
  3. The children own disjoint sets: left.Repr !! right.Repr. Add on one child then keeps
     the other child's Valid() and Total.                                                  R4
  4. Both children are valid: left.Valid() && right.Valid(). Each is a call through the
     trait, so it means whatever the child's class says.                                   R1
  5. The abstraction, the same promise as Add's last ensures: Total == left.Total +
     right.Total.
  Checkpoints, each measured with the other two holes filled from the solution.
  Without step 1: two errors. "decreases clause might not decrease" at the left.Valid()
  call (this may lie outside Repr, so this !in left.Repr no longer makes left.Repr
  smaller), and "a postcondition could not be proved on this return path" on Valid's own
  ensures Valid() ==> this in Repr.
  Calling left.Valid() first, before step 2's guards: two errors at that call,
  "insufficient reads clause to invoke function" and "decreases clause might not decrease".
  Without left.Repr <= Repr: three errors. "decreases clause might not decrease" at the
  left.Valid() call, and at left.Add(x) in Add, "call might violate context's modifies
  clause" and "decreases clause might not decrease".
  Without this !in left.Repr: six errors. "decreases clause might not decrease" at the
  left.Valid() call, and five "a postcondition could not be proved on this return path" in
  Add, on its ensures Valid() && fresh(Repr - old(Repr)): one each on this in Repr, on the
  left.Valid() && right.Valid() line and on fresh(Repr - old(Repr)), and two on the right
  child's guard line (left.Add(x) may now write this Pair's fields, Repr included).
  There is no termination error at left.Add(x): from the full Valid(), right lies in Repr
  (step 2) but not in left.Repr (right in right.Repr, by right.Valid(), and step 3), so
  left.Repr is still smaller than Repr there.
  Without this !in right.Repr: one postcondition error in Add, on the left.Valid() &&
  right.Valid() line. right.Valid() may read this Pair's fields, which Add writes.
  Without left.Repr !! right.Repr: four such postcondition errors in Add, two on the right
  child's guard line, one on the Valid() calls line, one on the Total line.
  Without right.Valid(): five such errors in Add, two on the right child's guard line, one
  each on left.Repr !! right.Repr and on the Total line, and one on Add's last ensures.
  Only right.Valid() gives right in right.Repr (by the trait's ensures), so without it the
  object right itself may lie in left.Repr, where left.Add(x) may write it.
  Without left.Valid(): one "a precondition for this call could not be proved", at
  left.Add(x). Without step 5: one postcondition error, on Add's last ensures.
*/

// BEGIN SPEC
class Pair extends Accumulator {
  const left: Accumulator
  const right: Accumulator

  ghost predicate Valid()
    reads this, Repr
    decreases Repr, 1
    ensures Valid() ==> this in Repr
// END SPEC
  {
    this in Repr &&
    left in Repr && left.Repr <= Repr && this !in left.Repr &&
    right in Repr && right.Repr <= Repr && this !in right.Repr &&
    left.Repr !! right.Repr &&
    left.Valid() && right.Valid() &&
    Total == left.Total + right.Total
  }

  /* SKELETON · constructor (Pair)
    The constructor takes ownership of two valid accumulators with disjoint footprints.
    1. Set left and right from the parameters (both are const: only a constructor sets
       them).
    2. The ghost Total: l.Total + r.Total.
    3. The footprint: this plus everything l and r own. Only this is new, so
       fresh(Repr - l.Repr - r.Repr) holds. this !in l.Repr holds too, with no assert:
       this is being allocated now, and l.Repr existed before.                              R3
    l.Valid() and r.Valid() still hold at the end: the constructor writes no object it was
    given. No assert needed.
    Checkpoints, each measured with the other two holes filled from the solution.
    Without step 3: five "a postcondition could not be proved on this return path" on
    ensures Valid() && fresh(Repr - l.Repr - r.Repr): four on Valid's conjuncts (this in
    Repr, twice the left child's guard line, once the right child's) and one on the fresh
    clause. Repr := {this}; instead: one, on the left child's guard line. Without step 2:
    one, on Valid's Total line. Without step 1: five errors. Three postcondition errors,
    two on the left child's guard line and one on ensures left == l && ..., and two
    "field 'left' (then 'right'), which is subject to definite-assignment rules, might be
    uninitialized at this point in the constructor body".
  */

// BEGIN SPEC
  constructor (l: Accumulator, r: Accumulator)
    requires l.Valid() && r.Valid() && l.Repr !! r.Repr
    ensures Valid() && fresh(Repr - l.Repr - r.Repr)
    ensures left == l && right == r && Total == l.Total + r.Total
// END SPEC
  // the constructor's body
  {
    left, right := l, r;
    Total := l.Total + r.Total;
    Repr := {this} + l.Repr + r.Repr;
  }

  /* SKELETON · Add (Pair)
    1. Hand x to one child, say left: left.Add(x). Its requires left.Valid() comes from
       Valid(). Its modifies clause left.Repr lies inside this Repr (Valid's
       left.Repr <= Repr), and its decreases left.Repr is smaller than this Add's Repr:
       Valid() makes left.Repr a proper subset of Repr (this, and right, are in Repr but
       not in left.Repr).                                                                   R2, R5
       After the call: the right child is untouched, because left.Repr !! right.Repr (R4);
       this Pair's own fields are untouched, because this !in old(left.Repr); and every
       object that joined left.Repr is new, so this !in left.Repr and
       left.Repr !! right.Repr hold again. No assert needed for any of these.
    2. Repr must again contain left.Repr, which may have grown: add it to Repr. Only new
       objects join, so fresh(Repr - old(Repr)) holds.                                      R2
    3. The ghost Total goes up by x.
    Checkpoints, each measured with the other two holes filled from the solution.
    Without step 2: one "a postcondition could not be proved on this return path", on
    Valid's left child guard line (left.Repr <= Repr). Without step 3, or without step 1:
    one, on Valid's Total line. Handing x to right instead, with step 2 still adding
    left.Repr: one, on the right child's guard line. Step 2 written as
    Repr := {this} + left.Repr + right.Repr also verifies.
  */

// BEGIN SPEC
  method Add(x: int)
    requires Valid()
    modifies Repr
    decreases Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures Total == old(Total) + x
    ensures left.Valid() && right.Valid() && Total == left.Total + right.Total
// END SPEC
  {
    left.Add(x);
    Repr := Repr + left.Repr;
    Total := Total + x;
  }
}

// BEGIN SPEC
method Client()
{
  var a := new Leaf();
  var c := new Leaf();
  var inner := new Pair(a, c);
  var d := new Leaf();
  var b := new Pair(inner, d);
  var s := new Leaf();
  var xs: seq<Accumulator> := [b as Accumulator, s as Accumulator];
  xs[0].Add(5);
  xs[1].Add(2);
  b.Add(3);
  s.Add(4);
  assert b.Valid() && b.Total == 8;
  assert s.Valid() && s.Total == 6;
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Pair is a two-child version of the guide's Wrap. Valid lists, for each child, the guards
    that put it inside Repr and the fact that makes its Repr smaller (R1), then the disjointness
    of the two children (R4), their Valid() calls (R1), and the sum.
H2. Constructor: set the fields, then Total and Repr := {this} + l.Repr + r.Repr (R3). Add:
    left.Add(x); then put left's grown footprint back into Repr (R2) and raise Total.
H3. Valid:
      this in Repr &&
      left in Repr && left.Repr <= Repr && this !in left.Repr &&
      right in Repr && right.Repr <= Repr && this !in right.Repr &&
      left.Repr !! right.Repr &&
      left.Valid() && right.Valid() &&
      Total == left.Total + right.Total
    Add: left.Add(x); Repr := Repr + left.Repr; Total := Total + x;
*/
