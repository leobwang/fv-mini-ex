// M046 | Array-backed set with autocontracts | 12-18 min | autocontracts, learner-designed Valid, set comprehension, dynamic frames
// GOAL
//   Implement a set of ints stored in the array data: slots 0 to size - 1 hold the elements
//   (duplicates allowed), and no other field may hold them. The members' contracts talk only
//   about the ghost field Contents (the abstract state, a set<int>). The class carries
//   {:autocontracts}: Dafny writes M044's dynamic-frames boilerplate for you (the ghost footprint
//   Repr, Valid()'s reads clause, and the requires/modifies/ensures about Valid() and Repr on
//   every member). You write the BODY of Valid(), the invariant that ties Contents to data and
//   size, then the constructor, Contains (a linear scan) and Add (which grows data when it is
//   full). Two frozen checks: the lemma StoredInData, whose empty body must verify from your
//   Valid() alone (so Valid() must say the elements are in data), and a Client that adds n
//   elements for an arbitrary n (so no fixed capacity works). A set comprehension
//   (set i | 0 <= i < n :: a[i]) is the set of the values a[0], ..., a[n-1].
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · Valid (you write its body; autocontracts writes the rest)
  Autocontracts adds `reads this, Repr` and `ensures Valid() ==> this in Repr` to Valid, and
  puts the conjuncts this in Repr, null !in Repr and data in Repr in front of your body.    R1
  Do not write them yourself (you may; they change nothing). Your body says what the fields mean:
  1. The used part fits in the array: size <= data.Length. It comes first, because the next
     conjunct reads data[i] for every i < size, and that read is checked against it.       R3
  2. The model: Contents is the set of the values in slots 0 to size - 1, as a set
     comprehension in parentheses (set i | … :: data[i]).                                    R3
  The frozen lemma StoredInData then holds with no step: it restates these two conjuncts
  (membership in the comprehension is "some slot below size holds y").
  Checkpoints (measured with the solution's other bodies). Without step 1: five errors. Four
  are "index out of range": in Valid at data[i]; in Contains, on the scan invariant and at
  data[i] in the loop; and in Add at data[size] := x. The fifth is "a postcondition could not
  be proved on this return path" at StoredInData's body, on ensures t.size <= t.data.Length.
  With the stub's body true: six errors: those three "index out of range" in Contains and Add;
  "a postcondition could not be proved on this return path" at Contains's return false
  (Contains cannot answer without the model); and the same message twice at StoredInData's
  body, once on each of its ensures.
*/

// BEGIN SPEC
class {:autocontracts} IntSet {
  ghost var Contents: set<int>
  var data: array<int>
  var size: nat

  ghost predicate Valid()
// END SPEC
  {
    size <= data.Length &&
    Contents == (set i | 0 <= i < size :: data[i])
  }

/* SKELETON · ? (the constructor of IntSet: it has no name); it must establish your Valid
  Autocontracts adds `ensures Valid() && fresh(Repr)` and, at the end of the body, a `new;`
  line and Repr := {this, data}. Every assignment you write comes before that `new;`, so the
  body may assign fields of this but never read them.                                       R1
  1. Allocate data with any length. No initializer is needed: no slot is in use yet.
  2. size := 0, and the ghost model is empty: Contents := {}. The comprehension over no slots
     is {}, with no step.
  Checkpoints. Without Contents := {}: one "a postcondition could not be proved on this return
  path", reported at constructor (), on Valid's Contents line. Without size := 0: two such
  errors, on Valid's size <= data.Length and on its Contents line. Writing
  Contents := (set i | 0 <= i < size :: data[i]) instead: rejected before verification, twice,
  "in the first division of the constructor body (before 'new;'), 'this' can only be used to
  assign to its fields" (it reads size and data).
*/

// BEGIN SPEC
  constructor ()
    ensures Contents == {}
// END SPEC
  {
    data := new int[4];
    size := 0;
    Contents := {};
  }

/* SKELETON · Contains
  Contains assigns only locals and its out-parameter, so autocontracts treats it as a query: it
  adds only `requires Valid()` (no modifies, no ensures about Repr).                         R1
  1. An index i from 0 and a loop while i < size.                                            R5
  2. Two invariants: i <= size, and no slot scanned so far (a forall over k below i) holds x.
                                                                                             R5
     Every read data[k] is in range: k < i <= size, and Valid gives size <= data.Length.
  3. In the body: if data[i] == x, return true. x in Contents then holds with no step: the
     term data[i] is the witness the comprehension needs.                                    R3
  4. After the loop, return false: the invariant at i == size says no used slot holds x, so
     x !in Contents, with no step.
  Checkpoints. Without the second invariant: one "a postcondition could not be proved on this
  return path" at return false, on ensures b <==> x in Contents. Without i <= size: one
  "index out of range", on the second invariant.
*/

// BEGIN SPEC
  method Contains(x: int) returns (b: bool)
    ensures b <==> x in Contents
// END SPEC
  {
    var i := 0;
    while i < size
      invariant i <= size
      invariant forall k :: 0 <= k < i ==> data[k] != x
    {
      if data[i] == x { return true; }
      i := i + 1;
    }
    return false;
  }

/* SKELETON · Add
  Autocontracts gives Add `requires Valid()`, `modifies Repr` and
  `ensures Valid() && fresh(Repr - old(Repr))`, and adds data to Repr at the END of the body. R1, R2
  Until that end, Valid() is false from the swap data := nd, the write data[size] := x or the
  size update on, so a call that requires it must come before all three.                   R2
  0. (Optional) Skip a duplicate: call Contains(x) as the first line and return if it says
     true. Not needed: the set ignores duplicates.
  1. Grow when full (size == data.Length), as M044's Push: allocate nd with
     2 * data.Length + 1 slots (data may have length 0), copy slots 0 to size - 1 with ONE
     forall statement, then data := nd. Do not add nd to Repr: autocontracts does.           R2
  2. Now size < data.Length, with no assert: if data was not full, from Valid's
     size <= data.Length; if it grew, nd has more than size slots. Write x into slot size.
  3. The bridge: one assert, a forall over the used slots 0 to size - 1, saying each slot of
     data now holds the value it held at method entry (old).                                 R4
     Valid's comprehension is about the cells of data in the current heap; this assert is what
     lets the verifier compare it with the old one. After a grow, data is nd and old(data[i])
     reads the old array: the forall copy gave nd[k] == old array's slot k.
  4. size := size + 1, then the ghost update Contents := Contents + {x}.                     R1
  Checkpoints. Without step 3: one "a postcondition could not be proved on this return path",
  reported at method Add(x: int) (a generated ensures), on Valid's Contents line. Without the
  ghost update, or without size := size + 1: the same error. (Contents == old(Contents) + {x}
  is not reported: the failed Valid() is assumed afterwards, and it implies it.) Without step 1,
  or without data := nd in it: one "index out of range" at data[size] := x. Without the forall
  copy: one "assertion might not hold" on the step-3 assert. Calling Contains(x) right after
  data := nd: one "a precondition for this call could not be proved", related location
  ghost predicate Valid(). Calling it right after data[size] := x: two such errors, related
  locations ghost predicate Valid() and Valid's Contents line. Before data := nd (even inside
  the grow branch, after the forall copy) the call verifies: allocating and filling nd changes
  nothing Valid() reads.
*/

// BEGIN SPEC
  method Add(x: int)
    ensures Contents == old(Contents) + {x}
// END SPEC
  {
    if size == data.Length {
      var nd := new int[2 * data.Length + 1];
      forall k | 0 <= k < size { nd[k] := data[k]; }
      data := nd;   // WHY: no Repr update here; autocontracts adds data to Repr at the end
    }
    data[size] := x;
    // WHY: Valid's comprehension is read at data[i] in the current heap; this links it to old
    assert forall i :: 0 <= i < size ==> data[i] == old(data[i]);
    size := size + 1;
    Contents := Contents + {x};
  }
}

// BEGIN SPEC
lemma StoredInData(t: IntSet)
  requires t.Valid()
  ensures t.size <= t.data.Length
  ensures forall y :: y in t.Contents <==> exists i :: 0 <= i < t.size && t.data[i] == y
{
}

method Client(n: nat)
{
  var b := new IntSet();
  var s := new IntSet();
  b.Add(3);
  s.Add(4);
  b.Add(3);
  b.Add(5);
  var x := b.Contains(3);
  var y := b.Contains(4);
  var z := s.Contains(4);
  assert x && !y && z;
  assert b.Valid() && b.Contents == {3, 5};
  assert s.Valid() && s.Contents == {4};
  var i := 0;
  while i < n
    invariant i <= n
    invariant s.Valid() && fresh(s.Repr)
    invariant forall v :: v in s.Contents <==> v == 4 || 0 <= v < i
  {
    s.Add(i);
    i := i + 1;
  }
  assert s.Valid() && forall v :: v in s.Contents <==> v == 4 || 0 <= v < n;
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Valid's body has two conjuncts: a bound, then the model as a comprehension (R3). The
    constructor sets the three fields. Contains is a scan with one real invariant (R5). Add is
    M044's grow branch, a write, the R4 bridge, and two updates; never touch Repr (R1, R2).
H2. Valid: size <= data.Length && Contents == (set i | 0 <= i < size :: data[i]).
    Contains: while i < size with invariants i <= size and "no scanned slot holds x"; return
    true on a hit, false after the loop. Add: grow if full, data[size] := x, the R4 assert,
    size := size + 1, Contents := Contents + {x}.
H3. Constructor: data := new int[4]; size := 0; Contents := {};
    Contains: the second invariant is  invariant forall k :: 0 <= k < i ==> data[k] != x
    Add:  if size == data.Length { var nd := new int[2 * data.Length + 1];
            forall k | 0 <= k < size { nd[k] := data[k]; }  data := nd; }
          data[size] := x;
          assert forall i :: 0 <= i < size ==> data[i] == old(data[i]);
          size := size + 1;  Contents := Contents + {x};
*/
