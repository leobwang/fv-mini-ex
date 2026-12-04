// M049 | Iterator over a linked list | 12-18 min | dynamic frames, ghost const, iterator, Valid reads another Repr, client loop
// GOAL
//   Implement an iterator over a frozen singly linked list, then a client that sums a list with
//   it. LinkedStack (a chain of Node objects) is given in full and frozen; Push puts x in front.
//   Its ghost Contents (a seq<int>) is the list from the head, and its ghost Repr (the footprint)
//   holds the stack object and every node. The iterator does NOT own the list: it has no Repr of
//   its own, and its Valid() reads this, list and list.Repr. list is a ghost const (set once in
//   the constructor, never changed). Visited is what Next has returned so far and Remaining what
//   it will return, so Visited + Remaining == list.Contents. Sum(s) is the sum of the elements of
//   s, defined from the front: s[0] + Sum(s[1..]). SumAll's spec does not mention Iter, so a
//   direct walk over the nodes also verifies; the exercise is to drive the iterator (R4).
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each hole below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
ghost function Sum(s: seq<int>): int
{
  if |s| == 0 then 0 else s[0] + Sum(s[1..])
}

class Node {
  var val: int
  var next: Node?
  ghost var Contents: seq<int>
  ghost var Repr: set<object>

  ghost predicate Valid()
    reads this, Repr
    ensures Valid() ==> this in Repr
    decreases Repr
  {
    this in Repr &&
    (next == null ==> Contents == [val]) &&
    (next != null ==>
      next in Repr && next.Repr <= Repr && this !in next.Repr &&
      next.Valid() && Contents == [val] + next.Contents)
  }

  constructor (x: int, nxt: Node?)
    requires nxt == null || nxt.Valid()
    ensures Valid() && Contents == [x] + (if nxt == null then [] else nxt.Contents)
    ensures fresh(Repr - (if nxt == null then {} else nxt.Repr))
  {
    val := x;
    next := nxt;
    Contents := [x] + (if nxt == null then [] else nxt.Contents);
    Repr := {this} + (if nxt == null then {} else nxt.Repr);
  }
}

class LinkedStack {
  var head: Node?
  ghost var Contents: seq<int>
  ghost var Repr: set<object>

  ghost predicate Valid()
    reads this, Repr
    ensures Valid() ==> this in Repr
  {
    this in Repr &&
    (head == null ==> Contents == []) &&
    (head != null ==>
      head in Repr && head.Repr <= Repr && this !in head.Repr &&
      head.Valid() && Contents == head.Contents)
  }

  constructor ()
    ensures Valid() && fresh(Repr) && Contents == []
  {
    head := null;
    Contents := [];
    Repr := {this};
  }

  method Push(x: int)
    requires Valid()
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures Contents == [x] + old(Contents)
  {
    head := new Node(x, head);
    Contents := head.Contents;
    Repr := Repr + head.Repr;
  }
}
// END SPEC

/* SKELETON · Valid is frozen; the hole is constructor (Iter), which must establish it
  Read Valid first: the constructor and every method must leave all its conjuncts true.
  1. The ghost const: list is l. Assign it here, the one place it can be assigned.       R1
  2. The cursor starts at the list's first node: cur is l.head (null for an empty list).
  3. The ghost model: nothing visited yet (Visited is []) and everything remaining
     (Remaining is l.Contents).
  The other conjuncts need no step and no assert. this !in list.Repr: this is new and
  every object in l.Repr is older (R2). cur's chain holds Remaining: l.Valid() says the
  same of head (head in Repr, head.Repr <= Repr, head.Valid(), Contents ==
  head.Contents), and the verifier unfolds l.Valid() one level by itself (R3).
  Checkpoints. Without step 1: five errors. Four "a postcondition could not be proved on
  this return path": on list == l, on Valid's Visited + Remaining == list.Contents, and
  on two conjuncts inside list.Valid() (this in Repr and head == null ==> Contents == []);
  and "field 'list', which is subject to definite-assignment rules, might be uninitialized
  at this point in the constructor body". Without step 2: five "a postcondition could not
  be proved on this return path", all on Valid's cur conjuncts (cur has an arbitrary
  value): one on cur == null ==> Remaining == [], two on cur in list.Repr &&
  cur.Repr <= list.Repr, two inside cur.Valid(). Without either one of the step-3
  assignments: one, on Valid's Visited + Remaining == list.Contents. Without both: two,
  on that conjunct and on cur.Contents == Remaining.
*/

// BEGIN SPEC
class Iter {
  ghost const list: LinkedStack
  var cur: Node?
  ghost var Visited: seq<int>
  ghost var Remaining: seq<int>

  ghost predicate Valid()
    reads this, list, list.Repr
  {
    list.Valid() && this !in list.Repr &&
    Visited + Remaining == list.Contents &&
    (cur == null ==> Remaining == []) &&
    (cur != null ==>
      cur in list.Repr && cur.Repr <= list.Repr &&
      cur.Valid() && cur.Contents == Remaining)
  }

  constructor (l: LinkedStack)
    requires l.Valid()
    ensures Valid() && list == l && Visited == [] && Remaining == l.Contents
// END SPEC
  {
    list := l;
    cur := l.head;
    Visited := [];
    Remaining := l.Contents;
  }

/* SKELETON · HasNext
  HasNext is a query: no modifies clause, and it changes nothing.
  1. b says whether the cursor is at a node: compare cur with null. cur is a real field,
     so code may read it; Remaining is ghost, and b := Remaining != [] is rejected ("a
     ghost field is allowed only in specification contexts").
  Valid ties the two: cur == null gives Remaining == [], and cur != null gives
  cur.Contents == Remaining, which is never empty (cur.Valid() unfolded one level, R3).
  No assert needed.
  Checkpoint. An empty body: two errors, "a postcondition could not be proved on this
  return path" on b <==> Remaining != [], and "out-parameter 'b', which is subject to
  definite-assignment rules, might be uninitialized at this return point".
*/

// BEGIN SPEC
  method HasNext() returns (b: bool)
    requires Valid()
    ensures b <==> Remaining != []
// END SPEC
  {
    b := cur != null;
  }

/* SKELETON · Next
  Next modifies only this: it never writes the list.
  1. x is the value at the cursor, cur.val. cur != null follows from Remaining != [] and
     Valid's cur == null ==> Remaining == [].
  2. Move the cursor one node on: cur becomes cur.next. Read cur.val first.
  3. The ghost updates: x joins the end of Visited, and Remaining drops its first element.
  The rest needs no step and no assert:
    the list stays valid: Next writes only this, and Valid says this !in list.Repr, so
      list.Valid() and every node's Valid() keep their values by their reads clauses  R2
    the new cursor's chain facts: the old cursor's Valid() unfolded one level gives
      cur.next in cur.Repr, cur.next.Repr <= cur.Repr (so both lie in list.Repr),
      cur.next.Valid(), and cur.Contents == [cur.val] + cur.next.Contents             R3
    list itself is unchanged: it is a ghost const (never write old(list))             R1
  Checkpoints. Without step 2: one "a postcondition could not be proved on this return
  path", on Valid's cur.Contents == Remaining. Without either one of the step-3 updates:
  one, on Valid's Visited + Remaining == list.Contents. Without both: two, on Valid's
  cur == null ==> Remaining == [] and cur.Contents == Remaining. Steps 1 and 2 swapped:
  three errors, "target object might be null" at x := cur.val, and two "a postcondition
  could not be proved on this return path", on x == old(Remaining)[0] and on Valid's
  Visited + Remaining == list.Contents.
*/

// BEGIN SPEC
  method Next() returns (x: int)
    requires Valid() && Remaining != []
    modifies this
    ensures Valid()
    ensures x == old(Remaining)[0]
    ensures Visited == old(Visited) + [x]
    ensures Remaining == old(Remaining)[1..]
// END SPEC
  {
    x := cur.val;
    cur := cur.next;
    Visited := Visited + [x];
    Remaining := Remaining[1..];
  }
}

/* SKELETON · SumAll
  SumAll has no modifies clause: it may write only objects it makes, here the iterator.
  1. Make an iterator it over l with the constructor. It is new, so it.Next() may write it.
  2. s starts at 0. The loop guard is a bool local more := it.HasNext(): a method call
     cannot be a loop guard. The body ends by refreshing it, more := it.HasNext().        R4
  3. The body: x := it.Next(); then add x to s.
  4. The loop annotations, as in W2 but in terms of Remaining (W2's cursor counts with an
     index; Iter keeps the sequence of what is left):
       the iterator stays valid:            it.Valid()                                  R4
       more means something is left:        more <==> it.Remaining != []                 R4
       the total of what is left:           s + Sum(…) == Sum(l.Contents)                R5
         (Sum peels off the FRONT and Next takes from the front: talk about Remaining)
       termination:                         decreases on the length of what is left      R4
  Needs no invariant: it.list == l (a ghost const, R1), and l.Valid() and l.Contents (l's
  objects are older than SumAll, and the loop writes only objects made in SumAll).
  After the loop more is false, so it.Remaining == [] and Sum([]) == 0: the third
  invariant is the postcondition. No assert needed.
  Checkpoints. Without it.Valid(): five "a precondition for this call could not be
  proved" at it.Next(), each on a Valid conjunct that reads a field of it: Visited +
  Remaining == list.Contents, cur == null ==> Remaining == [], cur in list.Repr &&
  cur.Repr <= list.Repr (two), and cur.Valid(). list.Valid() is not among them. Without
  the more invariant: two errors, the precondition at it.Next() (on Remaining != []) and
  "a postcondition could not be proved on this return path". Without the sum invariant:
  that postcondition error alone. Without decreases: "cannot prove termination; try
  supplying a decreases clause for the loop" at while more. Without more :=
  it.HasNext() at the end of the body: "this invariant could not be proved to be
  maintained by the loop", on the more invariant. With s == Sum(it.Visited) for the sum
  invariant: two errors, that one "could not be proved to be maintained by the loop" and
  the postcondition.
*/

// BEGIN SPEC
method SumAll(l: LinkedStack) returns (s: int)
  requires l.Valid()
  ensures s == Sum(l.Contents)
// END SPEC
{
  var it := new Iter(l);
  s := 0;
  var more := it.HasNext();
  while more
    invariant it.Valid()
    invariant more <==> it.Remaining != []
    invariant s + Sum(it.Remaining) == Sum(l.Contents)
    decreases |it.Remaining|
  {
    var x := it.Next();
    s := s + x;
    more := it.HasNext();
  }
}

// BEGIN SPEC
method Client()
{
  var b := new LinkedStack();
  b.Push(2); b.Push(1);
  var it := new Iter(b);
  var x := it.Next();
  var s := new LinkedStack();
  s.Push(7);
  var t := SumAll(b);
  assert b.Valid() && b.Contents == [1, 2];
  assert s.Valid() && s.Contents == [7];
  assert it.Valid() && it.Visited == [1] && it.Remaining == [2];
  assert x == 1 && t == Sum([1, 2]) == 3;
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The constructor and Next are plain assignments: the frozen Valid says what each field must
    hold (R1, R3), and Next's frame comes for free from this !in list.Repr (R2). HasNext reads
    the real field cur, never the ghost Remaining. SumAll drives an iterator in a while loop over
    a bool refreshed by HasNext, like W2 (R4).
H2. Next: read cur.val before moving cur, then the two ghost updates. SumAll needs four loop
    annotations: it.Valid(), the meaning of more, the sum of what is LEFT (R5: Sum unfolds at the
    front, where Next takes from), and decreases |it.Remaining|.
H3. Constructor: list := l; cur := l.head; Visited := []; Remaining := l.Contents;
    SumAll:  invariant it.Valid()   invariant more <==> it.Remaining != []
             invariant s + Sum(it.Remaining) == Sum(l.Contents)   decreases |it.Remaining|
*/
