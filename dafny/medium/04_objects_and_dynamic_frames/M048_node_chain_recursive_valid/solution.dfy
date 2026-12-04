// M048 | Linked nodes with a recursive Valid | 12-18 min | nullable class types, recursive Valid, decreases Repr, recursive method, ghost footprint update
// GOAL
//   Implement a singly linked chain of Node objects, and a stack LinkedStack on top of it. Node?
//   is the nullable type: a Node, or null. A node's ghost Contents (its abstract state, a
//   seq<int>) is the values from that node to the end of the chain; its ghost Repr (its footprint,
//   a set<object>) holds the node and every node after it. Valid() is the class invariant and is
//   recursive: it calls next.Valid(), and `decreases Repr` says each call is on a strictly smaller
//   footprint. Implement the Node constructor (a new node in front of the chain nxt, or alone when
//   nxt is null), Append(x) (x joins the end, by a recursive call), and LinkedStack's
//   constructor, Push(x) (x joins the front) and Pop() (removes and returns the front value).
//   A LinkedStack's head is its front node, or null when it is empty; its ghost Contents is the
//   stack, front first (head's Contents, or [] when empty), and its ghost Repr holds the stack
//   object and the whole footprint of its chain.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · Valid is frozen; the hole is constructor (Node), which must establish it
  Read Valid first: it has one case for the last node (next == null) and one for a node with a
  successor. The constructor and every method must leave the right case true.         R2
  1. The concrete fields: val is x, next is nxt.
  2. Split on nxt == null and set both ghost fields in each case:                       R1
       alone:            Contents is [x], Repr is {this};
       in front of nxt:  Contents is [x] followed by nxt.Contents, Repr is this plus
                         nxt's whole footprint.                                        R3
     A constructor body may contain a line `new;`, which divides it in two: before it the
     fields of this are being set up, after it this is a finished object. This body has no
     `new;`, so all of it is the first part, where this may only be used to assign its
     fields: test nxt == null (not next == null) and read nxt.Contents and nxt.Repr (not
     next's). Valid's other conjuncts follow with no assert: next.Valid() is the
     requires, and this !in next.Repr holds because this is new and nxt.Repr is not.
  Checkpoints. Repr := {this} in the second case: one "a postcondition could not be proved
  on this return path", on Valid's next in Repr. No Repr assignment in that case: four such
  errors (Valid's this in Repr, next in Repr and next.Repr <= Repr, and the fresh(...)
  postcondition). No Contents assignment in that case: one, on Valid's
  Contents == [val] + next.Contents.
*/

// BEGIN SPEC
class Node {
  var val: int
  var next: Node?
  ghost var Contents: seq<int>
  ghost var Repr: set<object>

  ghost predicate Valid()
    reads this, Repr
    decreases Repr
    ensures Valid() ==> this in Repr
  {
    this in Repr &&
    (next == null ==> Contents == [val]) &&
    (next != null ==>
       next in Repr && next.Repr <= Repr && this !in next.Repr &&
       next.Valid() && Contents == [val] + next.Contents)
  }

  constructor (x: int, nxt: Node?)
    requires nxt == null || nxt.Valid()
    ensures Valid()
    ensures Contents == [x] + (if nxt == null then [] else nxt.Contents)
    ensures fresh(Repr - (if nxt == null then {} else nxt.Repr))
// END SPEC
  {
    val := x;
    next := nxt;
    if nxt == null {
      Contents := [x];
      Repr := {this};
    } else {
      Contents := [x] + nxt.Contents;
      Repr := {this} + nxt.Repr;
    }
  }

/* SKELETON · Append
  1. Last node (next == null): make a new node n holding x, alone (the constructor), and
     link it: next := n. Add n's WHOLE footprint to Repr, not just n: the constructor
     promises only that n.Repr is fresh, never that n.Repr == {n}.                       R1, R3
  2. Otherwise: the recursive call next.Append(x). Its frozen `decreases Repr` holds
     because Valid gives next.Repr < Repr (this is in Repr, not in next.Repr), and the
     call's modifies next.Repr lies inside yours. No assert needed.                      R2, R4
     After the call next.Repr may have grown, so add it to Repr again. this !in next.Repr
     survives with no assert: next's new objects are fresh, and this is not.             R4
  3. In both cases, the ghost update: Contents is val followed by next's new Contents.    R4
  fresh(Repr - old(Repr)) then holds with no assert: every object added to Repr came from
  n's or next's fresh footprint.
  Checkpoints. Without the Repr update after the call: one "a postcondition could not be
  proved on this return path", on Valid's next.Repr <= Repr. Repr := Repr + {n} in step 1:
  the same error. No Repr update in step 1: the same error, on Valid's next in Repr.
  Without step 3: one such error, on Valid's Contents == [val] + next.Contents.
*/

// BEGIN SPEC
  method Append(x: int)
    requires Valid()
    modifies Repr
    decreases Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures Contents == old(Contents) + [x]
// END SPEC
  {
    if next == null {
      var n := new Node(x, null);
      next := n;
      Repr := Repr + n.Repr;       // WHY: n.Repr, not {n}: the constructor never says n.Repr == {n}
    } else {
      next.Append(x);
      Repr := Repr + next.Repr;    // WHY: the call may have grown next.Repr
    }
    Contents := [val] + next.Contents;
  }
}

/* SKELETON · Valid is frozen; the hole is constructor (LinkedStack), which must establish it
  The stack's Valid has the same two cases on head: no chain (head == null, Contents == []),
  or a valid chain owned by the stack, whose Contents is the stack's Contents.
  1. An empty stack: head is null, Contents is [], Repr is {this}.                       R1
  Checkpoints. Without head := null: one "a postcondition could not be proved on this
  return path", on Valid's head in Repr (a field the constructor never assigns has no
  known value, not null). Without Contents := []: one, on Valid's
  (head == null ==> Contents == []). Without the Repr assignment: two, on Valid's
  this in Repr and on fresh(Repr).
*/

// BEGIN SPEC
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
// END SPEC
  {
    head := null;
    Contents := [];
    Repr := {this};
  }

/* SKELETON · Push
  1. A new node n holding x in front of the current chain: the Node constructor with head
     as nxt. Its requires (head == null || head.Valid()) follows from Valid.              R3
  2. head := n; the ghost update Contents := [x] + Contents; and Repr gains n's WHOLE
     footprint. Not just n: the constructor does not say n.Repr == {n} + head.Repr.       R3
  this !in n.Repr holds with no assert: n.Repr's new part is fresh, the rest is the old
  head's footprint, and Valid kept this out of that.
  Checkpoints. Repr := Repr + {n}: one "a postcondition could not be proved on this return
  path", on Valid's head.Repr <= Repr. No Repr update: the same error, on Valid's
  head in Repr. Without the Contents update: one, on Valid's Contents == head.Contents.
*/

// BEGIN SPEC
  method Push(x: int)
    requires Valid()
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures Contents == [x] + old(Contents)
// END SPEC
  {
    var n := new Node(x, head);
    head := n;
    Contents := [x] + Contents;
    Repr := Repr + n.Repr;
  }

/* SKELETON · Pop
  1. head is not null, with no test and no assert: Contents != [] and Valid's
     (head == null ==> Contents == []) rule null out.                                    R1
  2. x is head's val; then head moves on to head.next.
     x == old(Contents)[0] follows from the old head's Valid (its Contents starts with
     val); the new head's Valid, and its footprint lying inside Repr, follow from the old
     head's Valid too. No assert needed.                                                 R2
  3. The ghost update: Contents drops its first element. Repr stays as it is: the old head
     stays in the footprint, which may own more than the chain uses. Nothing joins Repr, so
     fresh(Repr - old(Repr)) holds (the difference is empty).
  Checkpoints. Without step 3: two "a postcondition could not be proved on this return
  path" errors, on Valid's (head == null ==> Contents == []) and on
  Contents == head.Contents. Without head := head.next: one, on Contents == head.Contents.
*/

// BEGIN SPEC
  method Pop() returns (x: int)
    requires Valid() && Contents != []
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures x == old(Contents)[0] && Contents == old(Contents)[1..]
// END SPEC
  {
    x := head.val;
    head := head.next;
    Contents := Contents[1..];
  }
}

// BEGIN SPEC
method Client()
{
  var b := new Node(1, null);
  var s := new LinkedStack();
  b.Append(2);
  s.Push(5);
  b.Append(3);
  s.Push(6);
  var x := s.Pop();
  s.Push(7);
  assert x == 6;
  assert b.Valid() && b.Contents == [1, 2, 3];
  assert s.Valid() && s.Contents == [7, 5];
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Dafny never updates Contents or Repr for you: every body sets them. The null tests are R1;
    a node in front of a chain is R3; Append is the shape of R4's BumpLast, with a new node at
    the end; Pop needs no null test (R1's second probe).
H2. Repr grows only by whole footprints: Repr + n.Repr after a new node (R3), and Repr +
    next.Repr again after next.Append(x) (R4). After the call, Contents is [val] + next.Contents.
    Push is the Node constructor with head as nxt; Pop moves head one node on and keeps Repr.
H3. The key lines. Node constructor, in front of nxt: Repr := {this} + nxt.Repr; (test and read
    nxt, never next). Append's recursive branch: next.Append(x); Repr := Repr + next.Repr;
    and after the if, in both branches: Contents := [val] + next.Contents;
    Push ends with Repr := Repr + n.Repr; for its new node n. Pop: x := head.val; head := head.next;
*/
