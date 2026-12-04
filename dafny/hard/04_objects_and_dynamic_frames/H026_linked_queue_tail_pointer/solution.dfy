// H026 | Linked queue with a tail pointer and O(1) concat | 45-90 min | ghost spine, dynamic frames, nullable references, Repr transfer, disjoint footprints
// GOAL
//   Implement a FIFO queue of ints as a chain of QNode objects linked by next, with a pointer to
//   each end: head (the front node) and tail (the back node), both null when the queue is empty.
//   Enqueue adds at the tail, Front and Dequeue read and remove at the head, and Concat moves ALL
//   nodes of another queue onto the end of this one and leaves the other empty. Every method is
//   O(1) (a fixed number of steps, whatever the length): no loop, no recursive method, no helper
//   method or function, and no compiled fields besides head and tail (add ghost fields only).
//   These are REVIEW RULES: ./check enforces only the BANNED line, which stops loops and
//   decreases clauses but not a helper that recurses on a ghost nat (Dafny infers its decreases)
//   nor a compiled seq<int> copy of the queue. A solution that breaks them is wrong even when
//   ./check prints PASS. Recursive lemmas are fine: they never run. Clients see only the ghost
//   Contents (the queue, front first) and the ghost Repr (the footprint: the queue object and
//   every node it owns). YOU design Valid(), the invariant that ties Contents to the nodes; under
//   the rules, Front and Dequeue can get real data only from the nodes, so Valid must describe
//   the chain. Concat is the one method with two footprints: it may write both (modifies Repr,
//   other.Repr), and it must leave them disjoint (A !! B: the sets A and B have no element in
//   common).
// BANNED: while, for, decreases
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
class QNode {
  var val: int
  var next: QNode?

  constructor (v: int)
    ensures val == v && next == null
  {
    val := v;
    next := null;
  }
}

class LinkedQueue {
  var head: QNode?
  var tail: QNode?
  ghost var Contents: seq<int>
  ghost var Repr: set<object>
// END SPEC

  // A suggested ghost field (yours to change or delete): the nodes of the chain, front first.
  ghost var Spine: seq<QNode>

/* SKELETON · Valid
  Valid() is the class invariant: every method requires it and must give it back. A chain of
  nodes is not a value you can quantify over, so describe it through the ghost Spine: the
  sequence of its nodes, front first. Every fact about the chain is then a fact about Spine[i].
  Five parts, in this order (&& is short-circuit: a conjunct may read a node's fields only
  after an earlier conjunct has put that node in Repr):
  1. Footprint: this is in Repr, and so is every node of the spine,
       forall i :: 0 <= i < |Spine| ==> Spine[i] in Repr                                  R1
     Repr may hold more than that: "contains", not "equals". An equation Repr == ... would
     make every method prove a set equality.
  2. Length tie: Spine and Contents have the same length.
  3. Values: node i holds element i of Contents.                                          R1
  4. Links: each node's next is the following node of the spine,
       forall i :: 0 <= i < |Spine| - 1 ==> Spine[i].next == …                            R2
  5. Ends: an empty spine has head and tail null; otherwise head is the first node, tail the
     last, and tail.next is null. That last fact is how Dafny knows tail is no inner node, so
     writing tail.next breaks no other link (milestone TailNotInner).                   R2, R3
  No "the nodes are distinct" part is needed: no method relies on it, and the links with
  tail.next == null imply it (milestone SpineDistinct).
  Checkpoints, each measured by deleting one part from the solution ("postcondition" below
  is "a postcondition could not be proved on this return path", and "on X" names the Valid
  part that the related location points to):
    without part 1's "this in Repr": 1 error, a postcondition on Valid's own ensures
      (Valid() ==> this in Repr).
    without part 1's forall: 6 errors. In Valid, 3 "insufficient reads clause to read
      field", at Spine[i].val, at Spine[i].next and at tail.next. "assignment might update an
      object not in the enclosing context's modifies clause" at tail.next := n (Enqueue) and
      at tail.next := other.head (Concat). A postcondition in Concat, on the ends part.
    without part 2: 7 errors. "index out of range" in Valid at Contents[i]. A postcondition
      on the values part in Enqueue, Dequeue and Concat, and in Concat one more on
      Contents == old(Contents) + old(other.Contents). "target object might be null" at
      x := head.val in Front and in Dequeue (|Contents| > 0 no longer says that the spine
      is nonempty, so head may be null).
    without part 3: 2 errors, postconditions on x == Contents[0] (Front) and on
      x == old(Contents)[0] && … (Dequeue).
    without part 4: 3 errors. A postcondition in Dequeue, on the ends part (head == Spine[0]
      after head := head.next), "assertion might not hold" at the solution's assert in
      TailNotInner, and SpineDistinct's ensures.
    without part 5's tail.next == null: 4 errors. Postconditions in Enqueue and Concat on the
      links part, in Dequeue on the ends part, and TailNotInner's ensures.
*/

// BEGIN SPEC
  ghost predicate Valid()
    reads this, Repr
    ensures Valid() ==> this in Repr
// END SPEC
  {
    this in Repr &&
    (forall i :: 0 <= i < |Spine| ==> Spine[i] in Repr) &&
    |Spine| == |Contents| &&
    (forall i :: 0 <= i < |Spine| ==> Spine[i].val == Contents[i]) &&
    (forall i :: 0 <= i < |Spine| - 1 ==> Spine[i].next == Spine[i + 1]) &&
    (if Spine == [] then head == null && tail == null
     else head == Spine[0] && tail == Spine[|Spine| - 1] && tail.next == null)
  }

/* SKELETON · ? (the constructor: it has no name)
  1. Start empty: head and tail are null.
  2. The ghost fields: Contents and Spine are empty, and Repr holds only this (new, so
     fresh(Repr) holds).
  Checkpoints ("postcondition" is "a postcondition could not be proved on this return path").
  Without the Repr assignment: 2 errors, a postcondition on Valid's this in Repr and one on
  fresh(Repr). Without Contents := []: 1, on Valid's |Spine| == |Contents| (the length tie).
  Without Spine := []: 2, on Valid's footprint part and on the length tie. Without head and
  tail := null: 2, both on Valid's ends part.
*/

// BEGIN SPEC
  constructor ()
    ensures Valid() && fresh(Repr) && Contents == []
// END SPEC
  {
    head := null;
    tail := null;
    Contents := [];
    Spine := [];
    Repr := {this};
  }

/* SKELETON · Enqueue
  1. Make the node: n := new QNode(x). It is fresh, so it is no node of the spine and in
     nobody's footprint.                                                                  R4
  2. Link it at the back: an empty queue makes n the head; otherwise tail.next := n. Test
     tail == null: by Valid's ends part, tail is null exactly when the spine is empty. No
     assert needed.                                                                   R3, R4
  3. tail := n.
  4. The ghost updates: n joins the end of Spine, x the end of Contents, and n joins Repr.
     n is fresh, so fresh(Repr - old(Repr)) holds.                                        R4
  The links of the old nodes survive the write tail.next := n by themselves, because Valid
  says tail.next == null and every inner node's next is not null (TailNotInner).          R3
  Checkpoints, 1 error each. Without the ghost update of Spine, or of Contents: "a
  postcondition could not be proved on this return path", on Valid's length tie. Without n
  added to Repr: the same, on Valid's footprint part. Without tail := n: the same, on Valid's
  ends part. Without the case split (always tail.next := n): "target object might be null".
*/

// BEGIN SPEC
  method Enqueue(x: int)
    requires Valid()
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures Contents == old(Contents) + [x]
// END SPEC
  {
    var n := new QNode(x);
    if tail == null {
      head := n;
    } else {
      tail.next := n;
    }
    tail := n;
    Spine := Spine + [n];
    Contents := Contents + [x];
    Repr := Repr + {n};
  }

/* SKELETON · Front
  1. Read the value of head. Contents is nonempty, so by the length tie the spine is too, and
     the ends part says head is Spine[0] (so not null); the values part says
     Spine[0].val == Contents[0]. These follow from Valid: no assert needed.               R1
  Checkpoint. With a Valid that lacks the values part: "a postcondition could not be proved
  on this return path" on x == Contents[0] (and the same in Dequeue).
*/

// BEGIN SPEC
  method Front() returns (x: int)
    requires Valid() && |Contents| > 0
    ensures x == Contents[0]
// END SPEC
  {
    x := head.val;
  }

/* SKELETON · Dequeue
  1. Read x from head, as in Front.                                                       R1
  2. Advance: head := head.next. By the links part that is Spine[1]; when the spine had one
     node, head was tail, whose next is null (ends part). No assert needed. When the new head
     is null the queue is empty: tail := null.                                            R2
  3. The ghost updates: Spine and Contents lose their first element. Repr keeps the removed
     node (it allocates nothing and drops nothing, so fresh(Repr - old(Repr)) holds; dropping
     the node needs milestone SpineDistinct, see the Traps in cheatsheet.md).
  Checkpoints, 1 error each. Without tail := null in step 2: "a postcondition could not be
  proved on this return path", on Valid's ends part. Without the Spine update, or the
  Contents update: the same, on Valid's length tie.
*/

// BEGIN SPEC
  method Dequeue() returns (x: int)
    requires Valid() && |Contents| > 0
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures x == old(Contents)[0] && Contents == old(Contents)[1..]
// END SPEC
  {
    x := head.val;
    head := head.next;
    if head == null {
      tail := null;
    }
    Spine := Spine[1..];
    Contents := Contents[1..];
  }

/* SKELETON · Concat
  If other is empty there is nothing to do. (Running the steps below anyway sets tail to null
  in a nonempty queue.) Test other.head != null: by other's ends part, that says other's spine
  is nonempty, so other.tail is its last node and not null. No assert needed.
  1. Link: an empty queue takes other.head as its head; otherwise tail.next := other.head.
     tail is in Repr and other's nodes are in other.Repr, which is disjoint, so the write
     changes none of other's nodes. Dafny sees this by itself: no assert needed.          R5
  2. tail := other.tail.
  3. The ghost updates of this queue: other's Spine and Contents go on the end of ours, and
     Repr takes other's footprint WITHOUT the object other itself.                        R6
  4. Reset other to the empty queue: head and tail null, Spine and Contents empty, and Repr
     only {other}. Then the two footprints are disjoint again.                            R6
  fresh(Repr - old(Repr) - old(other.Repr)) holds: every object that joined Repr came from
  other's old footprint.
  Checkpoints, 1 error each, "a postcondition could not be proved on this return path":
    without the guard (other may be empty): on Valid's ends part;
    without the Repr update in step 3: on Valid's footprint part;
    Repr := Repr + other.Repr in step 3 (other included): on Repr !! other.Repr;
    without other.Repr := {other} in step 4: on Repr !! other.Repr;
    without other.head := null in step 4: on other.Valid()'s ends part.
  Without the case split in step 1 (always tail.next := other.head): "target object might
  be null".
*/

// BEGIN SPEC
  method Concat(other: LinkedQueue)
    requires Valid() && other.Valid() && Repr !! other.Repr
    modifies Repr, other.Repr
    ensures Valid() && fresh(Repr - old(Repr) - old(other.Repr))
    ensures other.Valid() && fresh(other.Repr - old(other.Repr)) && Repr !! other.Repr
    ensures Contents == old(Contents) + old(other.Contents) && other.Contents == []
// END SPEC
  {
    if other.head != null {
      if tail == null {
        head := other.head;
      } else {
        tail.next := other.head;
      }
      tail := other.tail;
      Spine := Spine + other.Spine;
      Contents := Contents + other.Contents;
      Repr := Repr + (other.Repr - {other});  // WHY: other itself stays with other
      other.head := null;
      other.tail := null;
      other.Spine := [];
      other.Contents := [];
      other.Repr := {other};
    }
  }
}

// BEGIN SPEC
method Client()
{
  var b := new LinkedQueue();
  var s := new LinkedQueue();
  b.Enqueue(1); b.Enqueue(2);
  s.Enqueue(3); s.Enqueue(4);
  b.Concat(s);
  s.Enqueue(5);
  b.Enqueue(6);
  var x := b.Dequeue();
  var y := s.Dequeue();
  var f := b.Front();
  assert x == 1 && y == 5 && f == 2;
  assert b.Valid() && b.Contents == [2, 3, 4, 6];
  assert s.Valid() && s.Contents == [];
}
// END SPEC

// MILESTONE (optional: change or delete)
// Why the write tail.next := n in Enqueue breaks no other link: no inner node of the spine is
// tail. (Inner nodes have a next node; tail.next is null.) Enqueue does not need to call it,
// and its proof is one assert (R3). SpineDistinct uses it as its base case.
lemma TailNotInner(q: LinkedQueue, i: int)
  requires q.Valid() && 0 <= i < |q.Spine| - 1
  ensures q.Spine[i] != q.tail
{
  assert q.Spine[i].next == q.Spine[i + 1];  // WHY: names the term q.Spine[i].next for the forall
}

// MILESTONE (optional: change or delete)
// The nodes of the spine are distinct: node i is not the node k places before the tail. Valid
// need not say so, because the links and tail.next == null imply it, but only by an induction
// on k, which Dafny does not do by itself. No method needs it; with it, Dequeue may drop the
// removed node from Repr, by a forall statement with an ensures line (cheatsheet.md, Part 5;
// without the ensures line Dafny warns, and ./check fails on warnings). Prove it by a recursive
// call (R7): k == 0 is TailNotInner.
lemma SpineDistinct(k: nat, q: LinkedQueue, i: int)
  requires q.Valid() && 0 <= i < |q.Spine| - 1 - k
  ensures q.Spine[i] != q.Spine[|q.Spine| - 1 - k]
{
  if k == 0 {
    TailNotInner(q, i);
  } else {
    SpineDistinct(k - 1, q, i + 1);  // WHY: the next nodes differ, so these do (links part)
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep the chain as the ghost seq Spine and say everything about Spine[i]: in Repr, its val,
    its next (R1, R2). The ends are Spine[0] and Spine[|Spine| - 1], and tail.next == null
    (R3). Each method is then a few lines of code plus the ghost updates of Spine, Contents
    and Repr (R4); Concat also hands over other's footprint (R5, R6, W2). The milestones are
    lemmas: TailNotInner needs one assert, SpineDistinct a recursive call (R7).
H2. Valid: this in Repr, every Spine[i] in Repr, |Spine| == |Contents|, Spine[i].val ==
    Contents[i], Spine[i].next == Spine[i + 1], and an if on Spine == [] for the ends. TailNotInner:
    assert the link fact at i (R3). SpineDistinct: k == 0 is TailNotInner(q, i); otherwise call
    SpineDistinct for k - 1 at i + 1 (R7). Concat, when other is nonempty: link, tail :=
    other.tail, Spine := Spine + other.Spine, Repr := Repr + (other.Repr - {other}), then empty
    other with other.Repr := {other} (R6).
H3. this in Repr &&
    (forall i :: 0 <= i < |Spine| ==> Spine[i] in Repr) &&
    |Spine| == |Contents| &&
    (forall i :: 0 <= i < |Spine| ==> Spine[i].val == Contents[i]) &&
    (forall i :: 0 <= i < |Spine| - 1 ==> Spine[i].next == Spine[i + 1]) &&
    (if Spine == [] then head == null && tail == null
     else head == Spine[0] && tail == Spine[|Spine| - 1] && tail.next == null)
    SpineDistinct: if k == 0 { TailNotInner(q, i); } else { SpineDistinct(k - 1, q, i + 1); }
*/
