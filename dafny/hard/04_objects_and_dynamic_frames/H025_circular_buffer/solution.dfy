// H025 | Circular buffer queue | 45-90 min | class, Valid, Repr, ghost Contents, modular indices
// GOAL
//   Implement a bounded FIFO queue in a ring buffer. YOU design Valid(): it must tie the ghost
//   Contents to buf, head and count. Front and Dequeue return real data, so a Valid that does
//   not describe the buffer cannot be made to verify.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · Valid
  Valid() is the class invariant: every method requires it and must give it back. It has four
  parts, in this order (&& is short-circuit: a conjunct may read buf's elements only after
  "buf in Repr" has put buf in the frame):
  1. Footprint: this and buf are in Repr. "this in Repr" is also what Valid's own ensures
     asks for.                                                                            R1
  2. Ranges: buf is nonempty, head is an index of buf, count is at most buf.Length. One Wrap
     (one subtraction) lands in range only while its argument is below 2 * buf.Length.     R5
  3. Length tie: the ghost Contents has count elements.
  4. Abstraction: element i of Contents sits in buf at the ring index of head + i,
       forall i :: 0 <= i < count ==> Contents[i] == buf[…]                               R4
     (W1 is the same shape for another layout; the exact index is in H3).
  Checkpoints, each measured by deleting one conjunct from the solution:
    without "this in Repr": "a postcondition could not be proved" on Valid's ensures;
    without "buf in Repr": "insufficient reads clause to read array element" in Valid, and in
      Enqueue "assignment might update an array element not in the enclosing context's
      modifies clause";
    without "head < buf.Length": "index out of range" in Valid and at every buf[...] access;
    without the forall (and the solution's asserts): Front and Dequeue fail "a postcondition
      could not be proved" (x == Contents[0], x == old(Contents)[0]).
    With (head + i) % buf.Length instead of Wrap, here and in Enqueue and Dequeue: Enqueue and
      Dequeue run out of resources.
*/

// BEGIN SPEC
function Wrap(k: int, n: int): int { if k < n then k else k - n }

class Queue {
  ghost var Contents: seq<int>
  ghost var Repr: set<object>
  var buf: array<int>
  var head: nat
  var count: nat

  ghost predicate Valid()
    reads this, Repr
    ensures Valid() ==> this in Repr
// END SPEC
  {
    this in Repr && buf in Repr &&
    buf.Length > 0 && head < buf.Length && count <= buf.Length &&
    |Contents| == count &&
    forall i :: 0 <= i < count ==> Contents[i] == buf[Wrap(head + i, buf.Length)]
  }

  /* SKELETON · Capacity
    1. The capacity is the array's length. Reading this.buf is allowed by `reads this, Repr`.
    Checkpoint: returning 0: the constructor fails "a postcondition could not be proved" on
    Capacity() == cap.
  */

// BEGIN SPEC
  function Capacity(): nat
    reads this, Repr
    requires Valid()
// END SPEC
  {
    buf.Length
  }

  /* SKELETON · ? (the constructor: it has no name)
    1. Allocate buf with cap slots; start empty: head and count are 0.
    2. Set the ghost fields: Contents is empty, and Repr holds this and buf (fresh: R2).    R2, R3
    Checkpoints: without the Repr assignment: three "a postcondition could not be proved"
    errors on the ensures (Valid's "this in Repr" and "buf in Repr", and fresh(Repr)); without
    the Contents assignment: one, on Valid's |Contents| == count.
  */

// BEGIN SPEC
  constructor (cap: nat)
    requires cap > 0
    ensures Valid() && fresh(Repr) && Contents == [] && Capacity() == cap
// END SPEC
  {
    buf := new int[cap];
    head, count := 0, 0;
    Contents := [];
    Repr := {this, buf};
  }

  /* SKELETON · Enqueue
    1. Write x into the first free slot: the ring index of head + count, with Wrap.       R5
    2. count := count + 1.
    3. The ghost update: x joins the end of Contents.                                      R3
    The verifier keeps Valid's forall by itself: the written slot is not the ring index of
    head + i for any i < count (count < buf.Length here).                                  R4
    Checkpoint: without step 3: "a postcondition could not be proved" on Valid (its
    |Contents| == count).
  */

// BEGIN SPEC
  method Enqueue(x: int)
    requires Valid() && |Contents| < Capacity()
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr)) && Capacity() == old(Capacity())
    ensures Contents == old(Contents) + [x]
// END SPEC
  {
    buf[Wrap(head + count, buf.Length)] := x;
    count := count + 1;
    Contents := Contents + [x];
  }

  /* SKELETON · Front
    1. Read buf[head]. Valid's forall at i = 0 says that is Contents[0]; the verifier picks
       i = 0 by itself, because the ensures mentions Contents[0].                         R4
    Checkpoint: with a Valid that lacks the forall: "a postcondition could not be proved" on
    x == Contents[0]. The solution's assert (the forall at i = 0, spelled out) is optional:
    deleting it still verifies.
  */

// BEGIN SPEC
  method Front() returns (x: int)
    requires Valid() && |Contents| > 0
    ensures x == Contents[0]
// END SPEC
  {
    assert Contents[0] == buf[Wrap(head + 0, buf.Length)];
    x := buf[head];
  }

  /* SKELETON · Dequeue
    1. Read x from buf[head], as in Front.                                                 R4
    2. Advance: head moves one slot on with Wrap (not %); count goes down by one.          R5
    3. The ghost update: Contents loses its first element.                                 R3
    With Wrap, the index shift is linear and the verifier keeps Valid's forall by itself
    (WrapShift states the index fact the verifier proves by itself here).                  R5
    Checkpoints: without step 3: "a postcondition could not be proved" on Valid (its
    |Contents| == count). With % in step 2, in Enqueue and in Valid: "out of resource" in
    Enqueue and Dequeue.
  */

// BEGIN SPEC
  method Dequeue() returns (x: int)
    requires Valid() && |Contents| > 0
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr)) && Capacity() == old(Capacity())
    ensures x == old(Contents)[0] && Contents == old(Contents)[1..]
// END SPEC
  {
    assert Contents[0] == buf[Wrap(head + 0, buf.Length)];
    x := buf[head];
    head := Wrap(head + 1, buf.Length);
    count := count - 1;
    Contents := Contents[1..];
  }
}
// BEGIN SPEC
method Client()
{
  var q := new Queue(2);
  q.Enqueue(1); q.Enqueue(2);
  var a := q.Dequeue();
  q.Enqueue(3);
  var b := q.Dequeue();
  var c := q.Front();
  assert a == 1 && b == 2 && c == 3;
}
// END SPEC

// MILESTONE (optional: change or delete)
// Index arithmetic for Dequeue: advancing head by one shifts every logical index by one.
// (The verifier proves this one by itself; it tells you which fact Dequeue relies on.)
lemma WrapShift(h: int, i: int, n: int)
  requires 0 <= h < n && 0 <= i && h + 1 + i < 2 * n
  ensures Wrap(Wrap(h + 1, n) + i, n) == Wrap(h + 1 + i, n)
{
}

// MILESTONE (optional: change or delete)
// The logical contents of a ring buffer s with head h and c elements. With it, Valid() can
// say Contents == Window(buf[..], head, count).
ghost function Window(s: seq<int>, h: int, c: int): seq<int>
  requires 0 <= h < |s| && 0 <= c <= |s|
  ensures |Window(s, h, c)| == c
  ensures forall i :: 0 <= i < c ==> Window(s, h, c)[i] == s[Wrap(h + i, |s|)]
{
  seq(c, i requires 0 <= i < c => s[Wrap(h + i, |s|)])
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Valid() has four parts: the footprint (R1), the ranges (R5), the length of Contents, and a
    forall that says where element i of Contents sits in buf (R4; W1 is the pattern on another
    layout). Then each method is a few lines plus its ghost update (R2 in the constructor, R3).
H2. Element i sits at Wrap(head + i, buf.Length). Enqueue writes at Wrap(head + count,
    buf.Length); Dequeue reads buf[head], then sets head := Wrap(head + 1, buf.Length). Keep Wrap,
    not %: the index facts stay linear and the verifier keeps the forall by itself (R5).
    Window is one seq comprehension whose lambda has a requires (R6).
H3. this in Repr && buf in Repr && buf.Length > 0 && head < buf.Length && count <= buf.Length &&
    |Contents| == count &&
    forall i :: 0 <= i < count ==> Contents[i] == buf[Wrap(head + i, buf.Length)]
*/
