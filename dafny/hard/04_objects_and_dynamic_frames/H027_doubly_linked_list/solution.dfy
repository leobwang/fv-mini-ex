// H027 | Doubly linked list with removal by handle | 60-120 min | doubly linked list, ghost spine, ghost parameter, naming trigger terms, distinctness, field frames, sequence induction, dynamic frames
// GOAL
//   Implement a doubly linked list of ints: DNode objects, each with a value val and two links,
//   prev (the node in front, or null) and next (the node behind, or null); the list keeps head
//   (the first node) and tail (the last), both null when it is empty. Clients see the ghost
//   Contents (the values, front first), the ghost Nodes (the nodes themselves, front first: the
//   SPINE) and the ghost Repr (the footprint: the list object and every node it owns). Valid(),
//   Linked(N, head, tail) and Vals(N) are frozen. Linked says that N has no repeated node, that
//   consecutive nodes point at each other both ways, and that the ends are null-terminated.
//   Vals(N) is the sequence of the values of the nodes of N, defined by recursion from the
//   front; its frame N`val (the val field of the nodes of N, and no other field) means a write
//   to a link never changes it. Valid ties Contents == Vals(Nodes). PushFront and PushBack
//   return the new node: a HANDLE the caller keeps. Remove(i, n) unlinks the handle n in O(1),
//   with no search: the ghost parameter i (it exists only for the verifier; code cannot read
//   it) says where n is, i.e. Nodes[i] == n. Every method is O(1): no loops (BANNED below) and
//   no recursive methods (by this card only: the checker cannot catch a method that calls
//   itself). Lemmas may recurse, since they never run: the milestones about Vals are proofs by
//   induction. Remove may leave the removed node in Repr; it is no longer in Nodes, and the
//   caller must not reuse it.
// BANNED: while, for, decreases
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used.
//   The MILESTONE lemmas at the end are holes too; the SKELETONs say where each one is used.

// BEGIN SPEC
class DNode {
  var val: int
  var prev: DNode?
  var next: DNode?

  constructor (v: int)
    ensures val == v && prev == null && next == null
  {
    val := v;
    prev := null;
    next := null;
  }
}

ghost predicate Linked(N: seq<DNode>, head: DNode?, tail: DNode?)
  reads N
{
  (forall a, b :: 0 <= a < b < |N| ==> N[a] != N[b]) &&
  (forall i :: 0 <= i < |N| - 1 ==> N[i].next == N[i + 1] && N[i + 1].prev == N[i]) &&
  (if N == [] then head == null && tail == null
   else head == N[0] && head.prev == null && tail == N[|N| - 1] && tail.next == null)
}

ghost function Vals(N: seq<DNode>): seq<int>
  reads N`val
  ensures |Vals(N)| == |N|
{
  if N == [] then [] else [N[0].val] + Vals(N[1..])
}

class DList {
  var head: DNode?
  var tail: DNode?
  ghost var Nodes: seq<DNode>
  ghost var Contents: seq<int>
  ghost var Repr: set<object>

  ghost predicate Valid()
    reads this, Repr
    ensures Valid() ==> this in Repr
  {
    this in Repr &&
    (forall i :: 0 <= i < |Nodes| ==> Nodes[i] in Repr) &&
    Contents == Vals(Nodes) &&
    Linked(Nodes, head, tail)
  }
// END SPEC

/* SKELETON · ? (the constructor: it has no name)
  The parts that the checkpoints below name. Valid has four: this in Repr; the FOOTPRINT
  part (every Nodes[i] is in Repr); the VALUES part (Contents == Vals(Nodes)); and
  Linked(Nodes, head, tail). Linked has three: the DISTINCTNESS part (no node occurs twice:
  N[a] != N[b] for a < b), the LINKS part (consecutive nodes point at each other:
  N[i].next == N[i + 1] and N[i + 1].prev == N[i]) and the ENDS part (an empty N has head and
  tail null; otherwise head == N[0], head.prev == null, tail == N[|N| - 1], tail.next == null).
  1. Start empty: head and tail are null.
  2. The ghost fields: Nodes and Contents are empty, and Repr holds only this (this is new,
     so fresh(Repr) holds). Vals([]) is [] by one unfolding of its definition: no step.
  Checkpoints ("postcondition" is "a postcondition could not be proved on this return path";
  "on X" names the part of Valid or Linked that the related location points to):
    without Repr := {this}: 2 errors, a postcondition on Valid's this in Repr and one on
      fresh(Repr);
    without Nodes := []: 1, a postcondition on Valid's footprint part: Nodes is then an
      unknown sequence;
    without Contents := []: 2, postconditions on Valid's values part and on Contents == [];
    without head := null: 1, a postcondition on Linked's ends part (head == null); without
      tail := null: the same, on tail == null.
*/

// BEGIN SPEC
  constructor ()
    ensures Valid() && fresh(Repr) && Contents == [] && Nodes == []
// END SPEC
  {
    head := null;
    tail := null;
    Nodes := [];
    Contents := [];
    Repr := {this};
  }

/* SKELETON · PushFront
  1. n := new DNode(x). n is fresh, so it is no node of Nodes: [n] + Nodes has no repeated
     node, and writing n's links changes no old node. No assert needed.                    R1
  2. Couple n in front. An empty list (head == null) makes n the tail as well. Otherwise
     link both ways: n.next := head and head.prev := n. Test head == null: by Linked's ends
     part, head is null exactly when Nodes is empty, and otherwise head is Nodes[0], which
     Valid puts in Repr, so the write head.prev := n is allowed. No assert needed.         W2
  3. head := n.
  4. The ghost updates: n goes in front of Nodes, x in front of Contents, and n into Repr
     (n is new, so fresh(Repr - old(Repr)) holds). The values part needs no lemma:
     Vals([n] + Nodes) unfolds once to [n.val] + Vals(Nodes), n.val == x by DNode's
     constructor, and Vals(Nodes) kept its value through head.prev := n, because that write
     is to a prev field and Vals reads only val fields.                                    R5
  Checkpoints ("postcondition" as in the constructor's SKELETON):
    without head.prev := n (or n.next := head): 1, a postcondition on Linked's links part;
    without tail := n in the empty case: 1, a postcondition on Linked's ends part
      (tail == N[|N| - 1]); without head := n: the same, on head == N[0];
    without Repr := Repr + {n}: 1, a postcondition on Valid's footprint part;
    without the update of Nodes (or of Contents): 1, a postcondition on Valid's values part;
    without the case split (always head.prev := n): 1, "target object might be null" at
      head.prev := n.
*/

// BEGIN SPEC
  method PushFront(x: int) returns (n: DNode)
    requires Valid()
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures Contents == [x] + old(Contents) && Nodes == [n] + old(Nodes)
// END SPEC
  {
    n := new DNode(x);
    if head == null {
      tail := n;
    } else {
      n.next := head;
      head.prev := n;
    }
    head := n;
    Nodes := [n] + Nodes;
    Contents := [x] + Contents;
    Repr := Repr + {n};
  }

/* SKELETON · PushBack
  1. The mirror of PushFront at the other end: swap head and tail, prev and next, and put n
     and x at the end of Nodes and Contents.                                        R1, R5, W2
  2. The values part is NOT one unfolding away now: Vals peels nodes off the front, and n is
     at the back. Call the milestone ValsAppend on the old spine and [n]: it says
     Vals(Nodes + [n]) == Vals(Nodes) + Vals([n]), and Vals([n]) unfolds to [x] by itself.
     Call it before the update of Nodes, or after it with old(Nodes).                       R6
  Checkpoints ("postcondition" as in the constructor's SKELETON):
    without tail.next := n (or n.prev := tail): 1, a postcondition on Linked's links part;
    without the ValsAppend call: 1, a postcondition on Valid's values part.
*/

// BEGIN SPEC
  method PushBack(x: int) returns (n: DNode)
    requires Valid()
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures Contents == old(Contents) + [x] && Nodes == old(Nodes) + [n]
// END SPEC
  {
    n := new DNode(x);
    if tail == null {
      head := n;
    } else {
      n.prev := tail;
      tail.next := n;
    }
    tail := n;
    ValsAppend(Nodes, [n]);
    Nodes := Nodes + [n];
    Contents := Contents + [x];
    Repr := Repr + {n};
  }

/* SKELETON · PopFront
  1. x := head.val. Contents is nonempty, so Nodes is too (Vals keeps the length), and
     Linked's ends part says head == Nodes[0], not null. x == old(Contents)[0] follows by one
     unfolding of Vals. No assert needed.
  2. Name the node you are about to follow. When Nodes has two or more nodes, head.next is
     Nodes[1]: Linked's links part at 0. When it has one, head.next is null: Linked's ends
     part (tail == Nodes[0] and tail.next == null). Dafny uses the links part only once a term
     names it (it does not apply it to head.next by itself): write the fact as one assert,
     head.next == (if |Nodes| == 1 then null else Nodes[1]).                               R2
  3. head := head.next. If it is null the list is now empty: tail := null. Otherwise the new
     head must have prev == null (Linked's ends part): set it. That write changes no other
     node's prev, because Linked's distinctness part says no node occurs twice.         R3, W2
  4. The ghost updates: Nodes and Contents lose their first element. Vals(Nodes[1..]) is the
     rest of Vals(Nodes) after one unfolding, and the write to prev did not change it (R5).
     Repr keeps the removed node (nothing allocated, nothing dropped, so
     fresh(Repr - old(Repr)) holds).                                                       R5
  Checkpoints ("postcondition" as in the constructor's SKELETON):
    without step 2: 1 error, "assignment might update an object not in the enclosing
      context's modifies clause" at head.prev := null (the new head is not known to be
      Nodes[1], so not known to be in Repr);
    without head.prev := null: 1, a postcondition on Linked's ends part (head.prev == null);
    without tail := null: 1, the same part, on tail == null;
    without the update of Nodes (or of Contents): 1, a postcondition on Valid's values part.
*/

// BEGIN SPEC
  method PopFront() returns (x: int)
    requires Valid() && |Contents| > 0
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures x == old(Contents)[0]
    ensures Contents == old(Contents)[1..] && Nodes == old(Nodes)[1..]
// END SPEC
  {
    x := head.val;
    assert head.next == (if |Nodes| == 1 then null else Nodes[1]);
    head := head.next;
    if head == null {
      tail := null;
    } else {
      head.prev := null;
    }
    Nodes := Nodes[1..];
    Contents := Contents[1..];
  }

/* SKELETON · Remove
  1. Keep the spine as it was: ghost var N := Nodes; (old(Nodes) works as well).
  2. Read both neighbours, p := n.prev and q := n.next, and name them BEFORE any write.
     p is N[i - 1] when i > 0 (Linked's links part at i - 1); when i == 0, n is head and p is
     null (Linked's ends part: head.prev == null). q is N[i + 1] when i < |N| - 1 (the links
     part at i); when n is the last node, n is tail and q is null (the ends part:
     tail.next == null). Dafny uses the links part only once a term names it: one assert on
     each, p == (null or N[i - 1]) and q == (null or N[i + 1]). Without them Dafny does not
     even know that p and q are in Repr.                                                  R2
  3. Unlink n. p == null means n was the first node: head := q; otherwise p.next := q. The
     mirror for q: q == null means n was the last node: tail := p; otherwise q.prev := p.
     Each write changes one field of one node. Linked's distinctness part says that no other
     N[k] is that node, so every other link survives with no assert.                   R3, W1
  4. The ghost updates: Nodes and Contents lose element i, as N[..i] + N[i + 1..]. Repr is
     unchanged: n stays in it. The links of the new spine need no help: for a consecutive
     pair k, k + 1 of it (both before the gap, the pair that straddles it, both after it)
     Dafny finds the three cases by itself.                                                R4
  5. The values part: Vals(N[..i] + N[i + 1..]) must be Vals(N) without element i. That is
     the milestone ValsDrop at N and i. The link writes do not change Vals (R5), so the call
     may stand before or after them.                                                   R5, W3
  Checkpoints ("postcondition" as in the constructor's SKELETON):
    without step 2 (both asserts): 5 errors. Two "assignment might update an object not in
      the enclosing context's modifies clause", at p.next := q and at q.prev := p (p and q
      are not known to be nodes of the list, so not known to be in Repr), and three
      postconditions: two on Linked's links part and one on its ends part (head == N[0]);
    with the assert on p but not the one on q: 4 errors, the modifies error at q.prev := p
      and postconditions on Linked's links part, on head.prev == null and on
      tail == N[|N| - 1];
    with the assert on q but not the one on p: 4 errors, the modifies error at p.next := q
      and postconditions on Linked's links part, on head == N[0] and on tail.next == null;
    without the ValsDrop call: 1, a postcondition on Valid's values part;
    without the update of Nodes (or of Contents) in step 4: 1, the same.
*/

// BEGIN SPEC
  method Remove(ghost i: nat, n: DNode)
    requires Valid() && i < |Nodes| && Nodes[i] == n
    modifies Repr
    ensures Valid() && fresh(Repr - old(Repr))
    ensures Contents == old(Contents)[..i] + old(Contents)[i + 1..]
    ensures Nodes == old(Nodes)[..i] + old(Nodes)[i + 1..]
// END SPEC
  {
    ghost var N := Nodes;
    var p := n.prev;
    var q := n.next;
    assert p == (if i == 0 then null else N[i - 1]);
    assert q == (if i == |N| - 1 then null else N[i + 1]);
    if p == null {
      head := q;
    } else {
      p.next := q;
    }
    if q == null {
      tail := p;
    } else {
      q.prev := p;
    }
    Nodes := N[..i] + N[i + 1..];
    Contents := Contents[..i] + Contents[i + 1..];
    ValsDrop(N, i);
  }
}

// BEGIN SPEC
method Client()
{
  var b := new DList();
  var s := new DList();
  var n1 := b.PushBack(1);
  var n2 := b.PushBack(2);
  var n3 := b.PushBack(3);
  var m := s.PushFront(4);
  b.Remove(1, n2);
  var x := s.PopFront();
  b.Remove(0, n1);
  assert x == 4;
  assert b.Valid() && b.Contents == [3];
  assert s.Valid() && s.Contents == [];
}
// END SPEC

// MILESTONE (optional: change or delete)
// Vals of a concatenation is the concatenation of the Vals. PushBack needs it with B == [n].
// Vals peels nodes off the front, so prove it by induction on A (R6): the case A == [] and the
// case A != [], each with the sequence equation it needs said in an assert. Dafny's automatic
// induction tries the recursive call on A[1..] by itself, but finds neither equation.
// Checkpoints: the empty body gives 1 postcondition error; so does a body without either assert.
lemma ValsAppend(A: seq<DNode>, B: seq<DNode>)
  ensures Vals(A + B) == Vals(A) + Vals(B)
{
  if A == [] {
    assert A + B == B;
  } else {
    assert (A + B)[1..] == A[1..] + B;
    ValsAppend(A[1..], B);
  }
}

// MILESTONE (optional: change or delete)
// Vals commutes with cutting N at k, for both pieces. Write N as its two slices (R7), then use
// ValsAppend; the length ensures of Vals then splits Vals(N) at k.
// Checkpoints: the empty body, and a body without the ValsAppend call, run out of resources
// ("Verification out of resource"); without the slice equation, 1 postcondition error.
lemma ValsSplit(N: seq<DNode>, k: nat)
  requires k <= |N|
  ensures Vals(N[..k]) == Vals(N)[..k] && Vals(N[k..]) == Vals(N)[k..]
{
  assert N == N[..k] + N[k..];
  ValsAppend(N[..k], N[k..]);
}

// MILESTONE (optional: change or delete)
// The values of the spine without node i are the values without element i: Remove needs it.
// The shape of W3: ValsAppend on the two slices around i, and ValsSplit. (Vals(N[i..]) unfolds
// once by itself into N[i].val followed by Vals(N[i + 1..]).)
// Checkpoints: without either call, 1 postcondition error.
lemma ValsDrop(N: seq<DNode>, i: nat)
  requires i < |N|
  ensures Vals(N[..i] + N[i + 1..]) == Vals(N)[..i] + Vals(N)[i + 1..]
{
  ValsAppend(N[..i], N[i + 1..]);
  ValsSplit(N, i);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each method is a few pointer writes plus the ghost updates of Nodes, Contents and Repr.
    The pointer writes need case splits on null ends (W2). PopFront and Remove also need the
    neighbours of the node they touch NAMED before they write (R2): Dafny has the link facts
    but does not apply them to n.prev and n.next by itself. The values part is free in
    PushFront and PopFront (one unfolding of Vals; link writes keep Vals, R5); PushBack and
    Remove need the milestones.
H2. Remove: read p and q, assert which nodes they are (R2), relink with two ifs (W1 is the
    same shape for an insertion), then the ghost updates and one ValsDrop call. Distinctness
    (R3) and the new spine's links (R4) need no help. The milestones are R6 (ValsAppend, an
    induction on A), R7 (ValsSplit) and W3 (ValsDrop, from the other two).
H3. The proof lines; the pointer code and the ghost updates are yours.
    Remove:      assert p == (if i == 0 then null else N[i - 1]);
                 assert q == (if i == |N| - 1 then null else N[i + 1]);
                 ValsDrop(N, i);
    PopFront:    assert head.next == (if |Nodes| == 1 then null else Nodes[1]);
    ValsAppend:  for A != []: assert (A + B)[1..] == A[1..] + B; ValsAppend(A[1..], B);
    ValsSplit:   assert N == N[..k] + N[k..];
*/
