// H031 | Mark phase of a mark-sweep collector | 60-120 min | object graph, worklist, field frames, opaque, older, ghost paths, induction on paths, termination
// GOAL
//   A mark-sweep garbage collector frees the heap objects that the program can no longer reach.
//   Its mark phase, which you implement as Mark, marks every object reachable from the roots
//   (the objects the program holds directly), and only those; the sweep phase, which frees the
//   unmarked ones, is not part of this problem. The heap is a finite set of Node objects. A node
//   has next, the sequence of nodes it points to, and a mark bit marked. Closed(heap): every
//   pointer of a heap node leads to a heap node; the graph may have cycles. IsPath(p, heap): p is
//   a nonempty sequence of heap nodes, each in the next of the one before. Reachable(roots, n,
//   heap): some path starts at a root and ends at n. Mark starts with no heap node marked and must
//   end with n.marked exactly when n is reachable. Its frame `modifies heap`marked` lets it
//   write only the marked fields of heap nodes (the set, a backtick, the field), so next never
//   changes, and the predicates read only next (`reads heap`next`), so marking never changes
//   them. `older p` lets Reachable quantify over sequences of objects (Dafny rejects the exists
//   without it). Reachable is opaque: its body is known only after `reveal Reachable();`. Keep
//   the reveals inside lemmas: Mark needs none, and with the body visible Mark runs out of
//   resources.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used. The four
//   MILESTONE lemmas after the Client are holes too: prove them, change them, or delete them.

// BEGIN SPEC
class Node {
  var next: seq<Node>
  var marked: bool
}

ghost predicate Closed(heap: set<Node>)
  reads heap`next
{
  forall n, c :: n in heap && c in n.next ==> c in heap
}

ghost predicate IsPath(older p: seq<Node>, heap: set<Node>)
  reads heap`next
{
  |p| > 0 && (forall i :: 0 <= i < |p| ==> p[i] in heap) &&
  (forall i :: 0 <= i < |p| - 1 ==> p[i + 1] in p[i].next)
}

opaque ghost predicate Reachable(roots: set<Node>, n: Node, heap: set<Node>)
  reads heap`next
{
  exists p :: IsPath(p, heap) && p[0] in roots && p[|p| - 1] == n
}
// END SPEC

/* SKELETON · Mark
  The plan: a worklist of nodes still to visit. Mark a node when you take it OUT of the list,
  not when you put it in.
  1. Every root is reachable, by the one-node path [r] (milestone RootsReach).            R2
  2. work := roots, a set of nodes still to visit. A ghost set unmarked holds the heap nodes
     not yet marked; it starts as heap, because no heap node is marked.                   R5
  3. Loop while work != {}: pick n :| n in work and remove it from work. If n is not marked:
     mark it, remove it from unmarked, and add every node of n.next to work.              R5
  4. Invariants, by role (H3 has the formulas):
       footprint:     work is a subset of heap, so every write is allowed by heap`marked;
       soundness:     every node in work is reachable, and so is every marked heap node;   R1
       nothing lost:  every root is marked or in work, and every successor (a node in
                      next) of a marked heap node is marked or in work;
       bookkeeping:   a heap node is in unmarked exactly when it is not marked;
     and `decreases unmarked, |work|`: each pass either marks a node (unmarked shrinks) or
     marks nothing (work shrinks).                                                         R5
     Writing a marked field changes no Reachable fact and not Closed(heap): both read only
     next (the reads frame), so they need no invariant of their own.                      R1
  5. When n is marked, its successors are in heap (Closed) and reachable: extend a path to n
     by one node (milestone ReachAll). Call it before adding n.next to work.           R3, W1
  6. After the loop, work is empty, so every root is marked and every successor of a marked
     node is marked. Then every reachable node is marked (milestone ClosedMarked: induction
     along a path, milestone PathMarked); the soundness invariant gives the converse.  R4, W2
  Checkpoints, each measured by deleting one item from the solution:
    without step 1's call: 1 error, "this loop invariant could not be proved on entry", on
      the work part of soundness.
    without the footprint invariant: 2 errors, "assignment might update an object not in the
      enclosing context's modifies clause" at n.marked := true, and "a precondition for this
      call could not be proved" at the ReachAll call, on n in heap.
    without the work part of soundness: 1 error, the same precondition error, on
      Reachable(roots, n, heap).
    without the marked part of soundness: 1 error, "a postcondition could not be proved on
      this return path", on Mark's ensures.
    without either nothing-lost invariant: 1 error, "a precondition for this call could not
      be proved" at the ClosedMarked call, on the matching requires.
    without the bookkeeping invariant: 1 error, "decreases expression might not decrease".
    without unmarked := unmarked - {n}: 2 errors, that one and "this invariant could not be
      proved to be maintained by the loop" on the bookkeeping invariant.
    without the decreases: 1 error, "cannot prove termination; try supplying a decreases
      clause for the loop". Without the test `if !n.marked` (always mark and push): 1 error,
      "decreases expression might not decrease".
    without step 5's call: 1 error, "this invariant could not be proved to be maintained by
      the loop", on the work part of soundness.
    without step 6's call: 1 error, the postcondition, on Mark's ensures.
    with `reveal Reachable();` added at the top of Mark: "Verification out of resource".
*/

// BEGIN SPEC
method Mark(heap: set<Node>, roots: set<Node>)
  requires roots <= heap && Closed(heap)
  requires forall n :: n in heap ==> !n.marked
  modifies heap`marked
  ensures forall n :: n in heap ==> (n.marked <==> Reachable(roots, n, heap))
// END SPEC
{
  RootsReach(roots, heap);
  var work := roots;
  ghost var unmarked := heap;
  while work != {}
    invariant work <= heap
    invariant forall n :: n in work ==> Reachable(roots, n, heap)
    invariant forall n :: n in heap && n.marked ==> Reachable(roots, n, heap)
    invariant forall r :: r in roots ==> r.marked || r in work
    invariant forall n, c :: n in heap && n.marked && c in n.next ==> c.marked || c in work
    invariant forall n :: n in heap ==> (n in unmarked <==> !n.marked)
    decreases unmarked, |work|
  {
    var n :| n in work;
    work := work - {n};
    if !n.marked {
      n.marked := true;
      unmarked := unmarked - {n};
      ReachAll(roots, n, heap);
      work := work + (set c | c in n.next);
    }
  }
  ClosedMarked(roots, heap);
}

// BEGIN SPEC
method Client()
{
  var a := new Node;
  var b := new Node;
  var c := new Node;
  a.next, b.next, c.next := [b], [a], [a];
  a.marked, b.marked, c.marked := false, false, false;
  var heap := {a, b, c};
  Mark(heap, {a});
  reveal Reachable();
  assert IsPath([a, b], heap);
  assert a.marked && b.marked;
  assert a.next == [b] && b.next == [a] && c.next == [a];
}
// END SPEC

// MILESTONE (optional: change or delete)
// Every root is reachable: the path [r] (R2).
lemma RootsReach(roots: set<Node>, heap: set<Node>)
  requires roots <= heap
  ensures forall r :: r in roots ==> Reachable(roots, r, heap)
{
  forall r | r in roots ensures Reachable(roots, r, heap) {
    reveal Reachable();
    assert IsPath([r], heap);
  }
}

// MILESTONE (optional: change or delete)
// The successors of a reachable heap node are heap nodes and reachable: take a path to n and
// add one node (R3).
lemma ReachAll(roots: set<Node>, n: Node, heap: set<Node>)
  requires Closed(heap) && n in heap && Reachable(roots, n, heap)
  ensures forall c :: c in n.next ==> c in heap && Reachable(roots, c, heap)
{
  reveal Reachable();
  var p :| IsPath(p, heap) && p[0] in roots && p[|p| - 1] == n;
  forall c | c in n.next ensures Reachable(roots, c, heap) {
    assert IsPath(p + [c], heap);
  }
}

// MILESTONE (optional: change or delete)
// Completeness: if every root is marked and the marks are closed under next, every reachable
// heap node is marked. Take a path to n and use PathMarked (W2).
lemma ClosedMarked(roots: set<Node>, heap: set<Node>)
  requires forall r :: r in roots ==> r.marked
  requires forall n, c :: n in heap && n.marked && c in n.next ==> c.marked
  ensures forall n :: n in heap && Reachable(roots, n, heap) ==> n.marked
{
  forall n | n in heap && Reachable(roots, n, heap) ensures n.marked {
    reveal Reachable();
    var p :| IsPath(p, heap) && p[0] in roots && p[|p| - 1] == n;
    PathMarked(roots, heap, p);
  }
}

// MILESTONE (optional: change or delete)
// The last node of a path from a root is marked, under the same two facts: induction on the
// path, dropping its last node (R4).
lemma PathMarked(roots: set<Node>, heap: set<Node>, p: seq<Node>)
  requires IsPath(p, heap) && p[0] in roots
  requires forall r :: r in roots ==> r.marked
  requires forall n, c :: n in heap && n.marked && c in n.next ==> c.marked
  ensures p[|p| - 1].marked
{
  if |p| > 1 {
    PathMarked(roots, heap, p[..|p| - 1]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two facts drive everything: soundness (whatever is marked or waiting in work is
    reachable) and nothing lost (a root, or a successor of a marked node, is marked or still in
    work). With work empty, the second says the marks are closed under next (R1, R5).
H2. Mark on pop: take n out of work; only if it is unmarked, mark it and push all of n.next.
    Termination by `decreases unmarked, |work|` with a ghost set unmarked (R5). The lemmas:
    RootsReach and ReachAll give soundness by a witness path (R2, R3, W1); ClosedMarked and
    PathMarked give completeness by induction on a path (R4, W2).
H3. invariant work <= heap
    invariant forall n :: n in work ==> Reachable(roots, n, heap)
    invariant forall n :: n in heap && n.marked ==> Reachable(roots, n, heap)
    invariant forall r :: r in roots ==> r.marked || r in work
    invariant forall n, c :: n in heap && n.marked && c in n.next ==> c.marked || c in work
    invariant forall n :: n in heap ==> (n in unmarked <==> !n.marked)
    decreases unmarked, |work|
*/
