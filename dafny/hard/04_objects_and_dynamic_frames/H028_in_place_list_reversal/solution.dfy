// H028 | In-place list reversal | 45-90 min | heap-mutating loop, ghost spine, frames over a sequence of objects, segment invariants, sequence induction
// GOAL
//   Reverse a singly linked list IN PLACE: relink the existing LNode objects so that the list
//   runs backwards, and return its new first node r. One loop, no allocation. The list is
//   described by the ghost argument N: seq<LNode>, its nodes in order, first node first (ghost:
//   specs, invariants and lemmas may use it, code may not). IsList(head, N) says that head and N
//   describe a null-terminated list: the nodes of N are pairwise distinct (Distinct(N)), every
//   node but the last links to the next one (N[i].next == N[i + 1]), and head is N[0] with
//   N[|N| - 1].next == null, or head == null when N is empty. Rev(s) is s backwards
//   (Rev([a, b, c]) == [c, b, a]); it peels off the FIRST element. Reverse may write only the
//   nodes of N (modifies N: a frame may be a sequence of objects), must end with
//   IsList(r, Rev(N)), and must leave every val as it was. The result is made of N's own
//   nodes, so building a new list cannot verify.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
class LNode {
  var val: int
  var next: LNode?

  constructor (v: int, n: LNode?)
    ensures val == v && next == n
  {
    val := v;
    next := n;
  }
}

ghost function Rev<T>(s: seq<T>): seq<T>
{
  if |s| == 0 then [] else Rev(s[1..]) + [s[0]]
}

ghost predicate Distinct(N: seq<LNode>)
{
  forall i, j :: 0 <= i < j < |N| ==> N[i] != N[j]
}

ghost predicate IsList(head: LNode?, N: seq<LNode>)
  reads N
{
  Distinct(N) &&
  (forall i :: 0 <= i < |N| - 1 ==> N[i].next == N[i + 1]) &&
  (if N == [] then head == null else head == N[0] && N[|N| - 1].next == null)
}
// END SPEC

/* SKELETON · Reverse
  The three-pointer loop. r is the part already reversed (start null), cur the part still to
  do (start head). One pass moves the node cur from the front of the second part to the front
  of the first: nxt := cur.next; cur.next := r; r := cur; cur := nxt.
  0. First prove the two milestones at the end of the file, RevSnoc and then PrefixFresh:
     the loop body calls both, and the checkpoints below assume they verify.          R5, R6
  1. A ghost counter k (start 0): how many nodes have moved. It is ghost because only the
     proof needs it. The guard cur != null is no comparison, so Dafny guesses no measure:
     write decreases |N| - k.                                                             R3
  2. Four invariants, in this order (each one reads only what the ones above make safe):
       the counter's range:                    0 <= k <= |N|
       the moved part is a list, backwards:    IsList(r, …)    over Rev of the first k nodes
       the rest is a list:                     IsList(cur, …)  over the nodes from k on
       no val changed:                         the second postcondition, word for word    R2
     The loop writes nodes, so at its head Dafny forgets every field of every node of N, the
     vals included, unless an invariant restates it.                                      R2
     These facts follow and need no assert. Distinct(N) mentions no field, so the
     precondition's copy of it survives the loop. When k < |N|, cur is N[k] (the first node
     of N[k..]). After cur := nxt the rest N[k + 1..] is a list again: its IsList reads only
     its own nodes, and the node written, N[k], is not one of them (Distinct(N[k..])).
  3. First in the body, the two milestones (facts about sequences, true before and after the
     writes):
       PrefixFresh(N, k): cur, that is N[k], is no node of the moved part, so the write
       cur.next := r keeps IsList(r, …), which reads only the moved part's nodes.     R1, R6
       RevSnoc(N, k): Rev of the first k + 1 nodes is N[k] in front of Rev of the first k.
       That is the moved part after r := cur.                                             R5
  4. Then the four assignments of the pass, and k := k + 1.
  5. After the loop k == |N|, but N[..k] and N are different terms to Dafny until one
     extensionality assert.                                                               R4
  Checkpoints, each measured by deleting one step from the solution ("postcondition" is "a
  postcondition could not be proved on this return path", "not maintained" is "this invariant
  could not be proved to be maintained by the loop"; "on X" names the IsList or Distinct part
  that the related location points to):
    without decreases: 1 error, "cannot prove termination; try supplying a decreases clause
      for the loop".
    without 0 <= k <= |N|: 5 errors. "upper bound below lower bound or above length of
      sequence" at N[..k] in the IsList(r, …) invariant, "lower bound out of range" at N[k..]
      in the IsList(cur, …) invariant, "a precondition for this call could not be proved" at
      PrefixFresh (on 0 <= k < |N|), and at the final assert both "assertion might not hold"
      and "upper bound below lower bound or above length of sequence".
    without IsList(r, …): 5 postconditions on IsList(r, Rev(N)), one per part: Distinct, the
      links, head == null, head == N[0], and N[|N| - 1].next == null.
    without IsList(cur, …): 5 errors. 2 "not maintained" on IsList(r, …) (on the links and
      on head == N[0]), the PrefixFresh precondition (k < |N| is unknown), "assignment might
      update an object not in the enclosing context's modifies clause" at cur.next := r
      (cur is not known to be a node of N), and "assertion might not hold" at the final
      assert (k == |N| is unknown).
    without the val invariant: 1 postcondition, on forall x :: x in N ==> x.val == old(x.val).
    without PrefixFresh(N, k): 1 "not maintained" on IsList(r, …), on Distinct.
    without RevSnoc(N, k): 3 "not maintained" on IsList(r, …): on Distinct, the links and
      head == N[0].
    without the final assert: 3 postconditions on IsList(r, Rev(N)): on Distinct, the links
      and head == N[0].
*/

// BEGIN SPEC
method Reverse(head: LNode?, ghost N: seq<LNode>) returns (r: LNode?)
  requires IsList(head, N)
  modifies N
  ensures IsList(r, Rev(N))
  ensures forall x :: x in N ==> x.val == old(x.val)
// END SPEC
{
  r := null;
  var cur := head;
  ghost var k := 0;
  while cur != null
    invariant 0 <= k <= |N|
    invariant IsList(r, Rev(N[..k]))
    invariant IsList(cur, N[k..])
    invariant forall x :: x in N ==> x.val == old(x.val)
    decreases |N| - k
  {
    PrefixFresh(N, k);
    RevSnoc(N, k);
    var nxt := cur.next;
    cur.next := r;
    r := cur;
    cur := nxt;
    k := k + 1;
  }
  assert N[..k] == N;
}

// The Client reverses two lists and checks both: reversing one leaves the other alone, because
// Reverse may write only the nodes of its own N. The Rev asserts compute Rev on the literal
// lists, one level per assert.
// BEGIN SPEC
method Client()
{
  var b3 := new LNode(3, null);
  var b2 := new LNode(2, b3);
  var b1 := new LNode(1, b2);
  var s2 := new LNode(5, null);
  var s1 := new LNode(4, s2);
  assert Rev([b3]) == [b3];
  assert Rev([b2, b3]) == [b3, b2];
  assert Rev([b1, b2, b3]) == [b3, b2, b1];
  assert Rev([s2]) == [s2];
  assert Rev([s1, s2]) == [s2, s1];
  var rb := Reverse(b1, [b1, b2, b3]);
  var rs := Reverse(s1, [s1, s2]);
  assert IsList(rb, [b3, b2, b1]) && rb.val == 3 && b2.val == 2 && b1.val == 1;
  assert IsList(rs, [s2, s1]) && rs.val == 5 && s1.val == 4;
}
// END SPEC

// MILESTONE (optional: change or delete)
// Rev peels off the FIRST element, but the loop grows the prefix N[..k] at its END. This turns
// one into the other. Dafny does not prove it by itself: it needs an induction (R5), and R5's
// lemma is about s + [x], not s[..k + 1].
lemma RevSnoc<T>(s: seq<T>, k: int)
  requires 0 <= k < |s|
  ensures Rev(s[..k + 1]) == [s[k]] + Rev(s[..k])
{
  if k > 0 {
    assert s[..k + 1][1..] == s[1..][..k];
    assert s[..k][1..] == s[1..][..k - 1];
    RevSnoc(s[1..], k - 1);
  }
}

// Rev keeps exactly the elements of its argument. Dafny proves this by automatic induction, so
// the body is empty; but the fact is known only where the lemma is called (R6).
lemma RevMem<T>(s: seq<T>, x: T)
  ensures x in Rev(s) <==> x in s
{
}

// MILESTONE (optional: change or delete)
// Why the write cur.next := r (cur is N[k]) keeps the moved part a list: N[k] is none of its
// nodes. Its proof needs a fact about Rev's elements: state it as a lemma of your own (R6).
lemma PrefixFresh(N: seq<LNode>, k: int)
  requires Distinct(N) && 0 <= k < |N|
  ensures N[k] !in Rev(N[..k])
{
  RevMem(N[..k], N[k]);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two lists at every loop head: r, the first k nodes backwards, and cur, the rest. Describe
    both with IsList over ghost sequences, count the moved nodes with a ghost k, and restate
    the vals (R2, R3, W1). Dafny finds everything else except two sequence facts: the
    milestones (R5, R6, R1), and one extensionality assert after the loop (R4).
H2. Invariants: 0 <= k <= |N|, IsList(r, Rev(N[..k])), IsList(cur, N[k..]), the vals; and
    decreases |N| - k. Body: PrefixFresh(N, k); RevSnoc(N, k); then nxt, cur.next, r, cur,
    k. After the loop: assert N[..k] == N; (R4). RevSnoc: induction on k with the recursive
    call RevSnoc(s[1..], k - 1) and two slice asserts, one about s[..k + 1][1..] and one about
    s[..k][1..], each equal to a prefix of s[1..] (R5). (Or: R5's lemma for Rev, then
    assert s[..k + 1] == s[..k] + [s[k]].) PrefixFresh: call a lemma
    x in Rev(s) <==> x in s, which Dafny proves with an empty body (R6).
H3. while cur != null
      invariant 0 <= k <= |N|
      invariant IsList(r, Rev(N[..k]))
      invariant IsList(cur, N[k..])
      invariant forall x :: x in N ==> x.val == old(x.val)
      decreases |N| - k
    RevSnoc: if k > 0 { assert s[..k + 1][1..] == s[1..][..k];
                         assert s[..k][1..] == s[1..][..k - 1]; RevSnoc(s[1..], k - 1); }
    lemma RevMem<T>(s: seq<T>, x: T) ensures x in Rev(s) <==> x in s { }
    PrefixFresh: RevMem(N[..k], N[k]);
*/
