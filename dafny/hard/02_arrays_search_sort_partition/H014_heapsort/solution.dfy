// H014 | Heapsort | 90-120 min | binary heap in an array, sift-down, opaque predicate, local reveal, two-term trigger, ghost snapshot, lemma returns, multiset of a prefix, extraction loop, milestones [R22]
// GOAL
//   Sort the int array a in place by heapsort. The array is read as a binary tree: cell j > 0
//   has the parent Parent(j) = (j - 1) / 2, so the children of cell k are 2k + 1 and 2k + 2.
//   Heap(s, n) says the prefix s[0], …, s[n - 1] is a max-heap: no cell is bigger than its
//   parent. BuildHeap rearranges a into a heap. PopMax(a, e) moves the root, the largest of
//   a[0], …, a[e - 1], to position e - 1 and leaves a[0], …, a[e - 2] a heap. HeapSort calls
//   BuildHeap once, then PopMax for e = a.Length down to 2. Sorted(s) says s[p] <= s[q] for every
//   pair of positions p < q; multiset(x) == multiset(y) says x and y hold the same elements (a
//   permutation). Values are unbounded int. The check does not see that
//   HeapSort calls the other two: any correct in-place sort passes there. Heap's quantifier has the
//   two-term trigger {:trigger s[Parent(j)], s[j]}: the verifier uses the edge (Parent(j), j) only
//   where both cells are mentioned. The milestones give one decomposition; HeapExcept, HeapFrom and
//   the lemma SiftDone are given.
//
// GUIDE
//   Entries R1–R7, W1 and W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each method below has a SKELETON: the order in which those entries are used, by milestone.

/* SKELETON · BuildHeap
  The five milestones after HeapSort are one decomposition. HeapExcept, HeapFrom and the lemma
  SiftDone are given, complete (read their comments); every other lemma and method body is yours.
  This SKELETON covers SiftStep, SiftDown and BuildHeap, in that order. SiftDown is W1 on a tree.
  1. SiftStep: HeapExcept is opaque, so the body is `reveal HeapExcept();` (H007), as in the
     given SiftDone. Nothing else needs HeapExcept's body. Its first quantifier has Heap's
     two-term trigger; its second has the one-term trigger s[j] (read its comment).         R1
  2. SiftDown(a, lo, n). The exception k starts at lo.
     a. First line: turn the requires into the invariant at k = lo, with a reveal that stays
        local: assert HeapExcept(a[..], lo, lo, n) by { reveal HeapExcept(); }              R2
     b. One loop, while 2 * k + 1 < n (k has a child). Invariants, by role (any order works:
        none reads an index another one bounds):
          k stays in the range:             lo <= k < …
          heap order except below k:        HeapExcept(a[..], lo, k, n)
          the prefix is a permutation:      multiset(a[..n]) == …
          the cells outside [lo, n) stay:   forall i :: 0 <= i < lo || n <= i < a.Length ==> …
        No decreases: Dafny guesses n - (2 * k + 1) from the guard. The step k := c, with
        c = 2k + 1 or 2k + 2, makes it smaller by at least 2(k + 1), and k < c < n keeps the
        range.
     c. Body: c := 2 * k + 1 (the left child); if c + 1 < n and a[c + 1] > a[c], c := c + 1.
        If a[k] >= a[c]: SiftDone(a[..], lo, k, n); return;. Otherwise: ghost var s := a[..];
        swap a[k] and a[c] in one parallel assignment; SiftStep(s, lo, k, c, n); k := c.   R3, W1
     d. After the loop k has no child: SiftDone(a[..], lo, k, n) once more.                    W1
  3. BuildHeap: for i := a.Length / 2 downto 0. A cell has a child exactly when
     2i + 1 < a.Length, that is i < a.Length / 2, so the invariant holds on entry with nothing
     to prove. Invariants:
       the cells from i on are a heap:   HeapFrom(a[..], i, …)                                R4
       a is a permutation:               multiset(a[..]) == …
     Body: SiftDown(a, i, a.Length), with assert a[..a.Length] == a[..]; before AND after it
     (SiftDown speaks of a[..n], the invariant of a[..]; M020). After the loop, HeapFrom at
     i = 0 is Heap: no step.
  Checkpoints. In BuildHeap without either assert a[..a.Length] == a[..]: "this invariant could
  not be proved to be maintained by the loop", on the multiset invariant. In SiftDown without the
  step 2a assert: "this loop invariant could not be proved on entry", on the HeapExcept
  invariant. Without the SiftStep call: "this invariant could not be proved to be maintained by
  the loop", on the same invariant. Without the SiftDone before return: "a postcondition could
  not be proved on this return path", at the return, on ensures HeapFrom(a[..], lo, n); without
  the one after the loop: the same error at the while line. SiftStep without its reveal: the
  same postcondition error at the lemma's own {.
*/

// BEGIN SPEC
function Parent(j: int): int { (j - 1) / 2 }

ghost predicate Heap(s: seq<int>, n: int)
  requires 0 <= n <= |s|
{
  forall j {:trigger s[Parent(j)], s[j]} :: 0 < j < n ==> s[Parent(j)] >= s[j]
}

method BuildHeap(a: array<int>)
  modifies a
  ensures Heap(a[..], a.Length)
  ensures multiset(a[..]) == multiset(old(a[..]))
// END SPEC
{
  for i := a.Length / 2 downto 0
    invariant HeapFrom(a[..], i, a.Length)
    invariant multiset(a[..]) == multiset(old(a[..]))
  {
    assert a[..a.Length] == a[..];  // WHY: SiftDown's multiset speaks of a[..n], the invariant of a[..]
    SiftDown(a, i, a.Length);
    assert a[..a.Length] == a[..];  // WHY: the same, in the state after the call
  }
}

/* SKELETON · PopMax
  Milestones used here: RootMax, SwapRoot and PopTail, plus SiftDown.
  1. RootMax(s, n, i): if i > 0, call RootMax(s, n, Parent(i)). The recursion follows the parents
     up to 0 (M011). Its ensures at Parent(i) mentions s[Parent(i)], so Heap's edge fact at i
     has both of its trigger terms and fires.                                                 R1
  2. SwapRoot(s, e): w := s with cells 0 and e - 1 exchanged, then
     forall i | 0 <= i < e ensures s[i] <= s[0] { RootMax(s, e, i); }. The other ensures
     follow by themselves.
  3. PopMax's body:
     a. ghost var s := a[..]; then swap a[0] and a[e - 1] in one parallel assignment.
     b. If e > 1 (for e == 1 the swap is all there is, and SwapRoot requires 1 < e):
          ghost var w := SwapRoot(s, e);  The verifier sees a[..] == w by itself, through
          SwapRoot's first ensures (w == …): HeapFrom(w, 1, e - 1) is SiftDown's requires.  R5, R3
          SiftDown(a, 0, e - 1);
          PopTail(a[..], w, e - 1);  It carries the multiset and the bound from the prefix
          e - 1 to the prefix e.
  4. PopTail(u, w, n): split both prefixes, u[..n + 1] == u[..n] + [u[n]] and the same for w;
     then forall i | 0 <= i < n ensures u[i] <= u[n] { assert u[i] in multiset(u[..n]); }
     (H012's membership step: u[i] is then in w[..n], where every cell is <= w[n] == u[n]).  R6
  Checkpoints. Without if e > 1 (the three calls run for every e): "a precondition for this call
  could not be proved", at SwapRoot. Without SiftDown: "a postcondition could not be proved on
  this return path", at the if, on ensures Heap(a[..], e - 1). Without PopTail: the same error,
  on ensures forall k :: 0 <= k < e ==> a[k] <= a[e - 1]. In SwapRoot without the forall
  statement: the same error at SwapRoot's {, on its bound ensures. In RootMax without the
  recursive call: the same error, at the `if i > 0 {` line (its {), on s[0] >= s[i]. In PopTail
  without either split: the same error, on its multiset ensures; without the membership assert:
  "possible violation of postcondition of forall statement".
*/

// BEGIN SPEC
method PopMax(a: array<int>, e: int)
  requires 1 <= e <= a.Length && Heap(a[..], e)
  modifies a
  ensures a[e - 1] == old(a[0])
  ensures forall k :: 0 <= k < e ==> a[k] <= a[e - 1]
  ensures Heap(a[..], e - 1)
  ensures multiset(a[..e]) == multiset(old(a[..e]))
  ensures forall k :: e <= k < a.Length ==> a[k] == old(a[k])
// END SPEC
{
  ghost var s := a[..];
  a[0], a[e - 1] := a[e - 1], a[0];
  if e > 1 {  // WHY: SwapRoot requires 1 < e; for e == 1 the swap already meets every ensures
    ghost var w := SwapRoot(s, e);  // WHY: its ensures w == … makes HeapFrom(w, 1, e - 1) SiftDown's requires
    SiftDown(a, 0, e - 1);
    PopTail(a[..], w, e - 1);  // WHY: from the prefix e - 1 (SiftDown's multiset) to the prefix e
  }
}

/* SKELETON · HeapSort
  W2 with a max-heap in front of the done part: MinToEnd becomes PopMax, Desc becomes Sorted.
  1. BuildHeap(a); var e := a.Length; one loop, while e > 1.                                W2
  2. Five invariants, in this order:
       e in range, FIRST (Heap(a[..], e) requires e <= |a[..]|):  0 <= e <= …
       the front is a heap:                   Heap(a[..], e)
       the back is sorted:                    Sorted(a[e..])
       front <= back (the cross invariant):   forall p, q :: 0 <= p < e <= q < a.Length ==> …
       a is a permutation:                    multiset(a[..]) == …                           W2
  3. Body: ghost var b := a[..]; PopMax(a, e); then R7's three asserts (split a[..] at e, split
     b at e, equate a[e..] and b[e..]); e := e - 1. PopMax's ensures give the Heap invariant at
     e - 1, and they grow the back by one: the new a[e - 1] is old(a[0]), which the cross
     invariant at p = 0 puts below every later cell, and it is >= every cell before it.   R7, W2
  4. After the loop e is 0 or 1: Sorted(a[e..]) and the cross invariant give Sorted(a[..]) with no
     step.
  Checkpoints. With the range invariant after Heap(a[..], e): "function precondition could not
  be proved", on Heap(a[..], e) (related location: requires 0 <= n <= |s|). Without the cross
  invariant: "this invariant could not be proved to be maintained by the loop" on
  Sorted(a[e..]), plus "a postcondition could not be proved on this return path" on ensures
  Sorted(a[..]). Without assert a[..] == a[..e] + a[e..], or without assert b == b[..e] + b[e..]:
  the "maintained" error on the multiset invariant. Without assert a[e..] == b[e..]:
  "Verification out of resource (HeapSort)".
*/

// BEGIN SPEC
predicate Sorted(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j] }

method HeapSort(a: array<int>)
  modifies a
  ensures Sorted(a[..])
  ensures multiset(a[..]) == multiset(old(a[..]))
// END SPEC
{
  BuildHeap(a);
  var e := a.Length;
  while e > 1
    invariant 0 <= e <= a.Length  // WHY: first: Heap(a[..], e) requires e <= |a[..]|
    invariant Heap(a[..], e)
    invariant Sorted(a[e..])
    invariant forall p, q :: 0 <= p < e <= q < a.Length ==> a[p] <= a[q]  // WHY: makes the sorted back final
    invariant multiset(a[..]) == multiset(old(a[..]))
  {
    ghost var b := a[..];
    PopMax(a, e);
    assert a[..] == a[..e] + a[e..];  // WHY: PopMax's multiset is about a[..e]; split the whole array
    assert b == b[..e] + b[e..];
    assert a[e..] == b[e..];  // WHY: without it the method runs out of resource
    e := e - 1;
  }
}

// GIVEN (not milestones): HeapExcept, HeapFrom and the lemma SiftDone, all three complete.
// HeapExcept(s, lo, k, n), the sift-down invariant: inside the prefix s[..n], every edge
// (Parent(j), j) whose parent is at lo or later holds, except the edges from k down to its
// children; and the parent of k (if it is at lo or later) is >= every child of k. It is opaque:
// its body is known only after `reveal HeapExcept();`. Its first quantifier has Heap's two-term
// trigger; the second has the one-term trigger s[j], since s[j] is its only term that varies
// with j (Parent(k) does not depend on j).
opaque ghost predicate HeapExcept(s: seq<int>, lo: int, k: int, n: int)
  requires 0 <= n <= |s|
{
  (forall j {:trigger s[Parent(j)], s[j]} ::
     0 < j < n && lo <= Parent(j) && Parent(j) != k ==> s[Parent(j)] >= s[j]) &&
  (forall j {:trigger s[j]} ::
     0 < j < n && Parent(j) == k && 0 < k && lo <= Parent(k) ==> s[Parent(k)] >= s[j])
}

// HeapFrom(s, lo, n): every edge of the prefix s[..n] whose parent is at lo or later holds.
// HeapFrom(s, 0, n) is Heap(s, n). SiftDown makes the edges out of lo hold too.
ghost predicate HeapFrom(s: seq<int>, lo: int, n: int)
  requires 0 <= n <= |s|
{
  forall j {:trigger s[Parent(j)], s[j]} :: 0 < j < n && lo <= Parent(j) ==> s[Parent(j)] >= s[j]
}

// The last sift-down step: once k is >= its children (or has none), there is no exception left.
lemma SiftDone(s: seq<int>, lo: int, k: int, n: int)
  requires 0 <= lo <= k && 0 <= n <= |s| && HeapExcept(s, lo, k, n)
  requires 2 * k + 1 < n ==> s[k] >= s[2 * k + 1]
  requires 2 * k + 2 < n ==> s[k] >= s[2 * k + 2]
  ensures HeapFrom(s, lo, n)
{
  reveal HeapExcept();
}

// MILESTONE (optional: change or delete)
// One sift-down step: swapping k with its larger child c (bigger than k) moves the exception to c.
lemma SiftStep(s: seq<int>, lo: int, k: int, c: int, n: int)
  requires 0 <= lo <= k && 0 <= n <= |s| && HeapExcept(s, lo, k, n)
  requires c == 2 * k + 1 || c == 2 * k + 2
  requires c < n && s[c] > s[k]
  requires 2 * k + 1 < n ==> s[c] >= s[2 * k + 1]
  requires 2 * k + 2 < n ==> s[c] >= s[2 * k + 2]
  ensures HeapExcept(s[k := s[c]][c := s[k]], lo, c, n)
{
  reveal HeapExcept();
}

// MILESTONE (optional: change or delete)
// Sift-down: only the edges out of lo may fail (lo may be smaller than a child); push the value
// at lo down until they hold.
method SiftDown(a: array<int>, lo: int, n: int)
  requires 0 <= lo < n <= a.Length && HeapFrom(a[..], lo + 1, n)
  modifies a
  ensures HeapFrom(a[..], lo, n)
  ensures multiset(a[..n]) == multiset(old(a[..n]))
  ensures forall i :: 0 <= i < lo || n <= i < a.Length ==> a[i] == old(a[i])
{
  assert HeapExcept(a[..], lo, lo, n) by { reveal HeapExcept(); }  // WHY: a plain reveal would leak into the loop
  var k := lo;
  while 2 * k + 1 < n
    invariant lo <= k < n
    invariant HeapExcept(a[..], lo, k, n)
    invariant multiset(a[..n]) == multiset(old(a[..n]))
    invariant forall i :: 0 <= i < lo || n <= i < a.Length ==> a[i] == old(a[i])
  {
    var c := 2 * k + 1;
    if c + 1 < n && a[c + 1] > a[c] {
      c := c + 1;
    }
    if a[k] >= a[c] {
      SiftDone(a[..], lo, k, n);  // WHY: at a return the ensures are goals, the invariant is not
      return;
    }
    ghost var s := a[..];
    a[k], a[c] := a[c], a[k];
    SiftStep(s, lo, k, c, n);  // WHY: HeapExcept is opaque; the lemma carries it across the swap
    k := c;
  }
  SiftDone(a[..], lo, k, n);  // WHY: the other way out: k has no child
}

// MILESTONE (optional: change or delete)
// In a heap the root is the largest: follow the parents from i up to 0.
lemma RootMax(s: seq<int>, n: int, i: int)
  requires 0 <= i < n <= |s| && Heap(s, n)
  ensures s[0] >= s[i]
{
  if i > 0 {
    RootMax(s, n, Parent(i));  // WHY: its ensures mentions s[Parent(i)], so the edge at i fires
  }
}

// MILESTONE (optional: change or delete)
// w is s with the root and the last heap cell swapped: below the root w is still a heap, and every
// cell of w[..e - 1] is at most w[e - 1], the old root.
lemma SwapRoot(s: seq<int>, e: int) returns (w: seq<int>)
  requires 1 < e <= |s| && Heap(s, e)
  ensures w == s[0 := s[e - 1]][e - 1 := s[0]]
  ensures HeapFrom(w, 1, e - 1)
  ensures forall i :: 0 <= i < e - 1 ==> w[i] <= w[e - 1]
  ensures multiset(w[..e]) == multiset(s[..e])
{
  w := s[0 := s[e - 1]][e - 1 := s[0]];
  forall i | 0 <= i < e ensures s[i] <= s[0] {
    RootMax(s, e, i);
  }
}

// MILESTONE (optional: change or delete)
// After the sift-down: u (the array now) permutes w (the array after the swap) below n and agrees
// with it at n. Then the prefixes up to n + 1 are permutations, and u[n] is still the largest.
lemma PopTail(u: seq<int>, w: seq<int>, n: int)
  requires 0 <= n < |u| && n < |w|
  requires multiset(u[..n]) == multiset(w[..n]) && u[n] == w[n]
  requires forall i :: 0 <= i < n ==> w[i] <= w[n]
  ensures multiset(u[..n + 1]) == multiset(w[..n + 1])
  ensures forall i :: 0 <= i <= n ==> u[i] <= u[n]
{
  assert u[..n + 1] == u[..n] + [u[n]];  // WHY: the multiset of + needs the + written down
  assert w[..n + 1] == w[..n] + [w[n]];
  forall i | 0 <= i < n ensures u[i] <= u[n] {
    assert u[i] in multiset(u[..n]);  // WHY: then u[i] is in w[..n], where every cell is <= w[n]
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Heapsort builds a max-heap, then repeatedly swaps the root (the largest) to the end of the
    heap and repairs what is left. The repair is sift-down: an exception k moves down, swapping
    with its larger child, until k is >= its children. That is W1 on a tree, and HeapExcept is
    its "except at k" invariant. The extraction loop is W2 with a heap in front.
H2. SiftDown: start with R2's local reveal; invariants HeapExcept, the multiset of a[..n] and the
    frame; a snapshot before each swap and SiftStep on it (R3); SiftDone before the return and
    after the loop. BuildHeap counts down (R4). PopMax: snapshot, swap, then SwapRoot (R5),
    SiftDown(a, 0, e - 1) and PopTail (R6). HeapSort: W2's invariants plus Heap(a[..], e), and
    R7's three asserts.
H3. SiftDown:  assert HeapExcept(a[..], lo, lo, n) by { reveal HeapExcept(); }
               ghost var s := a[..]; a[k], a[c] := a[c], a[k]; SiftStep(s, lo, k, c, n); k := c;
    PopMax:    ghost var s := a[..]; a[0], a[e - 1] := a[e - 1], a[0];
               if e > 1 { ghost var w := SwapRoot(s, e); SiftDown(a, 0, e - 1);
                          PopTail(a[..], w, e - 1); }
    HeapSort:  invariant 0 <= e <= a.Length
               invariant Heap(a[..], e)
               invariant Sorted(a[e..])
               invariant forall p, q :: 0 <= p < e <= q < a.Length ==> a[p] <= a[q]
               invariant multiset(a[..]) == multiset(old(a[..]))
*/
