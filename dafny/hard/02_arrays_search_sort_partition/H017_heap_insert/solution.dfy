// H017 | Binary heap insert | 45-90 min | sift-up, "heap except at k" invariant, milestones
// GOAL
//   a[..n] is a max-heap stored in an array (parent of i is (i - 1) / 2). Insert x at
//   position n and sift it up so that a[..n + 1] is a max-heap holding the old elements plus x.
//   A quantifier over s[i] and its parent s[(i - 1) / 2] needs {:trigger s[i]}, as in IsHeap.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · HeapInsert
  1. Write x at position n. The slice a[..n + 1] is now old(a[..n]) + [x]; asserting that is
     cheap and helps keep the proof below within resources.
  2. A hole index k, starting at n, and one loop: while k > 0 and the parent (k - 1) / 2 holds
     a smaller value than k, swap k with its parent and move k up to it.                 R1, W1
  3. Four invariants:
       k stays in range:                   0 <= k <= n
       heap order except at k:             HeapExcept(a[..n + 1], k), the milestone      W1
       the elements are the old ones + x:  multiset(a[..n + 1]) == …                     R2
         (the second postcondition, kept by every pass)
       the part after n is untouched:      a[n + 1..] == old(a[n + 1..])                 R3
  4. In the body: p := (k - 1) / 2; a ghost snapshot s of a[..n + 1]; the swap; an assert that
     a[..n + 1] is s with its two updates (the form in SwapStep's ensures); then SwapStep(s, k),
     which moves the hole up to p; finally k := p.                               R4, R1, W2
  5. After the loop the negated guard says k == 0 or the edge into k is ordered: with
     HeapExcept, that is what HeapExceptDone needs. Call HeapExceptDone(a[..n + 1], k).     W1
  Milestones. HeapExcept is given. Dafny proves SwapStep and HeapExceptDone from it with an
  empty body { }; the lemmas matter because the method calls them on sequences.
  Checkpoints. Without any one of the HeapExcept, multiset or tail invariant, the step-4 assert,
  the SwapStep call or the HeapExceptDone call: one error, "Verification out of resource
  (HeapInsert)", not a named failure (see Traps). Without the step-1 assert alone, or the range
  invariant alone: it still verifies; without both: out of resource.
*/

// BEGIN SPEC
ghost predicate IsHeap(s: seq<int>)
{
  forall i {:trigger s[i]} :: 0 < i < |s| ==> s[(i - 1) / 2] >= s[i]
}

method HeapInsert(a: array<int>, n: int, x: int)
  requires 0 <= n < a.Length && IsHeap(a[..n])
  modifies a
  ensures IsHeap(a[..n + 1])
  ensures multiset(a[..n + 1]) == multiset(old(a[..n])) + multiset{x}
  ensures a[n + 1..] == old(a[n + 1..])
// END SPEC
{
  a[n] := x;
  assert a[..n + 1] == old(a[..n]) + [x];
  var k := n;
  while k > 0 && a[(k - 1) / 2] < a[k]
    invariant 0 <= k <= n
    invariant HeapExcept(a[..n + 1], k)
    invariant multiset(a[..n + 1]) == multiset(old(a[..n])) + multiset{x}
    invariant a[n + 1..] == old(a[n + 1..])
  {
    var p := (k - 1) / 2;
    ghost var s := a[..n + 1];
    a[k], a[p] := a[p], a[k];
    assert a[..n + 1] == s[k := s[p]][p := s[k]];
    SwapStep(s, k);
    k := p;
  }
  HeapExceptDone(a[..n + 1], k);
}

// MILESTONE (optional: change or delete; HeapExceptDone and SwapStep use HeapExcept)
// Heap order holds on every edge except (parent(k), k); and the grandparent edge is safe:
// the parent of k is >= every child of k.
ghost predicate HeapExcept(s: seq<int>, k: int)
  requires 0 <= k < |s|
{
  (forall i {:trigger s[i]} :: 0 < i < |s| && i != k ==> s[(i - 1) / 2] >= s[i]) &&
  (k > 0 ==> forall i {:trigger s[i]} :: 0 < i < |s| && (i - 1) / 2 == k ==> s[(k - 1) / 2] >= s[i])
}

// MILESTONE (optional: change or delete)
lemma HeapExceptDone(s: seq<int>, k: int)
  requires 0 <= k < |s| && HeapExcept(s, k)
  requires k == 0 || s[(k - 1) / 2] >= s[k]
  ensures IsHeap(s)
{
}

// MILESTONE (optional: change or delete)
// One sift-up step: swapping k with its (smaller) parent moves the "hole" up to the parent.
lemma SwapStep(s: seq<int>, k: int)
  requires 0 < k < |s| && HeapExcept(s, k) && s[(k - 1) / 2] < s[k]
  ensures HeapExcept(s[k := s[(k - 1) / 2]][(k - 1) / 2 := s[k]], (k - 1) / 2)
{
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Write x at position n first; the only possible violation is between n and its parent.
    Swap upwards while the parent is smaller (R1). W1 is the same loop on a sorted array.
H2. Loop invariant HeapExcept(a[..n + 1], k), the heap version of W1's SortedExcept. Also carry
    the multiset (R2) and the untouched tail a[n + 1..] (R3). In the body, call SwapStep on a
    ghost snapshot of the slice taken before the swap (R4, W2); after the loop, HeapExceptDone.
H3. (step: ghost var s := a[..n + 1]; swap; assert a[..n + 1] == s[k := s[p]][p := s[k]];
     SwapStep(s, k);)
    invariant 0 <= k <= n
    invariant HeapExcept(a[..n + 1], k)
    invariant multiset(a[..n + 1]) == multiset(old(a[..n])) + multiset{x}
    invariant a[n + 1..] == old(a[n + 1..])
*/
