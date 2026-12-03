// M011 | Heap check: matching loops | 15-20 min | matching loop, explicit trigger, loop invariant, early return, lemma recursion on a parent index, forall statement
// GOAL
//   s is a max-heap (IsHeap(s)) when no element is bigger than its parent: the parent of index
//   i > 0 is (i - 1) / 2, so s[0] is the root and s[1], s[2] are its children. Implement CheckHeap:
//   it returns true exactly when the array a, read as the sequence a[..], is a heap. Then prove
//   RootMax: in a non-empty heap the root s[0] is >= every element. A quantifier that mentions
//   both a[k] and a[(k - 1) / 2] makes Dafny warn that it "may introduce matching loops", and
//   warnings are errors here: every such quantifier you write needs an explicit {:trigger …},
//   as IsHeap has.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment. R2–R4 and W1: toggle the step, see the
//   error it fixes. R1 has probes only: what it fixes is a warning, which has no step to toggle.
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method and the lemma below each have a SKELETON: the order in which those entries are used.

/* SKELETON · CheckHeap
  1. One loop over every index, for i := 0 to a.Length. An index i > 0 whose parent holds a
     smaller value is a counterexample: return false right there. After the loop, return true.
     The early return needs no help: the test mentions a[i], which fires IsHeap at i.        R2
  2. After the loop the verifier knows only what an invariant says. Invariant: every index
     scanned so far is at most its parent. It is IsHeap's body over a, with the bound |s|
     replaced by i:  forall k … :: 0 < k < i ==> …                                       R2, W1
  3. That quantifier mentions a[k] and a[(k - 1) / 2], so Dafny warns about a matching loop.
     Choose the trigger yourself: {:trigger …} right after forall k, with the term IsHeap
     uses (as in W1).                                                                    R1, W1
  Checkpoints. Steps 1–2 without the trigger: the warning "Triggers were added to this
  quantifier that may introduce matching loops", pointing at the forall of the invariant, then
  "Compilation failed because warnings were found and --allow-warnings is false" (no error is
  reported: everything else verifies). Steps 1 and 3 without the invariant: "a postcondition
  could not be proved on this return path", at the final return true (related location: the
  ensures).
*/

// BEGIN SPEC
ghost predicate IsHeap(s: seq<int>)
{
  forall i {:trigger s[i]} :: 0 < i < |s| ==> s[(i - 1) / 2] >= s[i]
}

method CheckHeap(a: array<int>) returns (b: bool)
  ensures b <==> IsHeap(a[..])
// END SPEC
{
  for i := 0 to a.Length
    // WHY: a[k] and a[(k - 1) / 2] form a matching loop; the explicit trigger accepts it knowingly
    invariant forall k {:trigger a[k]} :: 0 < k < i ==> a[(k - 1) / 2] >= a[k]
  {
    if i > 0 && a[(i - 1) / 2] < a[i] {
      return false;
    }
  }
  return true;
}

/* SKELETON · RootMax
  1. For a fixed index the verifier needs no help: s[0] >= s[6] follows from the matching loop
     itself, which chains IsHeap's instances 6 -> 2 -> 0 (as in R1). For an arbitrary index i
     the chain has unknown length: that is an induction. Write a helper lemma outside the spec:
     the same requires plus 0 <= i < |s|, and ensures s[0] >= s[i] for that one i.            R3
  2. The helper's body: when i > 0, IsHeap at i gives "s[i] is at most its parent"; the
     induction hypothesis is the helper called at the parent index (i - 1) / 2. Dafny accepts
     that this terminates with no decreases clause: the parent index is smaller.            R3
  3. RootMax: a forall statement over every i in range, whose block calls the helper at i.   R4
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", on
  RootMax's ensures. The helper without its recursive call: the same error, on the helper's
  ensures. The forall statement with an empty block: "Verification out of resource (RootMax)",
  at RootMax, not a named error: the matching loop keeps unrolling the chain from an index it
  cannot pin down (as in R4).
*/

// BEGIN SPEC
lemma RootMax(s: seq<int>)
  requires IsHeap(s) && |s| > 0
  ensures forall i {:trigger s[i]} :: 0 <= i < |s| ==> s[0] >= s[i]
// END SPEC
{
  forall i | 0 <= i < |s|
    ensures s[0] >= s[i]
  {
    Up(s, i);
  }
}

// s[0] >= s[i] for one index i, by induction along the path from i up to the root.
lemma Up(s: seq<int>, i: int)
  requires IsHeap(s) && 0 <= i < |s|
  ensures s[0] >= s[i]
{
  if i > 0 {
    Up(s, (i - 1) / 2);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. CheckHeap: what must the loop remember about the indices it has already scanned, and which
    term should make that fact fire (R1)? RootMax: the path from i up to the root has no fixed
    length, so no chain of asserts covers every i (R3).
H2. CheckHeap is W1 with the heap's parent (i - 1) / 2 and >= in place of W1's order. RootMax is
    R3 + R4: a helper lemma that recurses on the parent index, called for every i by a forall
    statement.
H3. invariant forall k {:trigger a[k]} :: 0 < k < i ==> a[(k - 1) / 2] >= a[k]
    lemma Up(s: seq<int>, i: int) requires IsHeap(s) && 0 <= i < |s| ensures s[0] >= s[i]
      (body: if i > 0 { Up(s, (i - 1) / 2); })
*/
