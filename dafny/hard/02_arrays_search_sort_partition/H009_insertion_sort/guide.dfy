/* Guide for H009 (Insertion sort).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/02_arrays_search_sort_partition/H009_insertion_sort/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H009` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sorting, no sorted prefix).
Assumed: Dafny basics (methods, `requires`/`ensures`/`modifies`, `old`, loops with invariants,
arrays and slices).
*/
module H009Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Plain integer arrays. The properties are "b[0] is the largest of b[..i]" and "the element at
  // the moving position i is the largest so far": nothing is sorted here.

  // ==== Part R ===============================================================================

  // R1 · a method call `M(a, k);` changes the CONTEXT. The caller never sees M's body: M's
  // `requires` at the call become a goal, its `ensures` become known, and because M `modifies a`
  // every other fact about a's elements is forgotten. A helper method is a sealed box: whatever the
  // caller needs afterwards must be in its `ensures`.
  method R1_SetZero(a: array<int>, k: int)
    requires 0 <= k < a.Length
    modifies a
    ensures a[k] == 0                        // ◀ R1
  {
    a[k] := 0;
  }

  method R1_caller(a: array<int>)
    requires a.Length >= 2
    modifies a
    ensures a[0] == 0
  {
    R1_SetZero(a, 0);
    // ? assert a[0] == 0;
    // ? assert a[1] == old(a[1]);
  }

  // R2 · `multiset(b[..]) == multiset(old(b[..]))` says "b holds the same elements as at the start,
  // each as often": b is a permutation of its old contents. As a loop invariant J it changes the
  // GOAL LIST: the verifier proves J at entry, proves that one pass of the body keeps J, and proves
  // the code after the loop from J. A swap of two elements keeps it with no help; an overwrite does
  // not. Without the invariant, the loop forgets it, even though every pass only swaps.
  method R2_rotate(b: array<int>)
    requires b.Length > 0
    modifies b
    ensures multiset(b[..]) == multiset(old(b[..]))
  {
    for k := 0 to b.Length - 1
      invariant multiset(b[..]) == multiset(old(b[..]))      // ◀ R2
    {
      b[k], b[k + 1] := b[k + 1], b[k];
      // ? assert multiset(b[..]) == multiset(old(b[..]));
      // ? b[k] := b[k + 1];
    }
  }

  // R3 · the simultaneous assignment `a[p], a[q] := a[q], a[p];` changes the CONTEXT: both right
  // sides are read first, with the OLD values, then both elements are written. So it swaps.
  method R3_swap(a: array<int>, p: int, q: int)
    requires 0 <= p < a.Length && 0 <= q < a.Length
    modifies a
    ensures a[p] == old(a[q]) && a[q] == old(a[p])
  {
    a[p], a[q] := a[q], a[p];                // ◀ R3
  }

  // Two separate assignments are not a swap: the second one reads the element the first one wrote.
  method R3_sequential(a: array<int>, p: int, q: int)
    requires 0 <= p < a.Length && 0 <= q < a.Length && p != q
    modifies a
  {
    a[p] := a[q];
    a[q] := a[p];
    // ? assert a[q] == old(a[p]);
  }

  // R4 · a guard `while j > 0 && a[j - 1] > x` changes the CONTEXT twice. `&&` short-circuits, so
  // a[j - 1] is read only when j > 0 (the index is safe); and after the loop the negated guard,
  // `j == 0 || a[j - 1] <= x`, is known. Facts about j itself come from an invariant: the bound
  // `0 <= j <= a.Length` is the R4 step.
  method R4_scan(a: array<int>, x: int) returns (j: int)
    ensures 0 <= j <= a.Length
    ensures j == 0 || a[j - 1] <= x
  {
    j := a.Length;
    while j > 0 && a[j - 1] > x
      invariant 0 <= j <= a.Length           // ◀ R4
    {
      j := j - 1;
    }
    // ? assert j == 0 || a[j - 1] <= x;
    // ? var bad := a[j - 1] > x && j > 0;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: an outer loop that calls a helper with its own contract. The helper's
  // `requires` is the loop's property for i, its `ensures` the same property for i + 1, plus the
  // permutation fact; the loop's invariants are exactly those two facts.
  // PullMax(b, i): if b[i] beats b[0], swap them. Afterwards b[0] is the largest of b[..i + 1].
  method W1_PullMax(b: array<int>, i: int)
    requires 0 <= i < b.Length
    requires forall k :: 0 <= k < i ==> b[k] <= b[0]
    modifies b
    ensures forall k :: 0 <= k <= i ==> b[k] <= b[0]
    ensures multiset(b[..]) == multiset(old(b[..]))
  {
    if b[i] > b[0] {
      b[0], b[i] := b[i], b[0];
    }
  }

  method W1_MaxFirst(b: array<int>)
    requires b.Length > 0
    modifies b
    ensures forall k :: 0 <= k < b.Length ==> b[k] <= b[0]
    ensures multiset(b[..]) == multiset(old(b[..]))
  {
    for i := 0 to b.Length
      invariant forall k :: 0 <= k < i ==> b[k] <= b[0]      // ◀ W1
      invariant multiset(b[..]) == multiset(old(b[..]))      // ◀ W1
    {
      W1_PullMax(b, i);                                      // ◀ W1
    }
  }

  // W2 · R2 + R3: an invariant about a MOVING position. One bubble pass carries the largest element
  // rightwards; the invariant says the element at the moving position i is >= everything to its
  // left. The swap keeps both the invariant and the permutation fact.
  method W2_BubblePass(b: array<int>)
    requires b.Length > 0
    modifies b
    ensures forall k :: 0 <= k < b.Length ==> b[k] <= b[b.Length - 1]
    ensures multiset(b[..]) == multiset(old(b[..]))
  {
    for i := 0 to b.Length - 1
      invariant forall k :: 0 <= k <= i ==> b[k] <= b[i]     // ◀ W2
      invariant multiset(b[..]) == multiset(old(b[..]))      // ◀ W2
    {
      if b[i] > b[i + 1] {
        b[i], b[i + 1] := b[i + 1], b[i];                    // ◀ W2
      }
      // ? assert forall k :: 0 <= k <= i + 1 ==> b[k] <= b[i + 1];
    }
  }
}
