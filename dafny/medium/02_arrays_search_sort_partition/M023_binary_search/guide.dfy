/* Guide for M023 (Binary search).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/02_arrays_search_sort_partition/M023_binary_search/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M023` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no search for a key in a sorted
int array).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, arrays,
sequences and slices).
*/
module M023Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // The guide works on plain sequences s and arrays b; its "sorted" facts are written out inline
  // in each entry's `requires`, in the ALL-PAIRS form (every pair p < q is in order) or, as a
  // contrast, the ADJACENT form (each element is in order with the next one).

  // ==== Part R ===============================================================================

  // R1 · an all-pairs sorted precondition `requires forall p, q :: 0 <= p < q < |s| ==> s[p] <= s[q]`
  // changes the CONTEXT: for ANY two indices the verifier meets, it knows their elements are in
  // order. So one comparison at m settles a whole side: s[m] < x gives s[k] < x for every k <= m.
  lemma R1_cut(s: seq<int>, m: int, x: int)
    requires forall p, q :: 0 <= p < q < |s| ==> s[p] <= s[q]   // ◀ R1
    requires 0 <= m < |s| && s[m] < x
    ensures forall k :: 0 <= k <= m ==> s[k] < x
  {
    // ? assert s[0] <= s[m];
    // ? assert forall k :: m <= k < |s| ==> s[m] <= s[k];
  }

  // The adjacent form says the same thing, but the verifier cannot chain it over a distance
  // m by itself (that needs an induction). Prefer the all-pairs form in a precondition.
  lemma R1_adjacent(t: seq<int>, j: int)
    requires forall p :: 0 <= p < |t| - 1 ==> t[p] <= t[p + 1]
    requires 0 <= j < |t|
  {
    // ? assert t[0] <= t[j];
  }

  // R2 · a half-open window `lo, hi := 0, b.Length; while lo < hi` with the bounds invariant
  // `0 <= lo <= hi <= b.Length` changes the GOAL LIST (the three loop goals). The window [lo, hi)
  // holds the elements still in play: b[lo] and b[hi - 1] are safe to read inside the loop. After
  // the loop the guard is false and lo <= hi still holds, so lo == hi: the window is empty.
  method R2_window(b: array<int>) returns (lo: int, hi: int)
    ensures 0 <= lo == hi <= b.Length
  {
    lo, hi := 0, b.Length;
    while lo < hi
      invariant 0 <= lo <= hi <= b.Length   // ◀ R2
    {
      if b[lo] % 2 == 0 { lo := lo + 1; } else { hi := hi - 1; }
    }
    // ? assert lo == hi;
  }

  // R3 · the midpoint `mid := lo + (hi - lo) / 2` changes the CONTEXT: lo <= mid < hi, but only
  // when the window is NONEMPTY (lo < hi). Then both halves are smaller than the window:
  // [lo, mid) because mid < hi, and [mid + 1, hi) because mid + 1 > lo. [mid, hi) need not be:
  // when hi == lo + 1, mid == lo.
  method R3_mid(lo: int, hi: int) returns (mid: int)
    requires lo < hi                        // ◀ R3
    ensures lo <= mid < hi
  {
    mid := lo + (hi - lo) / 2;
    // ? assert mid - lo < hi - lo;
    // ? assert hi - (mid + 1) < hi - lo;
    // ? assert hi - mid < hi - lo;
  }

  // R4 · `decreases hi - lo` changes the GOAL LIST: every pass must make hi - lo smaller, and it
  // must not go below 0. For a guard `lo < hi` Dafny guesses this measure by itself. It cannot
  // guess when the guard is not a comparison, e.g. `while true` with a `break`, or a flag.
  // (`ghost var w` below records the width at the start of a pass; a ghost variable exists only
  // for the verifier and is erased from compiled code.)
  method R4_shrink(n: nat) returns (lo: int)
  {
    lo := 0;
    var hi := n;
    while true
      invariant 0 <= lo <= hi
      decreases hi - lo                     // ◀ R4
    {
      if lo >= hi { break; }
      ghost var w := hi - lo;
      var mid := lo + (hi - lo) / 2;
      if mid % 3 == 0 { lo := mid + 1; } else { hi := mid; }
      // ? assert hi - lo < w;
    }
  }

  // R5 · `return e;` inside a loop changes the GOAL LIST: at that point the method ends, so its
  // `ensures` must hold there (with the result equal to e), and the loop invariant is not
  // checked for that pass. Without the return, the pass goes on and must keep the invariant.
  method R5_return(b: array<int>) returns (r: int)
    ensures 0 <= r ==> r < b.Length && b[r] < 0
    ensures r < 0 ==> forall k :: 0 <= k < b.Length ==> b[k] >= 0
  {
    for i := 0 to b.Length
      invariant forall k :: 0 <= k < i ==> b[k] >= 0
    {
      if b[i] < 0 {
        // ? assert forall k :: 0 <= k <= i ==> b[k] >= 0;
        return i;                           // ◀ R5
      }
    }
    return -1;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: the first true entry of a monotone boolean array (once true, true to the
  // end). The window [lo, hi) is the part not yet decided:
  //   left of lo every entry is false, from hi on every entry is true (R2 window);
  //   one probe at mid decides a whole half because b is monotone (R1, in the all-pairs form);
  //   mid is inside the nonempty window, and both new windows are smaller (R3).
  method W1_first_true(b: array<bool>) returns (r: int)
    requires forall p, q :: 0 <= p < q < b.Length && b[p] ==> b[q]     // ◀ W1
    ensures 0 <= r <= b.Length
    ensures forall k :: 0 <= k < r ==> !b[k]
    ensures forall k :: r <= k < b.Length ==> b[k]
  {
    var lo, hi := 0, b.Length;
    while lo < hi
      invariant 0 <= lo <= hi <= b.Length
      invariant forall k :: 0 <= k < lo ==> !b[k]                      // ◀ W1
      invariant forall k :: hi <= k < b.Length ==> b[k]                // ◀ W1
    {
      var mid := lo + (hi - lo) / 2;
      if b[mid] { hi := mid; } else { lo := mid + 1; }
    }
    return lo;
  }

  // W2 · R2 + R5: look for x from BOTH ends of an unsorted array, one element per side and pass.
  //   the window [lo, hi) is what is left to look at: x is not left of lo and not from hi on;
  //   a hit returns at once (R5);
  //   after the loop lo == hi (R2), so the two sides cover the array, and `x !in b[..]` follows
  //   with no extra step: `x in b[..]` means "some index of b holds x".
  method W2_both_ends(b: array<int>, x: int) returns (r: int)
    ensures 0 <= r ==> r < b.Length && b[r] == x
    ensures r < 0 ==> x !in b[..]
  {
    var lo, hi := 0, b.Length;
    while lo < hi
      invariant 0 <= lo <= hi <= b.Length
      invariant forall k :: 0 <= k < lo ==> b[k] != x
      invariant forall k :: hi <= k < b.Length ==> b[k] != x           // ◀ W2
    {
      if b[lo] == x { return lo; }
      if b[hi - 1] == x { return hi - 1; }                             // ◀ W2
      lo := lo + 1;
      if lo < hi { hi := hi - 1; }
    }
    // ? assert forall k :: 0 <= k < b.Length ==> b[k] != x;
    return -1;
  }
}
