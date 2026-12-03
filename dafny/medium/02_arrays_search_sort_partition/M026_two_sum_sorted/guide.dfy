/* Guide for M026 (Two-sum on a sorted array).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/02_arrays_search_sort_partition/M026_two_sum_sorted/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M026` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (two arrays, no sums).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, arrays,
`forall` in specifications).
*/
module M026Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Plain integer arrays b and c. Where an entry needs b or c sorted, it says so in a `requires`:
  // `forall x, y :: 0 <= x < y < c.Length ==> c[x] <= c[y]` (every earlier element is <= every
  // later one).

  // ==== Part R ===============================================================================

  // R1 · `return e1, e2;` changes the GOAL LIST: it assigns the out-parameters in the order they
  // are declared (here found := e1, k := e2) and leaves the method at once, so the postconditions
  // must hold right there, with those values. Inside a loop it also ends the loop: the invariant
  // need not be kept by a pass that returns.
  method R1_first_neg(b: array<int>) returns (found: bool, k: int)
    ensures found ==> 0 <= k < b.Length && b[k] < 0
    ensures !found ==> forall x :: 0 <= x < b.Length ==> b[x] >= 0
  {
    for i := 0 to b.Length
      invariant forall x :: 0 <= x < i ==> b[x] >= 0
    {
      if b[i] < 0 {
        // ? return true, i + 1;
        return true, i;           // ◀ R1
      }
    }
    return false, 0;
  }

  // R2 · two pointers `lo, hi` moving inward in `while lo < hi` change the GOAL LIST: one goal per
  // array access b[lo], b[hi] (each index in bounds), and the code after the loop knows only the
  // invariants and `lo >= hi`. The bounds invariant keeps both pointers inside the array; with
  // `lo <= hi` as well, the loop ends with lo == hi. (Dafny works out `0 <= lo` by itself for a
  // counter that starts at 0 and only goes up; write it anyway.)
  method R2_window(b: array<int>) returns (m: int)
    requires b.Length > 0
    ensures 0 <= m < b.Length
  {
    var lo, hi := 0, b.Length - 1;
    while lo < hi
      invariant 0 <= lo
      invariant hi < b.Length     // ◀ R2
      invariant lo <= hi          // ◀ R2
    {
      // ? assert 0 <= lo < hi < b.Length;
      if b[lo] <= b[hi] { lo := lo + 1; } else { hi := hi - 1; }
    }
    // ? assert lo == hi;
    m := lo;
  }

  // R3 · an elimination invariant `forall x :: … && (x < lo || x > hi) ==> Done(x)` changes the
  // GOAL LIST: it says "every index outside the window [lo, hi] is already dealt with". Each move
  // of a pointer drops one index out of the window, so the body must show that index is done.
  // When the loop ends the window is (at most) one index, and "outside" covers everything else.
  // Here: the two-pointer maximum. An index left behind is <= one of the two ends still inside.
  method R3_max(b: array<int>) returns (m: int)
    requires b.Length > 0
    ensures 0 <= m < b.Length
    ensures forall x :: 0 <= x < b.Length ==> b[x] <= b[m]
  {
    var lo, hi := 0, b.Length - 1;
    while lo < hi
      invariant 0 <= lo <= hi < b.Length
      invariant forall x :: 0 <= x < b.Length && (x < lo || x > hi) ==> b[x] <= b[lo] || b[x] <= b[hi]   // ◀ R3
    {
      if b[lo] <= b[hi] { lo := lo + 1; } else { hi := hi - 1; }
    }
    // ? assert forall x :: 0 <= x < b.Length && x != lo ==> b[x] <= b[lo];
    m := lo;
  }

  // R4 · a sortedness `requires` (a `forall` over pairs x < y) changes the CONTEXT: the verifier
  // may use c[x] <= c[y] for any two indices it sees. That is what rules out a whole row at once:
  // if v < c[j], then v differs from c[j] and from every later element, because those are >= c[j].
  // The pair x < y is strict; y == j is covered by v < c[j] itself.
  lemma R4_row(c: array<int>, v: int, j: int)
    requires forall x, y :: 0 <= x < y < c.Length ==> c[x] <= c[y]   // ◀ R4
    requires 0 <= j < c.Length && v < c[j]
    ensures forall y :: j <= y < c.Length ==> v != c[y]
  {
    // ? assert forall y :: j < y < c.Length ==> c[j] <= c[y];
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4 + R1: a common element of two sorted arrays, with one pointer in each.
  //   pointers: i in b, j in c, both start at 0 and only move forward (R2);
  //   invariant: every pair (x, y) with x < i or y < j is ruled out (R3, over pairs);
  //   body: equal → return all three outputs at once (R1); b[i] < c[j] → b[i] is smaller than
  //   c[j] and every later element of c, so the row of i is ruled out and i moves (R4);
  //   otherwise the same for c[j] and j;
  //   after the loop: one pointer is at the end, so every pair has x < i or y < j.
  method W1_common(b: array<int>, c: array<int>) returns (found: bool, p: int, q: int)
    requires forall x, y :: 0 <= x < y < b.Length ==> b[x] <= b[y]   // ◀ W1
    requires forall x, y :: 0 <= x < y < c.Length ==> c[x] <= c[y]   // ◀ W1
    ensures found ==> 0 <= p < b.Length && 0 <= q < c.Length && b[p] == c[q]
    ensures !found ==> forall x, y :: 0 <= x < b.Length && 0 <= y < c.Length ==> b[x] != c[y]
  {
    var i, j := 0, 0;
    while i < b.Length && j < c.Length
      invariant 0 <= i <= b.Length && 0 <= j <= c.Length
      invariant forall x, y :: 0 <= x < b.Length && 0 <= y < c.Length && (x < i || y < j) ==> b[x] != c[y]   // ◀ W1
    {
      if b[i] == c[j] {
        return true, i, j;
      } else if b[i] < c[j] {
        // ? assert forall y :: 0 <= y < c.Length ==> b[i] != c[y];
        i := i + 1;
      } else {
        j := j + 1;
      }
    }
    // ? assert i == b.Length || j == c.Length;
    return false, 0, 0;
  }
}
