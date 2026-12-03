/* Guide for M014 (Linear search).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/02_arrays_search_sort_partition/M014_linear_search/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M014` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no key, no index result).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops, arrays, sequences and slices).
*/
module M014Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Plain arrays and sequences of ints. The questions asked about them are a running maximum and
  // "is every element below a threshold t?", never "where is a given value?".

  // ==== Part R ===============================================================================

  // R1 · `invariant 0 <= i <= n` on a `while i < n` loop changes the CONTEXT after the loop.
  // After a `while` loop the verifier knows only the invariants and the negated guard `i >= n`.
  // The upper bound `i <= n` turns that into `i == n`, so the other invariants can be read at n.
  // It also keeps `a[j]` with `j < i` inside the array when a later invariant mentions it (W1).
  method R1_bound(n: nat) returns (c: int)
    ensures c == 2 * n
  {
    c := 0;
    var i := 0;
    while i < n
      invariant 0 <= i <= n     // ◀ R1
      invariant c == 2 * i
    {
      // ? assert i < n;
      c := c + 2;
      i := i + 1;
    }
    // ? assert i >= n;
    // ? assert i == n;
  }

  // R2 · the invariant `forall j :: 0 <= j < i ==> P(a[j])` changes the GOAL LIST: it is a claim
  // about the part already scanned, a[..i] (indices 0 to i - 1). It must hold at the start (when i
  // starts at 0, nothing is scanned yet; here i starts at 1 and it holds because m starts as a[0]),
  // one pass of the body must extend it to j == i, and after the loop (i == a.Length, R1) it is the
  // same claim about the whole array. Here P(x) is `x <= m` for a running maximum m.
  method R2_max(a: array<int>) returns (m: int)
    requires a.Length > 0
    ensures forall j :: 0 <= j < a.Length ==> a[j] <= m
  {
    m := a[0];
    var i := 1;
    while i < a.Length
      invariant 1 <= i <= a.Length
      invariant forall j :: 0 <= j < i ==> a[j] <= m   // ◀ R2
    {
      // ? assert a[i] <= m;
      if a[i] > m { m := a[i]; }
      // ? assert forall j :: 0 <= j <= i ==> a[j] <= m;
      i := i + 1;
    }
  }

  // R3 · `return e;` inside a loop changes the GOAL LIST. At that `return` the verifier proves the
  // postconditions from what it knows right there: the invariants, the loop guard and the `if`
  // condition; it does not check the invariants on that path. The code AFTER the `if` knows the
  // condition is false, and that is what keeps a "nothing bad so far" invariant (R2) true.
  method R3_return(s: seq<int>, t: int) returns (b: bool)
    ensures b ==> forall j :: 0 <= j < |s| ==> s[j] < t
  {
    var i := 0;
    while i < |s|
      invariant 0 <= i <= |s|
      invariant forall j :: 0 <= j < i ==> s[j] < t
    {
      if s[i] >= t {
        // ? assert forall j :: 0 <= j < i ==> s[j] < t;
        return false;           // ◀ R3
      }
      // ? assert s[i] < t;
      i := i + 1;
    }
    return true;
  }

  // R4 · `x in s` / `x !in s` (membership; for an array, s is `a[..]`) changes the CONTEXT: once
  // `forall j :: 0 <= j < |s| ==> s[j] != x` is known, `x !in s` is known too, and the other way
  // round. Here the forall is the known fact (the step).
  method R4_member(a: array<int>, x: int)
    requires forall j :: 0 <= j < a.Length ==> a[j] != x   // ◀ R4
    ensures x !in a[..]
  {
    // ? assert a.Length > 0 ==> a[0] != x;
    // ? assert forall k :: 0 <= k < |a[..]| ==> a[..][k] != x;
    // ? assert a.Length > 0 ==> x !in a[1..];
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R4: is every element of a below t? Answer true or false, and when true,
  // say that t itself does not occur.
  //   loop over i with the bound invariant (R1); the scanned part is all below t (R2);
  //   at the first element >= t, return false at once (R3);
  //   after the loop, the R2 invariant at i == a.Length gives both postconditions (R4 for the `!in`).
  method W1_all_below(a: array<int>, t: int) returns (b: bool)
    ensures b <==> forall j :: 0 <= j < a.Length ==> a[j] < t
    ensures b ==> t !in a[..]
  {
    var i := 0;
    while i < a.Length
      invariant 0 <= i <= a.Length                       // ◀ W1
      invariant forall j :: 0 <= j < i ==> a[j] < t      // ◀ W1
    {
      if a[i] >= t {
        return false;                                    // ◀ W1
      }
      i := i + 1;
    }
    // ? assert t !in a[..];
    return true;
  }
}
