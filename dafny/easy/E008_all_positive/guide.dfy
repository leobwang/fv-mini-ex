/* Guide for E008 (All positive).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E008_all_positive/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E008` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no "all positive").
Assumed: Dafny basics (methods, `requires`/`ensures`, assignments, `if`).
*/
module E008Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None: every entry works on a plain `array<int>` a, with properties such as "even" or
  // "different from key" in place of the exercise's.

  // ==== Part R ===============================================================================

  // R1 · reading `a[i]` changes the GOAL: before the read it must prove 0 <= i < a.Length (the
  // index is in range). `a.Length` is the number of elements, indices run from 0 to a.Length - 1. `array<int>` is never null in Dafny 4
  // (the nullable type is `array?<int>`), so a.Length can always be read.
  method R1_index(a: array<int>, i: int) returns (x: int)
    requires 0 <= i < a.Length   // ◀ R1
  {
    // ? assert a.Length >= 1;
    x := a[i];
  }

  // R2 · `while i < n invariant 0 <= i <= n { … }` changes the GOAL LIST: the invariant must hold
  // before the loop and be kept by one pass of the body (assuming it and the guard i < n). After
  // the loop the verifier knows only the invariant and the negated guard, here 0 <= i <= n and
  // !(i < n), so i == n. Without the invariant it keeps only simple facts it infers itself, such
  // as 0 <= i for a counter that starts at 0 and only grows (so a[i] below still verifies);
  // i <= n is lost, and with it i == n.
  method R2_while(a: array<int>) returns (i: int)
    ensures i == a.Length
  {
    i := 0;
    while i < a.Length
      invariant 0 <= i <= a.Length   // ◀ R2
    {
      // ? assert i < a.Length;
      var x := a[i];
      i := i + 1;
    }
    // ? assert !(i < a.Length);
  }

  // R3 · a bounded quantifier `forall j :: 0 <= j < k ==> P(a[j])` ("every element of the prefix
  // a[0..k) has P") changes the CONTEXT: the verifier uses it at any index it meets. To prove it
  // for the longer prefix (k to k + 1), it needs P(a[k]) as well: that is how a loop keeps such
  // an invariant. Write `==>`, not `&&`: the range guards the body.
  method R3_forall(a: array<int>, k: int)
    requires 0 <= k < a.Length
    requires forall j :: 0 <= j < k ==> a[j] % 2 == 0
    requires a[k] % 2 == 0          // ◀ R3
    ensures forall j :: 0 <= j < k + 1 ==> a[j] % 2 == 0
  {
    // ? assert 0 < k ==> a[k - 1] % 2 == 0;
    // ? assert forall j :: 0 <= j < k && a[j] % 2 == 0;
  }

  // R4 · `if c { return e; }` changes the CONTEXT: after it the verifier knows !c, because the
  // paths where c holds have left. `return e;` sets the out-parameter to e and leaves the method
  // at once; every `ensures` is proved on that path, with what is known there.
  method R4_return(x: int) returns (r: int)
    ensures r >= 0
  {
    if x < 0 { return 0; }   // ◀ R4
    // ? assert x >= 0;
    r := x;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R4: does a contain key? Scan left to right and return true at the first
  // match. Invariant: the bound (R2), and "no element scanned so far is key" (R3). In the body,
  // after the early return (R4) a[i] != key is known, which grows that prefix by one (R3).
  // At the end, i == a.Length, so the prefix is the whole array.
  method W1_contains(a: array<int>, key: int) returns (r: bool)
    ensures r <==> exists j :: 0 <= j < a.Length && a[j] == key
  {
    var i := 0;
    while i < a.Length
      invariant 0 <= i <= a.Length                       // ◀ W1
      invariant forall j :: 0 <= j < i ==> a[j] != key    // ◀ W1
    {
      if a[i] == key { return true; }                     // ◀ W1
      // ? assert a[i] != key;
      i := i + 1;
    }
    // ? assert i == a.Length;
    // ? assert forall j :: 0 <= j < a.Length ==> a[j] != key;
    return false;
  }
}
