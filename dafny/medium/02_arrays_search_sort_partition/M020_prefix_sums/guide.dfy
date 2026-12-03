/* Guide for M020 (Prefix sums).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/02_arrays_search_sort_partition/M020_prefix_sums/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M020` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sums, no prefix array).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops, arrays, sequences and slices).
*/
module M020Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Count(s) = how many elements of s are even. Like most recursive spec functions on sequences, it
  // peels off the LAST element: Count(s) is defined from Count(s[..|s| - 1]). It is a ghost
  // function, like the exercise's Sum: specs, invariants and asserts may use it, code may not, so
  // W1 computes its count in a variable and only the invariant mentions Count.
  ghost function Count(s: seq<int>): nat {
    if |s| == 0 then 0 else Count(s[..|s| - 1]) + (if s[|s| - 1] % 2 == 0 then 1 else 0)
  }

  // ==== Part R ===============================================================================

  // R1 · `b := new int[n]` changes the CONTEXT: afterwards the verifier knows b.Length == n,
  // fresh(b) (b did not exist when the method started), and therefore b != every array the method
  // was given. A method may write the elements of an array it allocated without a `modifies` clause.
  method R1_new(a: array<int>, n: nat) returns (b: array<int>)
    ensures fresh(b) && b.Length == n
  {
    b := new int[n];
    // ? assert b.Length == n;
    // ? assert b != a;
  }

  // R2 · `for i := lo to hi` with `invariant J` changes the GOAL LIST. The verifier knows
  // lo <= i < hi in the body by itself, and proves three things: J at i = lo, J kept by one pass of
  // the body (from i to i + 1), and the code after the loop from J at i = hi. Without J it forgets
  // everything the loop changed. (`i` exists only inside the loop.)
  method R2_for(n: nat) returns (c: nat)
    ensures c == n
  {
    c := 0;
    for i := 0 to n
      invariant c == i          // ◀ R2
    {
      // ? assert 0 <= i < n;
      c := c + 1;
    }
  }

  // R3 · `assert s[..k + 1][..k] == s[..k];` changes the CONTEXT. To unfold Count(s[..k + 1]) one
  // element, the verifier needs "s[..k + 1] without its last element is s[..k]". It does not see
  // that by itself: the assert makes it compare the two sequences element by element
  // (extensionality), and afterwards Count(s[..k + 1]) unfolds to Count(s[..k]) + (last element).
  lemma R3_unfold(s: seq<int>, k: nat)
    requires k < |s|
    ensures Count(s[..k + 1]) == Count(s[..k]) + (if s[k] % 2 == 0 then 1 else 0)
  {
    assert s[..k + 1][..k] == s[..k];   // ◀ R3
  }

  // R4 · writing `b[j] := v` changes the CONTEXT: b[j] == v, and every other element of b keeps its
  // value. So a loop that fills b keeps the invariant "every entry already written is right":
  // `forall k :: 0 <= k < i ==> b[k] == F(k)` holds at i = 0 (nothing written yet) and is kept by
  // writing entry i.
  method R4_fill(n: nat) returns (b: array<int>)
    ensures b.Length == n
    ensures forall k :: 0 <= k < n ==> b[k] == 3 * k
  {
    b := new int[n];
    for i := 0 to n
      invariant forall k :: 0 <= k < i ==> b[k] == 3 * k   // ◀ R4
    {
      b[i] := 3 * i;
      // ? assert b[i] == 3 * i;
    }
  }

  // R5 · aliasing. Writing b changes no other array only when the verifier knows the arrays are
  // different. For two parameters you must say so (`requires a != b`); for an array from `new`
  // the verifier knows it already (R1).
  method R5_alias(a: array<int>, b: array<int>)
    requires a.Length > 0 && b.Length > 0
    requires a != b             // ◀ R5
    modifies b
    ensures a[0] == old(a[0])
  {
    b[0] := 7;
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: count the even elements of an array, keeping a running count.
  //   invariant: c counts the part already scanned (R2);
  //   in the body: unfold Count one element before adding (R3);
  //   after the loop: the scanned part a[..a.Length] is the whole array (R3 again).
  method W1_count_evens(a: array<int>) returns (c: nat)
    ensures c == Count(a[..])
  {
    c := 0;
    for i := 0 to a.Length
      invariant c == Count(a[..i])                // ◀ W1
    {
      assert a[..i + 1][..i] == a[..i];           // ◀ W1
      if a[i] % 2 == 0 { c := c + 1; }
    }
    // ? assert c == Count(a[..a.Length]);
    // ? assert c == Count(a[..]);
    assert a[..a.Length] == a[..];                // ◀ W1
  }

  // W2 · R1 + R4 + R5: a fresh array b with b[k] == a[k] + 1. Writing b never changes a, because b
  // is fresh (R1, R5), so the invariant about a's elements needs no help.
  method W2_shift(a: array<int>) returns (b: array<int>)
    ensures fresh(b) && b.Length == a.Length
    ensures forall k :: 0 <= k < a.Length ==> b[k] == a[k] + 1
  {
    b := new int[a.Length];
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < i ==> b[k] == a[k] + 1   // ◀ W2
    {
      b[i] := a[i] + 1;
      // ? assert a[i] == old(a[i]);
    }
  }
}
