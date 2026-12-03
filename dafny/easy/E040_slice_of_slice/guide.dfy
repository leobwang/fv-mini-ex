/* Guide for E040 (Slice of a slice).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E040_slice_of_slice/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E040` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sums).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `for` loops with invariants, arrays,
sequences and slices).
*/
module E040Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Count(s) = how many elements of s are even. Like most recursive spec functions on sequences, it
  // peels off the LAST element: Count(s) is defined from Count(s[..|s| - 1]).
  function Count(s: seq<int>): nat {
    if |s| == 0 then 0 else Count(s[..|s| - 1]) + (if s[|s| - 1] % 2 == 0 then 1 else 0)
  }

  // ==== Part R ===============================================================================

  // R1 · `assert s == t;` on two sequences changes the CONTEXT. Count(s[i..j]) (a window of s)
  // unfolds one level by itself, to Count of "the window without its last element" plus the last
  // element's contribution. Written out, that shorter sequence is s[i..j][..j - i - 1], a slice of
  // a slice. It IS s[i..j - 1], but the verifier does not see it: equal sequences written
  // differently are different terms to it (the first probe is known, the second is not). The
  // assert makes it compare the two element by element (extensionality); afterwards they are
  // equal, so Count of one is Count of the other.
  lemma R1_window(s: seq<int>, i: int, j: int)
    requires 0 <= i < j <= |s|
    ensures Count(s[i..j]) == Count(s[i..j - 1]) + (if s[j - 1] % 2 == 0 then 1 else 0)
  {
    // ? assert Count(s[i..j]) == Count(s[i..j][..j - i - 1]) + (if s[j - 1] % 2 == 0 then 1 else 0);
    // ? assert Count(s[i..j][..j - i - 1]) == Count(s[i..j - 1]);
    assert s[i..j][..j - i - 1] == s[i..j - 1];   // ◀ R1
  }

  // R2 · a lemma call `L(e1, e2, e3);` changes the CONTEXT: L's `ensures`, with its parameters
  // replaced by the arguments, becomes known at that point, and L's `requires` at the arguments
  // become goals there. To use a sequence lemma on an array, pass the array's contents: `a[..]` is
  // the whole array as a seq. The verifier reads `a[..][i..j]` as the slice `a[i..j]` (first probe).
  method R2_call(a: array<int>, i: int, j: int)
    requires 0 <= i < j <= a.Length
    ensures Count(a[i..j]) >= Count(a[i..j - 1])
  {
    // ? assert a[..][i..j] == a[i..j];
    // ? R1_window(a[..], i, j + 1);
    R1_window(a[..], i, j);          // ◀ R2
  }

  // R3 · `assert a[..a.Length] == a[..];` changes the CONTEXT. A loop `for i := 0 to a.Length`
  // with an invariant about a[..i] leaves that invariant at i = a.Length, about a[..a.Length]; a
  // postcondition usually talks about a[..]. Both are the whole array, but they are different terms
  // to the verifier until this extensionality step (R1) identifies them.
  method R3_whole(a: array<int>, c: nat)
    requires c == Count(a[..a.Length])
    ensures c == Count(a[..])
  {
    // ? assert |a[..a.Length]| == |a[..]|;
    assert a[..a.Length] == a[..];   // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 inside a loop: count the even elements of an array with a running count c,
  // scanning windows a[0..j] that grow by one element per pass.
  //   invariant: c counts the window already scanned, c == Count(a[0..j]);
  //   in the body: the lemma of R1 on the array's contents (R2) unfolds Count(a[0..j + 1]);
  //   after the loop: the scanned window a[0..a.Length] is the whole array (as in R3).
  method W1_count_evens(a: array<int>) returns (c: nat)
    ensures c == Count(a[..])
  {
    c := 0;
    for j := 0 to a.Length
      invariant c == Count(a[0..j])               // ◀ W1
    {
      R1_window(a[..], 0, j + 1);                 // ◀ W1
      if a[j] % 2 == 0 { c := c + 1; }
    }
    // ? assert c == Count(a[..]);
    assert a[0..a.Length] == a[..];               // ◀ W1
  }
}
