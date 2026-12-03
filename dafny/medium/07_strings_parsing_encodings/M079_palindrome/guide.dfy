/* Guide for M079 (Palindrome check).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/07_strings_parsing_encodings/M079_palindrome/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M079` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (two sequences, not one string).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops, sequences; a string is a
seq<char>).
*/
module M079Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // SameSign(x, y): x and y are both negative or both not. Like `==`, it is symmetric
  // (SameSign(x, y) == SameSign(y, x)) and reflexive (SameSign(x, x) always holds).
  predicate SameSign(x: int, y: int) { (x < 0) == (y < 0) }

  // ==== Part R ===============================================================================

  // R1 · two pointers changes the GOAL LIST. `i, j := 0, n - 1;` starts i at the front and j at
  // the back (n - 1 is -1 when n == 0: fine for int); `i, j := i + 1, j - 1;` moves both inward
  // in one assignment. A loop forgets how i and j are related unless an invariant ties them:
  // `invariant j == n - 1 - i` (j is i's mirror). After `while i < j` the verifier knows j <= i:
  // the pointers met or crossed.
  method R1_meet(n: nat) returns (i: int, j: int)
    ensures i + j == n - 1 && j <= i
  {
    i, j := 0, n - 1;
    // ? assert j >= 0;
    while i < j
      invariant j == n - 1 - i     // ◀ R1
    {
      i, j := i + 1, j - 1;
    }
    // ? assert j <= i;
  }

  // R2 · a bound on the loop index changes the GOAL LIST. Every index inside an invariant must be
  // in range wherever the invariant is assumed, so a mirror index a[|a| - 1 - k] for k < i needs
  // i <= |a|. A `while` loop (unlike `for`) knows no bound on i by itself: state it.
  method R2_reverse(a: seq<int>) returns (r: seq<int>)
    ensures |r| == |a|
    ensures forall k :: 0 <= k < |a| ==> r[k] == a[|a| - 1 - k]
  {
    r := [];
    var i := 0;
    while i < |a|
      invariant 0 <= i
      invariant i <= |a|            // ◀ R2
      invariant |r| == i
      invariant forall k :: 0 <= k < i ==> r[k] == a[|a| - 1 - k]
    {
      // ? assert 0 <= |a| - 1 - i < |a|;
      r := r + [a[|a| - 1 - i]];
      i := i + 1;
    }
  }

  // R3 · `return` inside a loop changes the GOAL LIST. At that `return` the postcondition must
  // hold from what is known there: the invariants, the guard and the `if` test. To refute a
  // `forall` postcondition the verifier needs one counterexample; the current index i is one.
  // The early return is also what keeps the invariant "everything passed so far is fine": a pass
  // that reaches the end of the body has passed the test.
  method R3_all_pos(a: seq<int>) returns (b: bool)
    ensures b <==> forall k :: 0 <= k < |a| ==> a[k] > 0
  {
    var i := 0;
    while i < |a|
      invariant 0 <= i <= |a|
      invariant forall k :: 0 <= k < i ==> a[k] > 0
    {
      if a[i] <= 0 {
        // ? assert exists k :: 0 <= k < |a| && a[k] <= 0;
        return false;               // ◀ R3
      }
      i := i + 1;
    }
    return true;
  }

  // R4 · "the pointers met or crossed" changes the CONTEXT. For a symmetric, reflexive relation,
  // checking the pairs (k, |a| - 1 - k) for k < i covers every k once |a| - 1 - i <= i: an index
  // k >= i has its mirror |a| - 1 - k <= i, which is either below i (checked) or k itself. The
  // verifier sees this by itself: no step is needed in the body, only the fact that the pointers
  // met (here a `requires`; after `while i < j` it is the negated guard).
  lemma R4_half(a: seq<int>, i: int)
    requires 0 <= i <= |a|
    requires |a| - 1 - i <= i       // ◀ R4
    requires forall k :: 0 <= k < i ==> SameSign(a[k], a[|a| - 1 - k])
    ensures forall k :: 0 <= k < |a| ==> SameSign(a[k], a[|a| - 1 - k])
  {
    // ? assert i < |a| ==> SameSign(a[i], a[|a| - 1 - i]);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: is b the reverse of a? Pointer i walks a from the front, j walks b from the
  // back (R1); i stays in range (R2); stop with false at the first mismatch (R3). Two sequences of
  // the same length, so the loop runs over all of a (no halving: R4 does not apply).
  method W1_is_reverse(a: seq<int>, b: seq<int>) returns (r: bool)
    requires |a| == |b|
    ensures r <==> forall k :: 0 <= k < |a| ==> a[k] == b[|b| - 1 - k]
  {
    var i, j := 0, |b| - 1;
    while i < |a|
      invariant 0 <= i <= |a|
      invariant j == |b| - 1 - i                                  // ◀ W1
      invariant forall k :: 0 <= k < i ==> a[k] == b[|b| - 1 - k] // ◀ W1
    {
      if a[i] != b[j] { return false; }                          // ◀ W1
      i, j := i + 1, j - 1;
    }
    return true;
  }
}
