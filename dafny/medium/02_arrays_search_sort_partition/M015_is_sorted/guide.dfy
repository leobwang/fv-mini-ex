/* Guide for M015 (Is sorted).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/02_arrays_search_sort_partition/M015_is_sorted/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M015` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no ordering, no bool result).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, arrays,
sequences).
*/
module M015Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // The guide works on "all elements are the same" instead of "sorted". Like sortedness it has two
  // forms: the ADJACENT form (each element equals the next one) and the ALL-PAIRS form (any two
  // elements are equal). The exercise's spec uses the all-pairs form of its own property.

  // ==== Part R ===============================================================================

  // R1 · a pair quantifier `forall p, q :: 0 <= p < q < |s| ==> s[p] == s[q]` (two bound
  // variables, one chained range) changes the CONTEXT when it is known: the verifier can use it
  // at ANY pair of indices it meets, near or far apart. The adjacent form gives only neighbours:
  // getting from s[0] to s[|s| - 1] through it needs one step per element (an induction), which
  // the verifier does not do on its own (see R1_adjacent).
  lemma R1_pairs(s: seq<int>)
    requires |s| >= 3
    requires forall p, q :: 0 <= p < q < |s| ==> s[p] == s[q]   // ◀ R1
    ensures s[0] == s[|s| - 1]
  {
    // ? assert s[1] == s[|s| - 1];
  }

  lemma R1_adjacent(s: seq<int>)
    requires |s| >= 3
    requires forall k :: 0 <= k < |s| - 1 ==> s[k] == s[k + 1]
  {
    // ? assert s[0] == s[1];
    // ? assert s[0] == s[2];
    // ? assert s[0] == s[|s| - 1];
  }

  // R2 · extending an all-pairs fact by one element changes the GOAL: to go from "all pairs in
  // s[0], ..., s[i] are equal" to "all pairs in s[0], ..., s[i + 1] are equal", the only new
  // pairs are (p, i + 1). One adjacent fact s[i] == s[i + 1] is enough: the verifier chains
  // s[p] == s[i] == s[i + 1] (transitivity) by itself. Note the range `q <= i`: index i itself is
  // in the scanned part.
  lemma R2_extend(s: seq<int>, i: nat)
    requires i + 1 < |s|
    requires forall p, q :: 0 <= p < q <= i ==> s[p] == s[q]
    requires s[i] == s[i + 1]                                     // ◀ R2
    ensures forall p, q :: 0 <= p < q <= i + 1 ==> s[p] == s[q]
  {
    // ? assert forall p :: 0 <= p < i ==> s[p] == s[i];
  }

  // R3 · an early `return` inside a loop changes the GOAL LIST: at that `return` the postcondition
  // must follow from what is known there (invariant, guard, the `if` condition); the loop's own
  // goals stop there. With `ensures b <==> forall k :: … P(k)`, returning false means proving
  // the forall FALSE: the element that triggered the return is the counterexample, and it is
  // already in the context.
  method R3_early(s: seq<int>) returns (b: bool)
    ensures b <==> forall k :: 0 <= k < |s| ==> s[k] >= 0
  {
    var i := 0;
    while i < |s|
      invariant 0 <= i <= |s|
      invariant forall k :: 0 <= k < i ==> s[k] >= 0
    {
      if s[i] < 0 {
        // ? assert !(forall k :: 0 <= k < |s| ==> s[k] >= 0);
        return false;                                             // ◀ R3
      }
      i := i + 1;
    }
    return true;
  }

  // R4 · a loop over ADJACENT PAIRS `while i + 1 < |s|` with `invariant 0 <= i < |s|` changes the
  // GOAL LIST. In the body, s[i] and s[i + 1] are both in range. After the loop, the negated guard
  // and the invariant give i == |s| - 1: the last index has been reached. The invariant is false
  // at i = 0 when |s| == 0, so handle the empty case first with an early return; after it the
  // CONTEXT holds |s| > 0.
  method R4_rises(s: seq<int>) returns (c: nat)
    ensures |s| == 0 || c < |s|
  {
    if |s| == 0 { return 0; }                                     // ◀ R4
    c := 0;
    var i := 0;
    while i + 1 < |s|
      invariant 0 <= i < |s|                                      // ◀ R4
      invariant c <= i
    {
      // ? assert i + 1 < |s|;
      if s[i] < s[i + 1] { c := c + 1; }
      i := i + 1;
    }
    // ? assert i == |s| - 1;
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R1 + R2: from the adjacent form to the all-pairs form, by a loop (the loop does the
  // induction R1_adjacent could not). The empty case and the pair loop come from R4. The invariant
  // is the all-pairs form on the scanned part s[0], ..., s[i], i included (R1); one pass
  // extends it by the adjacent fact at i (R2). After the loop, i == |s| - 1, so the scanned part
  // is all of s.
  method W1_adjacent_to_pairs(s: seq<int>)
    requires forall k :: 0 <= k < |s| - 1 ==> s[k] == s[k + 1]
    ensures forall p, q :: 0 <= p < q < |s| ==> s[p] == s[q]
  {
    if |s| == 0 { return; }                                       // ◀ W1
    var i := 0;
    while i + 1 < |s|
      invariant 0 <= i < |s|                                      // ◀ W1
      invariant forall p, q :: 0 <= p < q <= i ==> s[p] == s[q]   // ◀ W1
    {
      assert s[i] == s[i + 1];                                    // ◀ W1
      i := i + 1;
    }
  }
}
