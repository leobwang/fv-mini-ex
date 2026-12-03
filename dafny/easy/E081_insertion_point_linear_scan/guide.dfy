/* Guide for E081 (Insertion point by linear scan).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E081_insertion_point_linear_scan/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E081` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a non-increasing array, no
`Sorted`, no "at least key").
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, arrays,
sequences, `a[..]` (the sequence of an array's elements), `forall` in specs).
*/
module E081Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Down(s): s is non-increasing, stated for ALL pairs of positions p < q (not just neighbours).
  predicate Down(s: seq<int>) { forall p, q :: 0 <= p < q < |s| ==> s[p] >= s[q] }

  // ==== Part R ===============================================================================

  // R1 · `A && B` changes the GOAL LIST: B is evaluated only when A is true, so the checks inside
  // B (an index in range) are proved knowing A. `B && A` checks B with nothing known, and `s[j]`
  // there may be out of range. `==>` and `||` short-circuit the same way, left to right.
  method R1_and(s: seq<int>, j: int) returns (b: bool)
    ensures b <==> 0 <= j < |s| && s[j] == 0
  {
    b := 0 <= j < |s| && s[j] == 0;
    // ? var bad := s[j] == 0 && 0 <= j < |s|;
    // ? assert b ==> s[j] == 0;
  }

  // R2 · `while A && B invariant J { … }` changes the CONTEXT after the loop: the verifier knows
  // J && !(A && B), that is J && (!A || !B): two ways out, and it does not know which one was
  // taken. Inside the body it knows J, A and B. Facts about the loop variable after the loop come
  // only from J, so the range invariant is what gives i <= |s|.
  method R2_exit(s: seq<int>) returns (i: nat)
    ensures i <= |s|
    ensures i < |s| ==> s[i] == 0
  {
    i := 0;
    while i < |s| && s[i] != 0
      invariant i <= |s|            // ◀ R2
    {
      // ? assert s[i] != 0;
      i := i + 1;
    }
    // ? assert i == |s| || s[i] == 0;
    // ? assert i == |s|;
  }

  // R3 · `requires Down(s)` changes the CONTEXT: at the start the verifier knows the all-pairs
  // fact, and it instantiates it by itself at any pair it needs. Knowing s[i] <= key, it takes
  // p = i and q = k to get s[k] <= s[i] <= key for every k > i. So a property of the whole tail
  // follows from ONE element plus sortedness, with no loop and no invariant.
  lemma R3_tail(s: seq<int>, i: nat, key: int)
    requires Down(s)                // ◀ R3
    requires i < |s| && s[i] <= key
    ensures forall k :: i <= k < |s| ==> s[k] <= key
  {
    // ? assert i + 1 < |s| ==> s[i + 1] <= s[i];
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 on a non-increasing array b: the first index j whose element is <= x, or
  // b.Length if there is none.
  //   guard: test j < b.Length first, then read b[j] (R1);
  //   invariants: j stays in range, and everything before j is > x (R2);
  //   after the loop: j == b.Length, or b[j] <= x, and Down(b[..]) gives the whole tail (R3).
  method W1_first_at_most(b: array<int>, x: int) returns (j: int)
    requires Down(b[..])
    ensures 0 <= j <= b.Length
    ensures forall k :: 0 <= k < j ==> b[k] > x
    ensures forall k :: j <= k < b.Length ==> b[k] <= x
  {
    j := 0;
    while j < b.Length && b[j] > x
      invariant 0 <= j <= b.Length                      // ◀ W1
      invariant forall k :: 0 <= k < j ==> b[k] > x     // ◀ W1
    {
      j := j + 1;
    }
    // ? assert j == b.Length || b[j] <= x;
    // ? assert forall k :: j <= k < b.Length ==> b[k] <= x;
  }
}
