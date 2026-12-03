/* Guide for E060 (First negative with break).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E060_loop_break/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E060` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no negative elements).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, `if`,
sequences, `nat`, `%`).
*/
module E060Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None: R1 searches the numbers 2, 3, 4, … for the smallest factor of n (a number d >= 2 with
  // n % d == 0); W1 compares two sequences of the same length.

  // ==== Part R ===============================================================================

  // R1 · `break` inside `while g invariant J { … }` changes the CONTEXT after the loop. A loop
  // without break ends only when the guard is false, so afterwards the verifier knows J && !g.
  // With a break it knows "J && !g, OR the state at a break": at the break, the facts known there
  // (J and g from the top of the pass, plus the if condition that led to it). The invariant is not
  // checked again at a break; the code after the loop must cope with both exits.
  method R1_break(n: nat) returns (d: nat)
    requires n >= 2
    ensures 2 <= d <= n && n % d == 0
    ensures forall k :: 2 <= k < d ==> n % k != 0
  {
    d := 2;
    while d < n
      invariant 2 <= d <= n
      invariant forall k :: 2 <= k < d ==> n % k != 0
    {
      if n % d == 0 {
        // ? assert d < n;
        // ? d := 0;
        break;                  // ◀ R1
      }
      d := d + 1;
    }
    // ? assert d == n || n % d == 0;
    // ? assert d == n;
    // ? assert n % d == 0;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 on a sequence: the first index j where a and b differ, or |a| if they are equal.
  //   guard j < |a|: inside the body a[j] and b[j] are in range;
  //   invariants: j stays in range, and the elements before j all agree;
  //   body: leave with break at a difference, BEFORE moving j on (R1);
  //   after the loop: j == |a| (guard false), or a[j] != b[j] (broke).
  method W1_first_mismatch(a: seq<int>, b: seq<int>) returns (j: nat)
    requires |a| == |b|
    ensures j <= |a|
    ensures j < |a| ==> a[j] != b[j]
    ensures forall k :: 0 <= k < j ==> a[k] == b[k]
  {
    j := 0;
    while j < |a|
      invariant j <= |a|                                 // ◀ W1
      invariant forall k :: 0 <= k < j ==> a[k] == b[k]  // ◀ W1
    {
      if a[j] != b[j] { break; }                         // ◀ W1
      j := j + 1;
    }
    // ? assert j == |a| || a[j] != b[j];
    // ? assert a[j] != b[j];
  }
}
