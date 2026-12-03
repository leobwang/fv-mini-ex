/* Guide for E013 (Set filter and symmetric difference).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E013_set_operations/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E013` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no positives, no "in exactly
one of two sets").
Assumed: Dafny basics (functions with `ensures`; the type `set<int>`, set literals `{1, 2}` and
`{}`, membership `x in A`, `x !in A`).
*/
module E013Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None besides the functions each entry declares. They work on sets of plain `int`s.

  // ==== Part R ===============================================================================

  // R1 · the set comprehension `set x | R` changes the CONTEXT: afterwards the verifier knows, for
  // every y, that y is in the set exactly when R holds with x := y. The range R must BOUND x
  // (`x in A`, `0 <= x < n`), or the file does not resolve ("the result of a set comprehension must
  // be finite"); further conjuncts joined with && filter. The bound may sit in any conjunct.
  // To probe inside a function body, put `assert F;` in front of the expression.
  function R1_Evens(A: set<int>): set<int>
    ensures forall x :: x in R1_Evens(A) <==> x in A && x % 2 == 0
  {
    // ? assert forall y :: y in (set x | x in A && x % 2 == 0) <==> y in A && y % 2 == 0;
    // ? assert (set x | x in {1, 2, 3, 4} && x % 2 == 0) == {2, 4};
    // ? assert (set x | x in A && x % 2 == 0) <= A;
    set x | x in A
      && x % 2 == 0                 // ◀ R1
  }

  // R2 · the set operators change the CONTEXT: for every y the verifier knows
  //   y in A + B  <==>  y in A || y in B        (union)
  //   y in A * B  <==>  y in A && y in B        (intersection)
  //   y in A - B  <==>  y in A && y !in B       (difference)
  // and `A <= B` (subset) means every element of A is in B. They combine like arithmetic, with
  // parentheses where needed. Facts about sizes `|A|` are a different matter: see the last probe.
  function R2_EitherNotC(A: set<int>, B: set<int>, C: set<int>): set<int>
    ensures forall x :: x in R2_EitherNotC(A, B, C) <==> (x in A || x in B) && x !in C
  {
    // ? assert forall y :: y in A + B <==> y in A || y in B;
    // ? assert forall y :: y in A * B <==> y in A && y in B;
    // ? assert forall y :: y in A - B <==> y in A && y !in B;
    // ? assert A * B <= A + B;
    // ? assert |A * B| <= |A|;
    (A + B)
      - C                           // ◀ R2
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a set described by CASES. Write each case as its own set (here a difference and a
  // comprehension), then join the cases with `+`: "or" between cases is union. The same set can
  // be written in more than one way; the verifier proves two set expressions equal by comparing
  // their members (probe: a union of differences equals the difference of a union).
  function W1_TwoCases(A: set<int>, B: set<int>, C: set<int>): set<int>
    ensures forall x :: x in W1_TwoCases(A, B, C) <==> (x in A && x !in C) || (x in B && x % 2 == 0)
  {
    // ? assert (A - C) + (B - C) == (A + B) - C;
    (A - C)
      + (set x | x in B && x % 2 == 0)   // ◀ W1
  }
}
