/* Guide for E141 (A safe-RL shield).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is not
    an `assert` (`var y := R1_at(s, 3);`) is a broken alternative: uncomment it to see what it
    breaks.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E141_action_shield/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E141` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a speed limit, not a safe set).
Assumed: Dafny basics (functions and methods, `requires`/`ensures`, sequences and indexing).
*/
module E141Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Sequences of int speeds, indexed by a nat. W1's limit[g] is the top speed allowed in gear g.

  // ==== Part R ===============================================================================

  // R1 · `requires i < |s|` on a function changes the CONTEXT: the requires is known in the body
  // (and in the ensures), so the body may index s[i]. In exchange, every application R1_at(t, j),
  // in code or in specs, gets the GOAL j < |t|. A function's body is also known where it is
  // applied: a caller knows R1_at(s, 2) == s[2] with no ensures saying so.
  function R1_at(s: seq<int>, i: nat): int
    requires i < |s|          // ◀ R1
  {
    s[i]
  }

  method R1_caller(s: seq<int>)
    requires |s| == 3
  {
    var x := R1_at(s, 2);
    // ? assert x == s[2];
    // ? var y := R1_at(s, 3);
  }

  // R2 · the expression `if c then e1 else e2` changes the CONTEXT: c is known while e1 is checked
  // and !c while e2 is. So a test can guard what a branch needs: here the else branch knows
  // i < |s|, and may index s[i]. The ensures is checked on each branch separately.
  function R2_get(s: seq<int>, i: nat): int
    ensures i < |s| ==> R2_get(s, i) == s[i]
  {
    if i >= |s| then 0 else   // ◀ R2
    // ? assert i < |s|;
    s[i]
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a speed governor. In gear g the driver asks for speed v. The governor passes v
  // when it is within limit[g], and returns limit[g] otherwise. Its result never exceeds the limit
  // (safety), and it leaves an acceptable request alone (minimal interference). The requires lets
  // the ensures and the body read limit[g] (R1); the if-then-else picks the branch (R2). Without
  // the test, the governor always returns the limit: safe, but the second ensures fails.
  function W1_govern(limit: seq<int>, g: nat, v: int): int
    requires g < |limit|                                   // ◀ W1
    ensures W1_govern(limit, g, v) <= limit[g]
    ensures v <= limit[g] ==> W1_govern(limit, g, v) == v
  {
    if v <= limit[g] then v else                           // ◀ W1
    limit[g]
  }
}
