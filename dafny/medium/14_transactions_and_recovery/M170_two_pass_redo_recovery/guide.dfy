/* Guide for M170 (Redo-only recovery (no-steal)).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/14_transactions_and_recovery/M170_two_pass_redo_recovery/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M170` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy problem.dfy, edit the copy and run
    `tools/check-file <copy>` on it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (numbers, not log records).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, sequences and
slices, maps and `m[k := v]`, datatypes with destructors).
*/
module M170Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // s is a sequence of numbers. A negative entry -x MARKS the number x. Marked(s) is the set of
  // numbers marked anywhere in s: a set comprehension over positions.
  ghost function Marked(s: seq<int>): set<int> {
    set a | 0 <= a < |s| && s[a] < 0 :: -s[a]
  }

  // Last(m, s, B) starts from the map m and walks s in order: at each position k whose number
  // s[k] is in B it records m[s[k] := k] (the last position of s[k]). Like most recursive spec
  // functions on sequences it peels off the LAST element. Both functions are ghost.
  ghost function Last(m: map<int, int>, s: seq<int>, B: set<int>): map<int, int> {
    if |s| == 0 then m
    else
      var prev := Last(m, s[..|s| - 1], B);
      if s[|s| - 1] in B then prev[s[|s| - 1] := |s| - 1] else prev
  }

  // ==== Part R ===============================================================================

  // R1 · `invariant g == Marked(s[..i])` (a set comprehension over positions, at a growing prefix)
  // changes the GOAL LIST: J at i = 0, J kept by one pass, and the code after the loop from J at
  // i = |s|. For a set comprehension the verifier relates Marked(s[..i + 1]) to Marked(s[..i]) by
  // itself, and after the loop it knows Marked(s[..|s|]) is Marked(s): no assert is needed.
  method R1_marks(s: seq<int>) returns (g: set<int>)
    ensures g == Marked(s)
  {
    g := {};
    for i := 0 to |s|
      invariant g == Marked(s[..i])                                       // ◀ R1
    {
      // ? assert Marked(s[..i + 1]) == Marked(s[..i]) + (if s[i] < 0 then {-s[i]} else {});
      if s[i] < 0 {
        g := g + {-s[i]};
      }
    }
    // ? assert g == Marked(s);
  }

  // R2 · `assert s[..k + 1][..k] == s[..k];` changes the CONTEXT. To unfold Last(m, s[..k + 1], B)
  // one element, the verifier needs "s[..k + 1] without its last element is s[..k]". It does not
  // see that by itself for a RECURSIVE function (unlike R1's comprehension): the assert makes it
  // compare the two sequences element by element, and then Last unfolds to Last(m, s[..k], B)
  // and the element s[k].
  lemma R2_unfold(m: map<int, int>, s: seq<int>, B: set<int>, k: nat)
    requires k < |s|
    ensures Last(m, s[..k + 1], B) == (if s[k] in B then Last(m, s[..k], B)[s[k] := k] else Last(m, s[..k], B))
  {
    assert s[..k + 1][..k] == s[..k];                                     // ◀ R2
  }

  // R3 · `assert s[..|s|] == s;` changes the CONTEXT. After a loop the invariant speaks about
  // Last(m0, s[..|s|], B), and the postcondition about Last(m0, s, B). For a recursive function
  // the verifier does not rewrite one into the other until this extensionality assert is made.
  lemma R3_whole(m0: map<int, int>, m: map<int, int>, s: seq<int>, B: set<int>)
    requires m == Last(m0, s[..|s|], B)
    ensures m == Last(m0, s, B)
  {
    assert s[..|s|] == s;                                                 // ◀ R3
  }

  // R4 · a second loop that reads the first loop's result changes the CONTEXT. A loop forgets
  // only what it assigns: the first loop's invariant at i = |s| (B == Marked(s)) is still known
  // inside a second loop that never assigns B, with no invariant restating it. The step is the
  // first loop's invariant, and toggling it makes the assert INSIDE the second loop fail: that is
  // where the fact arrives. The probes: B's fact is known in the second loop's body, and one
  // assignment to B in that loop (even B := B + {}) makes the verifier forget it at the head.
  method R4_two(s: seq<int>) returns (c: nat)
    ensures c == |s|
  {
    var B: set<int> := {};
    for i := 0 to |s|
      invariant B == Marked(s[..i])                                       // ◀ R4
    {
      if s[i] < 0 {
        B := B + {-s[i]};
      }
    }
    c := 0;
    for i := 0 to |s|
      invariant c == i
    {
      // ? assert B == Marked(s);
      // ? B := B + {};
      if s[i] < 0 {
        assert -s[i] in B;
      }
      c := c + 1;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: a fold loop over s with the set B fixed. The invariant says m is the fold of
  // the part already scanned (with the WHOLE sequence's marked set B); the R2 step comes first in
  // the body, the R3 step after the loop. The probe adds an invariant with the prefix's own
  // marked set instead: a number whose mark comes LATER is not in it yet, so that invariant is not
  // kept.
  method W1_fold(m0: map<int, int>, s: seq<int>, B: set<int>) returns (m: map<int, int>)
    requires B == Marked(s)
    ensures m == Last(m0, s, Marked(s))
  {
    m := m0;
    for i := 0 to |s|
      invariant m == Last(m0, s[..i], B)                                  // ◀ W1
      // ? invariant m == Last(m0, s[..i], Marked(s[..i]))
    {
      assert s[..i + 1][..i] == s[..i];                                   // ◀ W1
      if s[i] in B {
        m := m[s[i] := i];
      }
    }
    assert s[..|s|] == s;                                                 // ◀ W1
  }
}
