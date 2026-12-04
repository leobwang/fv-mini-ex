/* Guide for M161 (Build the precedence graph).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/14_transactions_and_recovery/M161_precedence_graph_builder/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M161` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy problem.dfy, edit the copy and run
    `tools/check-file <copy>` on it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (numbers, not operations).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, sequences and
slices, datatypes).
*/
module M161Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // s and u are sequences of numbers. Pos(s) is the SET of positive values in s (a value that
  // occurs twice is in the set once). Cross(s, u) is the set of every pair (x, y) of a value x of s
  // and a value y of u. Both are set comprehensions over positions (R1), and both are ghost:
  // specs, invariants and asserts may use them, code may not.
  ghost function Pos(s: seq<int>): set<int> {
    set a | 0 <= a < |s| && s[a] > 0 :: s[a]
  }

  ghost function Cross(s: seq<int>, u: seq<int>): set<(int, int)> {
    set a, b | 0 <= a < |s| && 0 <= b < |u| :: (s[a], u[b])
  }

  // ==== Part R ===============================================================================

  // R1 · `g := g + {x}` under the invariant `g == set a | 0 <= a < i && P(a) :: F(a)` changes the
  // GOAL LIST. The invariant says "g holds exactly the values F(a) of the positions a already
  // scanned that pass the test P". The verifier proves set equalities member by member with no
  // step: "the comprehension up to i + 1 is the comprehension up to i, plus F(i) if P(i)" is known
  // by itself, so adding F(i) (or not) keeps the invariant. At i = |s| it is the postcondition.
  method R1_collect(s: seq<int>) returns (g: set<int>)
    ensures g == Pos(s)
  {
    g := {};
    for i := 0 to |s|
      invariant g == (set a | 0 <= a < i && s[a] > 0 :: s[a])            // ◀ R1
    {
      // ? assert (set a | 0 <= a < i + 1 && s[a] > 0 :: s[a]) == g + (if s[i] > 0 then {s[i]} else {});
      if s[i] > 0 {
        g := g + {s[i]};
      }
      // ? assert s[i] in g;
      // ? assert s[i] > 0 ==> s[i] in g;
    }
  }

  // R2 · a set-valued spec function at a growing prefix, `invariant g == Pos(s[..i])`, changes the
  // GOAL LIST like R1, with the spec's own function in place of a written-out comprehension. For a
  // set comprehension the verifier relates Pos(s[..i + 1]) to Pos(s[..i]) by itself, and after
  // the loop it knows s[..|s|] is s: no extensionality step is needed (unlike a recursive function
  // such as Sum or Count, which needs `assert s[..i + 1][..i] == s[..i];`).
  method R2_prefix(s: seq<int>) returns (g: set<int>)
    ensures g == Pos(s)
  {
    g := {};
    for i := 0 to |s|
      invariant g == Pos(s[..i])                                          // ◀ R2
    {
      // ? assert Pos(s[..i + 1]) == Pos(s[..i]) + (if s[i] > 0 then {s[i]} else {});
      if s[i] > 0 {
        g := g + {s[i]};
      }
    }
    // ? assert g == Pos(s[..|s|]);
    // ? assert s[..|s|] == s;
  }

  // R3 · `requires` on a helper ghost function changes the GOAL LIST. Its body indexes s[a] and
  // s[j], and the verifier proves every index in range from what it knows in the body: the
  // comprehension's own range gives a < i, and the requires gives i <= |s| and j < |s|. In
  // exchange every use of the function (in an invariant, an assert, a postcondition) must prove
  // the requires at its arguments; inside loops the loop bounds usually give it.
  // Above(s, i, j) pairs each value among the first i that is larger than s[j] with s[j].
  ghost function R3_Above(s: seq<int>, i: nat, j: nat): set<(int, int)>
    requires i <= |s| && j < |s|                                          // ◀ R3
  {
    set a | 0 <= a < i && s[a] > s[j] :: (s[a], s[j])
  }

  method R3_use(s: seq<int>)
    requires |s| > 0
  {
    ghost var ok := R3_Above(s, |s|, 0);
    // ? ghost var bad := R3_Above(s, |s|, |s|);
  }

  // R4 · the inner loop's invariant changes the GOAL LIST. The inner loop assigns g, so the
  // verifier forgets everything the outer invariant said about g. The inner invariant must say what
  // ALL of g is: the outer part, plus the inner progress. At b = |u| the inner progress is the
  // whole row of s[i], and that is the outer invariant at i + 1 (known with no step, as in R1).
  // Without it the error is reported on the OUTER invariant.
  method R4_cross(s: seq<int>, u: seq<int>) returns (g: set<(int, int)>)
    ensures g == Cross(s, u)
  {
    g := {};
    for i := 0 to |s|
      invariant g == Cross(s[..i], u)
    {
      for b := 0 to |u|
        invariant g == Cross(s[..i], u) + (set c | 0 <= c < b :: (s[i], u[c]))   // ◀ R4
      {
        g := g + {(s[i], u[b])};
      }
      // ? assert g == Cross(s[..i + 1], u);
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: one loop that collects the pairs into ONE fixed position j, from the positions
  // before it. The invariant is the R3 helper with the scanned bound i (the R1 shape); the loop
  // bounds (0 <= i <= j, and the requires j < |s|) give the helper's requires.
  method W1_above(s: seq<int>, j: nat) returns (g: set<(int, int)>)
    requires j < |s|
    ensures g == R3_Above(s, j, j)
  {
    g := {};
    for i := 0 to j
      invariant g == R3_Above(s, i, j)                                    // ◀ W1
    {
      if s[i] > s[j] {
        g := g + {(s[i], s[j])};
      }
    }
  }
}
