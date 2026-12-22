/* Guide for M282 (No tunneling: a speed bound below the wall thickness).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/23_discrete_event_and_physics_simulation/M282_no_tunneling_speed_bound/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M282` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (scores, no walls, no speeds).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, sequences and slices `s[1..]`,
`forall` and `exists` in specs).
*/
module M282Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Up(s): no element is smaller than the one before it. It speaks about neighbours only.
  ghost predicate Up(s: seq<int>)
  {
    forall i :: 0 <= i < |s| - 1 ==> s[i] <= s[i + 1]
  }

  // Differ(s): neighbours are different.
  ghost predicate Differ(s: seq<int>)
  {
    forall i :: 0 <= i < |s| - 1 ==> s[i] != s[i + 1]
  }

  // Best(m, xs): the best score so far, before the first and after each of the scores xs, when the
  // old record is m. One entry more than xs has.
  function Best(m: int, xs: seq<int>): seq<int>
    ensures |Best(m, xs)| == |xs| + 1
    decreases |xs|
  {
    if xs == [] then [m] else [m] + Best(if xs[0] > m then xs[0] else m, xs[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · mentioning a witness changes the CONTEXT. To prove `exists i :: P(i)` the verifier needs
  // an i, and it tries only terms that occur in the proof. Any index of s would do here, but none
  // occurs, so the goal fails although it is obvious. A line that mentions s[1] supplies i = 1;
  // an `if` condition that mentions s[1] would do the same.
  lemma R1_witness(s: seq<int>)
    requires |s| == 3 && forall i :: 0 <= i < |s| ==> s[i] > 0
    ensures exists i :: 0 <= i < |s| && s[i] > 0
  {
    assert s[1] > 0;                                   // ◀ R1
  }

  // R2 · a recursive lemma call on s[1..] changes the CONTEXT: it adds the lemma's `ensures` for
  // the shorter sequence (the induction hypothesis). A fact about neighbours gives the first two
  // elements at once, but nothing about the two ends of a long sequence. That s[1..] satisfies
  // the call's requires is known with no step. ({:induction false} turns off Dafny's automatic
  // induction, which would make this call by itself.)
  lemma {:induction false} R2_ends(s: seq<int>)
    requires |s| >= 1 && Up(s)
    ensures s[0] <= s[|s| - 1]
  {
    // ? assert |s| >= 2 ==> s[0] <= s[1];
    // ? assert Up(s[1..]);
    // ? assert s[0] <= s[|s| - 1];
    if |s| >= 2 { R2_ends(s[1..]); }                   // ◀ R2
  }

  // R3 · a case split before the recursive call changes the GOAL LIST: one goal per case. b is a
  // row of switch readings, off first and on last, so somewhere it goes from off to on. If b[1] is
  // on, that place is 0, and the verifier finds it (the `if` mentions b[1]). If b[1] is off, the
  // shorter row b[1..] starts with off, so the call is allowed. The call says "exists i" about
  // b[1..]; the same place is i + 1 in b, and the verifier shifts the index with no step.
  lemma R3_switch(b: seq<bool>)
    requires |b| >= 1 && !b[0] && b[|b| - 1]
    ensures exists i :: 0 <= i < |b| - 1 && !b[i] && b[i + 1]
  {
    // ? assert |b| >= 2;
    // ? R3_switch(b[1..]);
    if !b[1] {
      R3_switch(b[1..]);                               // ◀ R3
      // ? assert exists i :: 1 <= i < |b| - 1 && !b[i] && b[i + 1];
    }
  }

  // R4 · `decreases |xs|` on a lemma of your own changes the GOAL LIST. A property of every entry
  // of a recursive function takes an induction that follows the function: same case split, same
  // arguments in the call. The default measure is the parameters in order, so m comes first, and
  // the next m may be larger. With `decreases |xs|` the only question is whether xs gets shorter.
  lemma R4_best_up(m: int, xs: seq<int>)
    ensures Up(Best(m, xs))
    decreases |xs|                                     // ◀ R4
  {
    if xs != [] { R4_best_up(if xs[0] > m then xs[0] else m, xs[1..]); }
  }

  // R5 · a sequence literal as the witness of `exists s: seq<int>` changes the CONTEXT. The verifier
  // does not invent a sequence. Naming one, with entries that depend on the parameters, is enough:
  // it then checks each condition on the literal, at every index, with no further step. This one
  // shows that "neighbours differ" does not make all elements different.
  lemma R5_literal(x: int, y: int)
    requires x != y
    ensures exists s: seq<int> :: |s| >= 2 && Differ(s) && s[0] == s[|s| - 1]
  {
    var s := [x, y, x];                                // ◀ R5
    // ? assert Differ(s);
    // ? assert s[0] != s[2];
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R4: the last best score is at least the old record m. R2_ends says it about every
  // sequence that satisfies Up, so apply it to Best(m, xs). Its precondition Up(Best(m, xs)) is a
  // fact about every entry of a recursive function: the verifier unfolds the first entries, not
  // all, so the lemma of your own (R4) must come first.
  lemma W1_best_last(m: int, xs: seq<int>)
    ensures m <= Best(m, xs)[|xs|]
  {
    // ? assert Best(m, xs)[0] == m;
    // ? assert Up(Best(m, xs));
    R4_best_up(m, xs);                                 // ◀ W1
    R2_ends(Best(m, xs));                              // ◀ W1
  }
}
