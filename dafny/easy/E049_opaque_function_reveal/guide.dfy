/* Guide for E049 (Opaque function).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E049_opaque_function_reveal/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E049` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no clamping).
Assumed: Dafny basics (functions, lemmas with `ensures`, `if … then … else` expressions, lemma calls).
*/
module E049Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Abs(x) = the absolute value of x. It is declared `opaque`: everywhere else the verifier sees
  // only its signature (an int in, an int out), not the body after the `{`.
  opaque function Abs(x: int): int { if x < 0 then -x else x }

  // ==== Part R ===============================================================================

  // R1 · `opaque function F` and the statement `reveal F();`. An opaque function's body is NOT in
  // the CONTEXT: the verifier knows only that F is a function (equal arguments give equal
  // results), not what it computes, not even on a literal like Abs(-4). `reveal F();` changes the
  // CONTEXT: from that line to the end of the enclosing block, the body is known, as for an
  // ordinary function.
  lemma R1_reveal(x: int)
    ensures Abs(x) >= 0
  {
    // ? assert Abs(x) == Abs(x + 0);
    // ? assert Abs(-4) == 4;
    reveal Abs();            // ◀ R1
    // ? assert Abs(x) == if x < 0 then -x else x;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + a lemma call: reveal once, inside a lemma, and let every other proof use only that
  // lemma. The reveal in R1_reveal stays there: a caller gets R1_reveal's ensures (Abs(a) >= 0),
  // never Abs's body.
  lemma W1_sum(a: int, b: int)
    ensures Abs(a) + Abs(b) >= 0
  {
    R1_reveal(a);            // ◀ W1
    R1_reveal(b);            // ◀ W1
    // ? assert Abs(a) == if a < 0 then -a else a;
  }
}
