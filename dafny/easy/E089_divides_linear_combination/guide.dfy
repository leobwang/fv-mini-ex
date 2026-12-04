/* Guide for E089 (Common divisors divide linear combinations).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E089_divides_linear_combination/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E089` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (positions on a track, not divisors).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `ghost predicate`, `exists`, `assert`).
*/
module E089Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Reach(p, o, s): position p is a whole number of steps of length s away from the start o,
  // forward or back (k may be negative). Like the exercise's predicate it says "there is some k",
  // with a SYMBOLIC factor s: the product s * k multiplies two unknowns (nonlinear arithmetic).
  ghost predicate Reach(p: int, o: int, s: int) { exists k :: p == o + s * k }

  // ==== Part R ===============================================================================

  // R1 · `k :| P(k);` (assign such that) changes the CONTEXT: afterwards k is a value with P(k).
  // `requires Reach(p, o, s)` says such a k exists, but it has no name of its own; the `:|` line
  // gives it one, so the next line can build a witness from it (R2).
  // Usually you declare and choose at once, `var k :| p == o + s * k;`. Here k is declared first
  // (as 0) only so that the file still resolves when the step is commented out.
  // The `requires s > 0` is there only for the last probe: `%` needs a nonzero modulus.
  lemma R1_such_that(p: int, o: int, s: int)
    requires s > 0
    requires Reach(p, o, s)
    ensures Reach(p + 2 * s, o, s)
  {
    var k := 0;
    // ? assert Reach(p, o, s);
    // ? assert p == o + s * k;
    k :| p == o + s * k;                    // ◀ R1
    // ? assert (p - o) % s == 0;
    assert p + 2 * s == o + s * (k + 2);
  }

  // R2 · a witness for an `exists` goal with a symbolic factor. To prove `exists k :: P(k)` the
  // verifier needs a term t with P(t) in front of it; it does not invent one, not even the obvious
  // k itself here. `assert P(t);` changes the GOAL into P(t). Checking P(t) is the easy part: the
  // verifier multiplies out both sides (distributivity over products of unknowns) by itself.
  // Afterwards the CONTEXT holds P(t), from which the `exists` follows.
  lemma R2_witness(p: int, o: int, s: int, x: int)
    requires Reach(p, o, s)
    ensures Reach(p * x, o * x, s * x)
  {
    var k :| p == o + s * k;
    assert p * x == o * x + (s * x) * k;    // ◀ R2
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 with two hypotheses: two positions on the same track are a whole number of steps
  // apart (the start o cancels). Name both witnesses (R1), then supply ONE witness for the
  // conclusion as a term in both names (R2).
  lemma W1_difference(p: int, q: int, o: int, s: int)
    requires Reach(p, o, s) && Reach(q, o, s)
    ensures Reach(p - q, 0, s)
  {
    var i :| p == o + s * i;
    var j :| q == o + s * j;
    // ? assert p == o + s * i && q == o + s * j;
    assert p - q == s * (i - j);           // ◀ W1
  }
}
