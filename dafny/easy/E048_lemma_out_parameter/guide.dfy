/* Guide for E048 (Lemma that returns its witness).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E048_lemma_out_parameter/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E048` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no multiples of 3).
Assumed: Dafny basics (methods with out-parameters, `requires`/`ensures`, lemmas and lemma calls
`L(x);`, `exists` and proving it with a witness `assert P(t);`).
*/
module E048Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Between(a, m, b): m lies strictly between a and b. A named predicate gives `exists m ::
  // Between(a, m, b)` a trigger: the verifier proves that exists only from a known term of the
  // shape Between(a, t, b).
  predicate Between(a: int, m: int, b: int) { a < m < b }

  // ==== Part R ===============================================================================

  // R1 · `lemma L(x: X) returns (r: T)`: a lemma with an out-parameter. Inside the lemma it works
  // as in a method: an assignment `r := e;` changes the CONTEXT (r == e), and the `ensures` (the
  // GOAL LIST) speak about the final r. The out-parameter is ghost, like everything in a lemma.
  lemma R1_mid(a: int, b: int) returns (m: int)
    requires a + 1 < b
    ensures Between(a, m, b)
  {
    m := a;
    // ? assert a < m;
    m := m + 1;            // ◀ R1
    // ? assert m == a + 1;
  }

  // R2 · `var r := L(e);` binds a lemma's result. It changes the CONTEXT: L's `requires` at e
  // become a goal, and L's `ensures` at e and r become known, with r a new name for the value L
  // returned. The caller sees only the ensures, never the body: here it knows Between(a, r, b),
  // not r == a + 1. A known Between(a, r, b) is the term the exists needs, so r is its witness.
  lemma R2_bind(a: int, b: int)
    requires a + 1 < b
    ensures exists m :: Between(a, m, b)
  {
    // ? assert exists m :: Between(a, m, b);
    var r := R1_mid(a, b);   // ◀ R2
    // ? assert Between(a, r, b);
    // ? assert r == a + 1;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: two out-parameters `returns (m1: int, m2: int)`. A lemma call may assign an
  // out-parameter directly (`m1 := R1_mid(…);`), and the out-parameters are then fixed one by one.
  // The first line gives both a start value, so that each step can be toggled alone.
  lemma W1_two(a: int, b: int) returns (m1: int, m2: int)
    requires a + 2 < b
    ensures Between(a, m1, m2) && Between(m1, m2, b)
  {
    m1, m2 := a, b;
    m1 := R1_mid(a, b - 1);   // ◀ W1
    // ? assert m1 < b - 1;
    m2 := m1 + 1;             // ◀ W1
  }

  // W2 · R2 with two results: `var p, q := L(e);` binds both, in order (W1's m1 and m2). Its ensures
  // are known about p and q, but neither conjunct has the shape Between(a, t, b) that the exists
  // needs, so a witness assert names one. (The binding line is not a toggle: without it, p and q
  // do not exist and the file does not resolve.)
  lemma W2_gap(a: int, b: int)
    requires a + 2 < b
    ensures exists m :: Between(a, m, b)
  {
    var p, q := W1_two(a, b);
    // ? assert q == p + 1;
    // ? assert Between(a, p, b);
    assert Between(a, q, b);     // ◀ W2
  }
}
