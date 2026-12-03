/* Guide for E042 (Even plus even).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E042_even_plus_even/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E042` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (perfect squares, not evenness).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `ghost predicate`, `exists`, `assert`).
*/
module E042Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Mult3(n): n is a multiple of 3. Sq(n): n is a perfect square. Both say "there is some k", so
  // they are ghost predicates (no program can try every int k).
  ghost predicate Mult3(n: int) { exists k :: n == 3 * k }
  ghost predicate Sq(n: int) { exists k :: n == k * k }

  // ==== Part R ===============================================================================

  // R1 · `k :| P(k);` (assign such that) changes the CONTEXT: afterwards k is a value with P(k).
  // The verifier must know that such a value exists; here `requires Mult3(n)` says so. It already
  // knows "n == 3 * (something)", but that something has no name of its own. The `:|` line
  // gives it one, so the next line can build a witness from it (R2).
  // Usually you declare and choose at once, `var k :| n == 3 * k;`. Here k is declared first
  // (as 0) only so that the file still resolves when the step is commented out.
  lemma R1_such_that(n: int)
    requires Mult3(n)
    ensures Mult3(n + 3)
  {
    var k := 0;
    // ? assert Mult3(n);
    // ? assert n == 3 * k;
    // ? var j :| n + 3 == 3 * j;
    k :| n == 3 * k;                // ◀ R1
    // ? assert k == n / 3;
    assert n + 3 == 3 * (k + 1);
  }

  // R2 · a witness for an `exists` goal. To prove `exists k :: P(k)` the verifier needs a term t
  // with P(t) in front of it; it does not invent one (here t = 2 * m). `assert P(t);` changes the
  // GOAL into P(t), and afterwards the CONTEXT holds P(t), from which the `exists` follows.
  lemma R2_witness(m: int)
    ensures Mult3(6 * m)
  {
    assert 6 * m == 3 * (2 * m);    // ◀ R2
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the product of two perfect squares is a perfect square. Name each hypothesis's
  // witness (R1, the short form), then supply the conclusion's witness as a term in them (R2).
  lemma W1_square_product(a: int, b: int)
    requires Sq(a) && Sq(b)
    ensures Sq(a * b)
  {
    var i :| a == i * i;
    var j :| b == j * j;
    assert a * b == (i * j) * (i * j);   // ◀ W1
  }
}
