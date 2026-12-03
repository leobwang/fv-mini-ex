/* Guide for E016 (A square witness).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E016_square_witness/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E016` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no squares).
Assumed: Dafny basics (methods, `requires`/`ensures`, recursive functions, lemmas with an empty body).
*/
module E016Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Tri(n) = 0 + 1 + ... + n, the n-th triangular number: Tri(0) = 0, Tri(4) = 10.
  // On a symbolic argument the verifier unfolds Tri only about two levels by itself, so
  // Tri(n + 3) is three unfoldings away from Tri(n): too far without help.
  function Tri(n: nat): nat { if n == 0 then 0 else Tri(n - 1) + n }

  // ==== Part R ===============================================================================

  // R1 · a lemma body is its proof, and `assert F;` in it is one proof step. The lemma's `ensures`
  // is the GOAL LIST; nothing runs. `assert F;` adds a GOAL (prove F here, from what is known so
  // far), then changes the CONTEXT: F is known for the lines after it. A step can bridge a gap
  // the verifier cannot cross in one go, here three unfoldings of Tri.
  lemma R1_step(n: nat)
    ensures Tri(n + 3) == Tri(n) + 3 * n + 6
  {
    // ? assert Tri(n + 3) == Tri(n) + 3 * n + 6;
    // ? assert Tri(n + 3) == Tri(n + 1) + 2 * n + 5;
    assert Tri(n + 1) == Tri(n) + n + 1;   // ◀ R1
  }

  // R2 · a witness for `exists x :: P(x)` changes the CONTEXT. The verifier never guesses a value
  // for x: it tries only the terms that already appear in the proof, and only those that match
  // the term inside the existential (here Tri(_)). `assert P(c);` for a concrete c puts the term
  // Tri(c) in the proof and proves P(c); then `exists x :: P(x)` follows with x = c.
  lemma R2_witness()
    ensures exists n: nat :: Tri(n) == 10
  {
    // ? assert exists n: nat :: Tri(n) == 10;
    // ? assert Tri(3) == 10;
    assert Tri(4) == 10;                   // ◀ R2
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a witness that depends on the parameter n. The value j = n + 4 works, but
  // proving Tri(n + 4) == … needs a step first (R1); the second assert then names the witness
  // and proves the existential's body at it (R2).
  lemma W1_witness(n: nat)
    ensures exists j: nat :: Tri(j) == Tri(n) + 4 * n + 10
  {
    assert Tri(n + 2) == Tri(n) + 2 * n + 3;        // ◀ W1
    // ? assert Tri(n + 4) == Tri(n + 2) + 2 * n + 7;
    assert Tri(n + 4) == Tri(n) + 4 * n + 10;       // ◀ W1
    // ? assert exists j: nat :: j > n && Tri(j) == Tri(n) + 4 * n + 10;
  }
}
