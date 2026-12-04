/* Guide for E091 (A composite witness).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole lemma shows an alternative proof on purpose; most of them fail.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E091_composite_witness/guide.dfy` verifies the
    file as it stands; `tools/guide_sync.py -v dafny E091` runs every experiment and prints what
    it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on a forall whose bound variable is the modulus, as in the exercise
(no primes).
Assumed: Dafny basics (lemmas with `requires` and `ensures`, `assert`, ghost predicates), and
Dafny's `%` (Euclidean remainder; with a positive modulus it lies in 0 .. modulus - 1).
*/
module E091Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Two predicates whose body is a forall over a bounded range of integers.
  //   SevenFree(lo, hi) = no multiple of 7 lies in lo .. hi - 1 (the bound variable is the number
  //                       divided);
  //   AllRem1(n, hi)    = n leaves remainder 1 for every modulus 2 .. hi - 1 (the bound variable is
  //                       the modulus).
  ghost predicate SevenFree(lo: int, hi: int) { forall x :: lo <= x < hi ==> x % 7 != 0 }

  ghost predicate AllRem1(n: int, hi: int) { forall m :: 2 <= m < hi ==> n % m == 1 }

  // ==== Part R ===============================================================================

  // R1 · a forall predicate on numbers. Proving it HOLDS needs no step: the verifier checks a
  // bounded forall on literal bounds by itself (R1_holds). Proving it FAILS, `!SevenFree(20, 30)`,
  // changes the GOAL to an exists: "some x with 20 <= x < 30 has x % 7 == 0". The verifier never
  // searches for that x, not even among ten candidates. `assert 21 % 7 == 0;` hands it one: the
  // forall applied at x = 21 says 21 % 7 != 0, which the assert contradicts.
  lemma R1_holds()
  {
    // ? assert SevenFree(15, 21);
    // ? assert AllRem1(61, 7);
  }

  lemma R1_refute()
    ensures !SevenFree(20, 30)
  {
    // ? assert exists x :: 20 <= x < 30 && x % 7 == 0;
    assert 21 % 7 == 0;                             // ◀ R1
  }

  // R2 · mentioning the term `21 % 7` changes the CONTEXT: a forall is applied only at terms that
  // occur in the proof and match its body's shape (here `x % 7`, the trigger). So what refutes the
  // forall is the TERM, not the fact asserted about it: a plain `var` that names the remainder
  // works as well. A product `3 * 7`, or knowing n == 21 for a variable n, mentions no `_ % 7`
  // and does not help; a hypothesis that mentions `n % 7` does.
  lemma R2_term()
    ensures !SevenFree(20, 30)
  {
    var r := 21 % 7;                                // ◀ R2
  }
  // ? lemma R2_product() ensures !SevenFree(20, 30) { assert 21 == 3 * 7; }
  // ? lemma R2_value(n: int) requires n == 21 ensures !SevenFree(20, 30) { }
  // ? lemma R2_hyp(n: int) requires 20 <= n < 30 && n % 7 == 0 ensures !SevenFree(20, 30) { }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 when the bound variable is the MODULUS. `!AllRem1(25, 6)` asks for a modulus m
  // in 2 .. 5 with 25 % m != 1. The term to mention is `25 % m` at that m, which is 5. An instance
  // that is not a counterexample (`25 % 4 == 1` is true) is a term too, but the forall holds there
  // and refutes nothing.
  lemma W1_modulus()
    ensures !AllRem1(25, 6)
  {
    assert 25 % 5 == 0;                             // ◀ W1
  }
  // ? lemma W1_not_a_witness() ensures !AllRem1(25, 6) { assert 25 % 4 == 1; }
}
