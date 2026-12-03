/* Guide for E076 (Unfolding depth).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E076_unfolding_depth/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E076` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no powers of two).
Assumed: Dafny basics (lemmas, `ensures`, recursive functions, `if … then … else`, `calc` (E018)).
*/
module E076Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Triple(n) = 3 + 3 + ... + 3 (n times), defined by recursion on n. Unfolding it once turns
  // Triple(k + 1) into Triple(k) + 3.
  function Triple(n: nat): nat { if n == 0 then 0 else Triple(n - 1) + 3 }

  // ==== Part R ===============================================================================

  // R1 · how deep the verifier unfolds a recursive function (no step: probes only). Every call of
  // Triple on a symbolic argument that is written in the goal, or in an assert, goes into the
  // CONTEXT together with its definition unfolded TWO levels: Triple(n + 2) == Triple(n + 1) + 3
  // and Triple(n + 1) == Triple(n) + 3. The call at the bottom, Triple(n), is not unfolded further,
  // and nothing is unfolded upwards. So a two-level fact verifies with an empty body, a
  // three-level fact does not, and a fact that needs induction does not either.
  lemma R1_depth(n: nat)
    ensures Triple(n + 2) == Triple(n) + 6
  {
    // ? assert Triple(n + 3) == Triple(n) + 9;
    // ? assert Triple(n) == 3 * n;
  }

  // R2 · an intermediate `assert` changes the CONTEXT twice. First it is a goal of its own, so it
  // must be within reach (at most two levels). Then it is known, and every call written in it gets
  // its own two levels of unfolding. Triple(n + 4) unfolds down to Triple(n + 2); the assert
  // mentions Triple(n + 2), which unfolds down to Triple(n); the gap is closed.
  lemma R2_middle(n: nat)
    ensures Triple(n + 4) == Triple(n) + 12
  {
    // ? assert Triple(n + 4) == Triple(n + 1) + 9;
    assert Triple(n + 2) == Triple(n) + 6;     // ◀ R2
  }

  // R3 · `{:fuel F, k}` on a lemma changes the CONTEXT for that lemma only: calls of F unfold
  // k + 1 levels instead of 2. Here k = 3 gives four levels (k = 2 is one short). The exercise's
  // lemma header is frozen, so this attribute can only go on a helper lemma of your own, which the
  // exercise's lemma then calls.
  lemma
    {:fuel Triple, 3}                          // ◀ R3
    R3_fuel(n: nat)
    ensures Triple(n + 4) == Triple(n) + 12
  {
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 as a calc: one line every two levels. Each calc step is proved on its own, so
  // each step must be within the two-level reach of R1; the lines in between are the R2 middle
  // terms. Removing either middle line leaves a four-level step that fails.
  lemma W1_calc(n: nat)
    ensures Triple(n + 6) == Triple(n) + 18
  {
    calc {
      Triple(n + 6);
      == Triple(n + 4) + 6;                    // ◀ W1
      == Triple(n + 2) + 12;                   // ◀ W1
      == Triple(n) + 18;
    }
  }
}
