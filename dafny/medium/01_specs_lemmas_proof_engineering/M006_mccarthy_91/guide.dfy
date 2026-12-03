/* Guide for M006 (McCarthy 91: termination needs the postcondition).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/01_specs_lemmas_proof_engineering/M006_mccarthy_91/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M006` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no M, no 91).
Assumed: Dafny basics (functions, lemmas, `ensures`, `if` expressions, lemma calls, a plain
`decreases` on a parameter).
*/
module M006Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Three small recursive functions, each defined in the entry that teaches it; the lemmas are about them.
  //   R1_Up(n)  climbs to 50: n itself from 50 on, otherwise R1_Up(n + 1). Its argument goes UP.
  //   R2_Z(n)   is 0 for every n, by a detour: R2_Z(n) = R2_Z(R2_Z(n - 1)) for n > 0 (nested call).
  //   W1_G(n)   both at once: n from 10 on, otherwise W1_G(W1_G(n + 1)). Its value is max(n, 10).

  // ==== Part R ===============================================================================

  // R1 · `decreases e` with an expression e changes the GOAL LIST: at every recursive call, e at the
  // call's arguments must be smaller than e here, and e here must be >= 0 (an int measure must be
  // bounded below). Without a clause Dafny uses the parameter n, which goes UP at the call
  // R1_Up(n + 1). The distance to the stopping point, 50 - n, goes down by 1 and is >= 1 whenever
  // the call happens (n < 50 there). The probe shows a measure that is too small: 48 - n is
  // negative at n = 49, where the call still happens.
  function R1_Up(n: int): int
    decreases 50 - n        // ◀ R1
  {
    if n >= 50 then n else R1_Up(n + 1)
  }

  // ? function R1_Bad(n: int): int decreases 48 - n { if n >= 50 then n else R1_Bad(n + 1) }

  // R2 · `ensures P(F(n))` on a recursive function (P a property of the value F(n)) changes the
  // CONTEXT of its own body: at every recursive call inside the body, the verifier knows the
  // callee's ensures (it is the induction hypothesis of the termination proof). That matters for
  // a NESTED call F(F(x)): the outer call's argument is the VALUE of the inner call, and the
  // decreases check needs a bound on that value.
  // Here the measure is n (the default), and the outer call R2_Z(R2_Z(n - 1)) needs
  // R2_Z(n - 1) < n. R2_Z's own ensures says so: the bound is part of the definition (intrinsic).
  // A lemma proved afterwards (extrinsic) is not available inside the body unless the body calls it.
  function R2_Z(n: nat): nat
    ensures R2_Z(n) <= n    // ◀ R2
  {
    if n == 0 then 0
    else
      // ? assert R2_Z(n - 1) <= n - 1;
      R2_Z(R2_Z(n - 1))
  }

  // R3 · `decreases e` on a LEMMA changes the GOAL LIST the same way as on a function: every
  // recursive lemma call must make e smaller, keeping e >= 0. A lemma whose induction goes UP
  // (from n to n + 1, towards 50) needs the measure 50 - n just like R1_Up. `{:induction false}`
  // turns off Dafny's automatic induction, so the induction hypothesis is the call you write. With
  // automatic induction ON, a `decreases 50 - n` and an empty body are enough (the second probe).
  lemma {:induction false} R3_UpIs(n: int)
    ensures R1_Up(n) == if n >= 50 then n else 50
    decreases 50 - n        // ◀ R3
  {
    if n < 50 {
      // ? assert R1_Up(n) == R1_Up(n + 1);
      R3_UpIs(n + 1);       // ◀ R3
    }
  }

  // ? lemma R3_Auto(n: int) ensures R1_Up(n) == (if n >= 50 then n else 50) decreases 50 - n { }

  // R4 · a recursive lemma call at a COMPUTED argument, `L(F(x));`, changes the CONTEXT: L's ensures
  // at the value F(x) become known. Its termination check asks that the measure at F(x) be smaller,
  // and that uses what is known about the VALUE F(x): here R2_Z's ensures gives R2_Z(n - 1) < n.
  // Unfolded once, R2_Z(n) is R2_Z(v) with v = R2_Z(n - 1), so the lemma at v is exactly R2_Z(n).
  lemma {:induction false} R4_ZIsZero(n: nat)
    ensures R2_Z(n) == 0
  {
    if n > 0 {
      // ? assert R2_Z(n) == R2_Z(R2_Z(n - 1));
      R4_ZIsZero(R2_Z(n - 1));    // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: W1_G(n) is n from 10 on, otherwise W1_G(W1_G(n + 1)).
  //   measure: the distance 10 - n to the stopping point, >= 1 whenever a call happens   (R1);
  //   the inner call W1_G(n + 1) has measure 10 - (n + 1) < 10 - n: fine with R1 alone;
  //   the outer call needs 10 - W1_G(n + 1) < 10 - n, i.e. W1_G(n + 1) > n: a lower bound
  //   on the function's value, given as its own ensures                                 (R2).
  //   The bound need not be the exact value: W1_G(n) >= n is enough.
  function W1_G(n: int): int
    ensures W1_G(n) >= n    // ◀ W1
    decreases 10 - n        // ◀ W1
  {
    if n >= 10 then n else W1_G(W1_G(n + 1))
  }

  // W2 · R3 + R4: W1_G(n) >= 10 for every n, proved outside W1_G, by induction UP towards 10.
  //   measure of the lemma: 10 - n, as for the function                                 (R3);
  //   unfolded once (n < 10), W1_G(n) is W1_G(v) with v = W1_G(n + 1): call the lemma at
  //   the computed value v. That call terminates because 10 - v < 10 - n, i.e. v > n,
  //   which is W1_G's ensures at n + 1                                                  (R4).
  lemma {:induction false} W2_GAtLeast10(n: int)
    ensures W1_G(n) >= 10
    decreases 10 - n               // ◀ W2
  {
    if n < 10 {
      W2_GAtLeast10(W1_G(n + 1));  // ◀ W2
    }
  }
}
