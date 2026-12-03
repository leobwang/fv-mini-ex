/* Guide for H004 (Pascal's triangle: generalize before you induct).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/01_specs_lemmas_proof_engineering/H004_pascal_row_sums/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H004` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no binomials, no row sums, no
  powers of 2).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, `if` expressions and statements,
`var` in expressions, lemma calls).
*/
module H004Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Four small recursive functions, each defined in the entry that teaches it; the lemmas are about them.
  //   R1_Two(n)     0, 2, 4, …: R1_Two(n - 1) + 2. Its value is 2 * n.
  //   R2_Cnt(n, m)  how many of 0, 1, …, m - 1 are below n, recursive on m (the second argument).
  //                 Its value is m up to m = n, and n from there on.
  //   R4_E(n, k)    a triangle like Pascal's with "the larger of" in place of "+": 1 at k == 0,
  //                 0 at n == 0 < k, otherwise the larger of R4_E(n - 1, k - 1) and R4_E(n - 1, k).
  //                 Its value is 1 for k <= n and 0 for k > n.
  //   R5_Gap(n, k)  for k <= n only: 0 at k == n, otherwise R5_Gap(n - 1, k) + 1. Its value is n - k.

  // ==== Part R ===============================================================================

  // R1 · `{:induction false}` and the induction hypothesis as a call change the CONTEXT. With the
  // attribute, Dafny does not try induction by itself: a fact about R1_Two(n - 1) becomes known
  // only when you call the lemma at n - 1. The call is guarded by `n > 0`, so n - 1 is a nat. The
  // verifier unfolds R1_Two(n) one level by itself (first probe), but knows nothing about
  // R1_Two(n - 1) before the call (second probe) and everything after it (third probe). Without
  // the attribute, Dafny's automatic induction proves this lemma with an empty body (last probe).
  function R1_Two(n: nat): nat { if n == 0 then 0 else R1_Two(n - 1) + 2 }

  lemma {:induction false} R1_TwoIs(n: nat)
    ensures R1_Two(n) == 2 * n
  {
    if n > 0 {
      // ? assert R1_Two(n) == R1_Two(n - 1) + 2;
      // ? assert R1_Two(n - 1) == 2 * (n - 1);
      R1_TwoIs(n - 1);            // ◀ R1
      // ? assert R1_Two(n - 1) == 2 * n - 2;
    }
  }

  // ? lemma R1_Auto(n: nat) ensures R1_Two(n) == 2 * n { }

  // R2 · generalizing before the induction changes the GOAL. R2_Tied ties the second argument to
  // the first (m = n + 1). Induction on n fails (the probe R2_Direct): R2_Cnt unfolds along m,
  // from R2_Cnt(n, n + 1) to R2_Cnt(n, n) (the first probe), and never changes its first argument
  // to n - 1, which is all the hypothesis R2_Direct(n - 1) talks about. So prove a statement for EVERY m
  // (R2_CntIs, by induction on m), then use it at the one m you need.
  function R2_Cnt(n: nat, m: nat): nat
  {
    if m == 0 then 0 else R2_Cnt(n, m - 1) + (if m - 1 < n then 1 else 0)
  }

  lemma {:induction false} R2_CntIs(n: nat, m: nat)
    ensures R2_Cnt(n, m) == if m <= n then m else n
  {
    if m > 0 {
      R2_CntIs(n, m - 1);         // ◀ R2
    }
  }

  lemma {:induction false} R2_Tied(n: nat)
    ensures R2_Cnt(n, n + 1) == n
  {
    // ? assert R2_Cnt(n, n + 1) == R2_Cnt(n, n);
    R2_CntIs(n, n + 1);           // ◀ R2
  }

  // ? lemma {:induction false} R2_Direct(n: nat) ensures R2_Cnt(n, n + 1) == n { if n > 0 { R2_Direct(n - 1); } }

  // R3 · `calc { e0; == e1; == { hint } e2; }` changes the GOAL: the equation e0 == e2 becomes a
  // chain of steps, each proved on its own, and a hint (a lemma call in braces) is known only in
  // its own step. Unhinted steps are unfoldings the verifier does by itself. Without the hint,
  // the error points at the one step that needs it.
  lemma {:induction false} R3_TwoNext(n: nat)
    ensures R1_Two(n + 1) == 2 * n + 2
  {
    calc {
      R1_Two(n + 1);
    ==
      R1_Two(n) + 2;
    == { R1_TwoIs(n); }           // ◀ R3
      2 * n + 2;
    }
  }

  // R4 · an induction that follows a two-argument recursion changes the CONTEXT once per call:
  // R4_E(n, k) unfolds to the larger of R4_E(n - 1, k - 1) and R4_E(n - 1, k), so the proof needs
  // the hypothesis at BOTH arguments, one call each. Each call must meet the lemma's requires:
  // k > n gives k - 1 > n - 1 and k > n - 1. (k - 1 is a nat here because k > n >= 0.)
  function R4_E(n: nat, k: nat): nat
  {
    if k == 0 then 1
    else if n == 0 then 0
    else var a := R4_E(n - 1, k - 1); var b := R4_E(n - 1, k); if a >= b then a else b
  }

  lemma {:induction false} R4_EZero(n: nat, k: nat)
    requires k > n
    ensures R4_E(n, k) == 0
  {
    if n > 0 {
      // ? assert R4_E(n - 1, k - 1) == 0;
      R4_EZero(n - 1, k - 1);     // ◀ R4
      R4_EZero(n - 1, k);         // ◀ R4
      // ? assert R4_E(n - 1, k - 1) == 0 && R4_E(n - 1, k) == 0;
    }
  }

  // R5 · a case split that keeps a recursive call legal changes the GOAL LIST: every call adds the
  // goal "the callee's requires holds here". With `requires k <= n`, the call at (n - 1, k) needs
  // k <= n - 1, so it goes in the case k < n; the edge k == n is its own case (here R5_Gap(n, n)
  // unfolds to 0 by itself). Guarding by n > 0 only (the probe R5_Bad) keeps n - 1 a nat but not
  // the requires.
  function R5_Gap(n: nat, k: nat): nat
    requires k <= n
  {
    if k == n then 0 else R5_Gap(n - 1, k) + 1
  }

  lemma {:induction false} R5_GapIs(n: nat, k: nat)
    requires k <= n
    ensures R5_Gap(n, k) == n - k
  {
    if k < n {
      R5_GapIs(n - 1, k);         // ◀ R5
    }
  }

  // ? lemma {:induction false} R5_Bad(n: nat, k: nat) requires k <= n ensures R5_Gap(n, k) == n - k { if n > 0 { R5_Bad(n - 1, k); } }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: R2_Tied again, by the route that needs no closed form. When nothing simple
  // holds for R2_Cnt(n, m) at every m, relate neighbouring first arguments (n + 1 and n) at every
  // m instead:
  //   W1_Shift: R2_Cnt(n + 1, m + 1) == R2_Cnt(n, m) + 1, by induction on m             (R2);
  //   its step as a calc, the hypothesis at m - 1 as the hint of the one step that uses it (R3);
  //   W1_Tied: induction on n (R1): the hypothesis at n - 1 plus W1_Shift at (n - 1, n).
  lemma {:induction false} W1_Shift(n: nat, m: nat)
    ensures R2_Cnt(n + 1, m + 1) == R2_Cnt(n, m) + 1
  {
    if m > 0 {
      calc {
        R2_Cnt(n + 1, m + 1);
      ==
        R2_Cnt(n + 1, m) + (if m < n + 1 then 1 else 0);
      == { W1_Shift(n, m - 1); }  // ◀ W1
        R2_Cnt(n, m - 1) + 1 + (if m - 1 < n then 1 else 0);
      ==
        R2_Cnt(n, m) + 1;
      }
    }
  }

  lemma {:induction false} W1_Tied(n: nat)
    ensures R2_Cnt(n, n + 1) == n
  {
    if n > 0 {
      W1_Tied(n - 1);             // ◀ W1
      W1_Shift(n - 1, n);         // ◀ W1
    }
  }

  // W2 · R4 + R5: R4_E(n, k) == 1 for k <= n.
  //   the two hypothesis calls of R4, at (n - 1, k - 1) and (n - 1, k), are legal only for
  //   0 < k < n                                                                             (R5);
  //   k == 0 unfolds to 1 by itself;
  //   the edge k == n: the hypothesis at (n - 1, k - 1) is legal, the one at (n - 1, k) is not
  //   (the probe), and R4_EZero supplies R4_E(n - 1, n) == 0 instead                      (R4).
  lemma {:induction false} W2_EOne(n: nat, k: nat)
    requires k <= n
    ensures R4_E(n, k) == 1
  {
    if k == 0 {
    } else if k == n {
      // ? W2_EOne(n - 1, k);
      W2_EOne(n - 1, k - 1);      // ◀ W2
      R4_EZero(n - 1, k);         // ◀ W2
    } else {
      W2_EOne(n - 1, k - 1);
      W2_EOne(n - 1, k);          // ◀ W2
    }
  }
}
