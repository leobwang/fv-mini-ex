/* Guide for M057 (Sum of cubes).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/05_number_theory_and_arithmetic/M057_sum_of_cubes/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M057` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no cubes, no 1 + 2 + ... + n).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, `if`, integer arithmetic).
*/
module M057Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Odds(n) = 1 + 3 + 5 + ... + (2n - 1), the sum of the first n odd numbers (it equals n * n).
  function Odds(n: nat): nat { if n == 0 then 0 else Odds(n - 1) + 2 * n - 1 }

  // SumSq(n) = 1 * 1 + 2 * 2 + ... + n * n.
  function SumSq(n: nat): nat { if n == 0 then 0 else SumSq(n - 1) + n * n }

  // Fourth(n) adds (2k - 1) * (2k(k - 1) + 1) for k = 1 .. n; each term is k^4 - (k - 1)^4, so
  // Fourth(n) == n^4. Every term is written with nat-safe factors (k - 1 >= 0 for k >= 1).
  function Fourth(n: nat): nat { if n == 0 then 0 else Fourth(n - 1) + (2 * n - 1) * (2 * n * (n - 1) + 1) }

  // ==== Part R ===============================================================================

  // R1 · a lemma that calls itself on n - 1 changes the CONTEXT: the call `R1_sumsq(n - 1);` puts
  // the lemma's own ensures at n - 1 into the context (the induction hypothesis). The verifier
  // checks that n - 1 is smaller and still a nat (inside `if n > 0`), so the recursion is a proof
  // by induction; the case n = 0 is the base case. `{:induction false}` turns off Dafny's automatic
  // induction, which would otherwise supply this call by itself.
  lemma {:induction false} R1_sumsq(n: nat)
    ensures 6 * SumSq(n) == n * (n + 1) * (2 * n + 1)
  {
    if n > 0 {
      // ? assert SumSq(n) == SumSq(n - 1) + n * n;
      // ? assert 6 * SumSq(n - 1) == (n - 1) * n * (2 * n - 1);
      R1_sumsq(n - 1);   // ◀ R1
    }
  }

  // R2 · a helper lemma you state yourself, then call, changes the CONTEXT: `OddsSq(2 * k);` puts
  // OddsSq's ensures at the argument 2 * k into the context, and at no other argument. A helper
  // without `{:induction false}` may have an empty body when its proof is a plain induction on n:
  // Dafny's automatic induction does it (the probe in OddsSq's header turns that off).
  lemma
    // ? {:induction false}
    OddsSq(n: nat)
    ensures Odds(n) == n * n
  {}

  lemma R2_call(k: nat)
    ensures Odds(2 * k) == 4 * k * k
  {
    // ? assert Odds(2 * k) == (2 * k) * (2 * k);
    OddsSq(2 * k);   // ◀ R2
    // ? assert Odds(k) == k * k;
  }

  // R3 · `calc { e0; == { hint } e1; == e2; }` changes the GOAL: the equation e0 == e2 becomes a
  // chain of steps, each proved on its own. A hint `{ L(x); }` written between two lines adds L's
  // ensures at x for that one step only. After the calc the verifier knows e0 == e2, but not the
  // hint's fact. (`{:induction false}` is kept for symmetry with the exercise; without it, the
  // step off still fails, reported as "out of resource" on R3_calc instead of on the calc step.)
  lemma {:induction false} R3_calc(n: nat)
    ensures Odds(n) * Odds(n) == n * n * n * n
  {
    calc {
      Odds(n) * Odds(n);
      == { OddsSq(n); }   // ◀ R3
      (n * n) * (n * n);
      == n * n * n * n;
    }
    // ? assert Odds(n) == n * n;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: Fourth(n) == Odds(n) * Odds(n), by induction on n.
  //   name b := Odds(n - 1), so Odds(n) == b + 2 * n - 1;
  //   the helper OddsSq at n - 1 gives b == (n - 1) * (n - 1) (R2);
  //   a calc expands the square; the induction hypothesis (R1) is the hint of the step that
  //   replaces b * b by Fourth(n - 1) (R3); the last step is arithmetic with the helper fact.
  lemma {:induction false} W1_fourth(n: nat)
    ensures Fourth(n) == Odds(n) * Odds(n)
  {
    if n > 0 {
      var b := Odds(n - 1);
      OddsSq(n - 1);                                                         // ◀ W1
      // ? assert b == (n - 1) * (n - 1);
      calc {
        Odds(n) * Odds(n);
        == (b + 2 * n - 1) * (b + 2 * n - 1);
        == b * b + 2 * (2 * n - 1) * b + (2 * n - 1) * (2 * n - 1);
        == { W1_fourth(n - 1); }                                             // ◀ W1
        Fourth(n - 1) + 2 * (2 * n - 1) * b + (2 * n - 1) * (2 * n - 1);
        == Fourth(n);
      }
    }
  }
}
