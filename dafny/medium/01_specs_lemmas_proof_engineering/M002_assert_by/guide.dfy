/* Guide for M002 (Assert by).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/01_specs_lemmas_proof_engineering/M002_assert_by/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M002` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (Fibonacci numbers, no powers of 2).
Assumed: Dafny basics (functions, lemmas, methods, `requires`/`ensures`, `while` loops with invariants).
*/
module M002Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Fib(n) = the n-th Fibonacci number: 0, 1, 1, 2, 3, 5, 8, ... It grows, but not at every step
  // (Fib(1) == Fib(2) == 1), and the fact "n <= Fib(n) + 1" needs induction.
  function Fib(n: nat): nat { if n < 2 then n else Fib(n - 1) + Fib(n - 2) }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call changes the CONTEXT: `FibGe(n - 1);` inside FibGe's own body adds
  // FibGe's ensures at n - 1 (the induction hypothesis). `{:induction false}` turns off Dafny's
  // automatic induction, so the lemma is proved only by the calls you write. (Without the
  // attribute Dafny proves this lemma with an empty body.) The `if` is the base case: n < 2 needs
  // no call, and the recursion stops.
  lemma {:induction false} FibGe(n: nat)
    ensures n <= Fib(n) + 1
  {
    if n >= 2 {
      // ? assert n - 1 <= Fib(n - 1) + 1;
      FibGe(n - 1);             // ◀ R1
      // ? assert n <= Fib(n - 1) + 2;
    }
  }

  // R2 · `decreases e` on a loop changes the GOAL LIST: every pass must make e smaller, and e must
  // stay bounded below by 0. Dafny guesses e from a comparison guard such as `i < n` (it takes
  // n - i); when there is no guess (here a boolean guard) or the guess fails, you write e yourself.
  method R2_decreases(n: nat) returns (i: nat)
    ensures i == n
  {
    i := 0;
    var more := i < n;
    while more
      invariant i <= n && more == (i < n)
      decreases n - i           // ◀ R2
    {
      // ? assert i < n;
      i := i + 1;
      more := i < n;
    }
  }

  // R3 · `assert P by { L(x); }` changes the CONTEXT by P alone. Inside the block the lemma call
  // adds L's ensures at x; those facts prove P and are then forgotten. Afterwards only P is known.
  // (A bare `L(x);` would keep L's ensures in the context for the rest of the method.)
  method R3_assert_by(n: nat, x: nat)
    requires Fib(n) <= x
    ensures n <= x + 1
  {
    assert n <= x + 1 by { FibGe(n); }   // ◀ R3
    // ? assert n <= x + 1;
    // ? assert n <= Fib(n) + 1;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: return some j with Fib(j) > m by counting j up from 0.
  //   decreases: Dafny's own guess m - Fib(j) does not decrease (Fib(1) == Fib(2)), so write the
  //   measure m + 1 - j (R2);
  //   in the body: m + 1 - j must stay >= 0, so j <= m + 1 must be known. It follows from the guard
  //   Fib(j) <= m and the R1 lemma at j; bring in only that fact with assert ... by (R3).
  method W1_fib_above(m: nat) returns (j: nat)
    ensures Fib(j) > m
  {
    j := 0;
    while Fib(j) <= m
      decreases m + 1 - j                    // ◀ W1
    {
      // ? assert j <= m + 1;
      assert j <= m + 1 by { FibGe(j); }     // ◀ W1
      j := j + 1;
    }
  }
}
