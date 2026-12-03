/* Guide for M055 (Integer square root).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/05_number_theory_and_arithmetic/M055_integer_sqrt/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M055` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (quotients, no square roots).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, nat and int).
*/
module M055Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // No spec functions: every fact is written out inline. Part R finds the largest power of two
  // p <= n (so p <= n < 2 * p); Part W finds the quotient q = floor(n / d) for a divisor d >= 1
  // (so d * q <= n < d * (q + 1)).

  // ==== Part R ===============================================================================

  // R1 · `while G invariant J` changes the GOAL LIST: J before the first pass, J kept by one pass
  // (assuming J and G), and the code after the loop from J and NOT G. G may be any boolean
  // expression, a product included. So a postcondition "lower <= n < upper" splits in two: the
  // invariant gives one half, the false guard the other. Without J the verifier forgets what the
  // loop body changes about p (it keeps only simple facts such as p's type and bounds it infers by
  // itself), so the relation p <= n is lost; the false guard alone is all it has after the loop.
  method R1_exit(n: nat) returns (p: nat)
    requires n >= 1
    ensures p <= n < 2 * p
  {
    p := 1;
    while 2 * p <= n
      invariant p <= n            // ◀ R1
    {
      // ? assert 2 * p <= n;
      // ? assert !(2 * p <= n);
      p := 2 * p;
    }
    // ? assert n < 2 * p;
  }

  // R2 · `decreases e` on a loop changes the GOAL LIST: every pass must make e smaller, and e must
  // not go below 0 while the loop runs. For a guard that is a comparison, `A <= B` or `A < B`,
  // Dafny guesses e = B - A by itself (here it would guess n - 2 * p). For a guard in any other
  // form, such as a negation, it guesses nothing and you write e yourself. The probe also needs
  // p >= 1, which no invariant states: Dafny infers that bound by itself from p := 1 and
  // p := 2 * p (the first probe shows it).
  method R2_decreases(n: nat) returns (p: nat)
    requires n >= 1
    ensures p <= n < 2 * p
  {
    p := 1;
    while !(n < 2 * p)
      invariant p <= n
      decreases n - p             // ◀ R2
    {
      // ? assert p >= 1;
      // ? assert n - 2 * p < n - p;
      p := 2 * p;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: q = floor(n / d) by bisection, in O(log n) passes.
  //   the window lo < hi holds the answer: d * lo <= n (lo is small enough) and n < d * hi
  //   (hi is too big); it starts as [0, n + 1), and n < d * (n + 1) needs d >= 1 (R1);
  //   while the window has more than one candidate, test its midpoint and keep the half that
  //   still holds the answer; the guess for `lo + 1 < hi` is hi - (lo + 1), which shrinks (R2);
  //   after the loop lo + 1 >= hi and lo < hi, so hi == lo + 1 and lo is the answer (R1).
  method W1_quotient(n: nat, d: nat) returns (q: nat)
    requires d >= 1                           // ◀ W1
    ensures d * q <= n < d * (q + 1)
  {
    var lo: nat, hi: nat := 0, n + 1;
    // ? assert n < d * hi;
    while lo + 1 < hi
      invariant lo < hi
      invariant d * lo <= n                   // ◀ W1
      invariant n < d * hi                    // ◀ W1
    {
      var mid := (lo + hi) / 2;
      // ? assert lo < mid < hi;
      // ? assert d * mid <= n;
      if d * mid <= n { lo := mid; } else { hi := mid; }
    }
    // ? assert hi == lo + 1;
    q := lo;
  }
}
