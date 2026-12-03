/* Guide for E004 (Leap year).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E004_leap_year/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E004` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no years, no calendar).
Assumed: E001–E003: methods, `ensures`, `if`, functions, and the operators `&& || !`.
*/
module E004Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Teen(age): 13 to 19 inclusive (R2). MarketDay(d): days are numbered 0, 1, 2, … with d % 7 == 0
  // a Monday; the market opens Monday to Friday, except every 10th day (W1).

  // ==== Part R ===============================================================================

  // R1 · `lemma L(x: int) requires P ensures Q { }` changes the GOAL LIST: a lemma is a proof, not
  // code. Its `ensures` must hold for every x that satisfies its `requires` (which adds P to the
  // CONTEXT). With an empty body the verifier must prove Q from P alone; when it can, there is
  // nothing to write. Callers then know Q (ANNOTATION_EFFECTS.md: a lemma call).
  lemma R1_lemma(x: int)
    requires x > 3            // ◀ R1
    ensures 2 * x > 6
  {
    // ? assert x > 0;
    // ? assert x > 5;
  }

  // R2 · `predicate P(x: int) { body }` is a function returning bool. It changes the CONTEXT at
  // every use: P(e) unfolds to the body with x replaced by e. A lemma whose `ensures` names
  // concrete values (`P(15) && !P(12)`) is a TEST: its empty body verifies exactly when the
  // body gives those answers. Dafny lets a conjunction start with `&&` (and a disjunction with
  // `||`), one rule per line, so each rule below can be commented out on its own.
  predicate Teen(age: int)
  {
    && 13 <= age              // ◀ R2
    && age <= 19              // ◀ R2
  }

  lemma R2_tests()
    ensures Teen(13) && Teen(19)
    ensures !Teen(12) && !Teen(20)
  {
    // ? assert Teen(15);
    // ? assert Teen(21);
  }

  // R3 · `x % m` (remainder) for a constant m > 0 is always in 0 .. m - 1, also for negative x
  // (-7 % 4 == 1, because -7 == 4 * (-2) + 1), and `x % m == 0` says "m divides x". The step is
  // the hypothesis the % facts are derived from; the % reasoning itself needs no step of yours,
  // because the verifier knows these facts by itself for a constant m (the ✓ probes show this).
  lemma R3_mod(x: int)
    requires x % 10 == 3      // ◀ R3
    ensures x % 5 == 3
  {
    // ? assert x % 2 == 1;
    // ? assert (x + 20) % 10 == 3;
    // ? assert -7 % 4 == 1;
    // ? assert -7 % 4 == -3;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: a rule with an exception, "Monday to Friday, except every 10th day", is
  // the rule && the exception negated. The test lemma catches a missing rule; the second lemma
  // is about EVERY d, and verifies with an empty body because 70 is a multiple of both 7 and 10.
  predicate MarketDay(d: int)
  {
    && d % 7 < 5              // ◀ W1
    && d % 10 != 0            // ◀ W1
  }

  lemma W1_tests()
    ensures MarketDay(1) && MarketDay(11)
    ensures !MarketDay(5) && !MarketDay(10)
  {
  }

  lemma W1_period(d: int)
    ensures MarketDay(d) == MarketDay(d + 70)
  {
    // ? assert MarketDay(d) == MarketDay(d + 7);
    // ? assert MarketDay(d) == MarketDay(d + 140);
  }
}
