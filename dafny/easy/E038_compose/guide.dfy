/* Guide for E038 (Compose).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E038_compose/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E038` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Compose/Twice).
Assumed: Dafny basics (functions, lemmas with `requires`/`ensures`, `forall` in a contract).
*/
module E038Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Shift(k) = the function that adds k to its argument (R2).
  // Plus(f, k) = the function that adds k to whatever f gives (W1).
  // Both are defined in their entries, because the body line is the step.

  // ==== Part R ===============================================================================

  // R1 · a parameter of function type, `f: int -> int`, and applying it, `f(x)`. `int -> int` is a
  // TOTAL function type: f(x) is defined for every int x, with no precondition and no heap reads.
  // A `requires` about f changes the CONTEXT: it is all the verifier knows about f. Without it f is
  // an arbitrary function, and the only thing known is that equal arguments give equal results.
  lemma R1_param(f: int -> int)
    requires forall x :: f(x) > x     // ◀ R1
    ensures f(f(0)) >= 2
  {
    // ? assert f(0) >= 1;
    // ? assert f(0) == 1;
    // ? assert f(3 - 3) == f(0);
  }

  // R2 · a function that returns a function, with a lambda `x => e` as its body. The lambda's
  // parameter type is inferred from the result type int -> int. The body changes the CONTEXT
  // everywhere: Shift(k) is that lambda, and applying it, Shift(10)(5), runs the lambda's body
  // with x = 5. A function written with no body is legal, but then Shift is an arbitrary function
  // of its type and nothing about Shift(10)(5) is known.
  function Shift(k: int): int -> int
  { x => x + k }                      // ◀ R2

  lemma R2_lambda(k: int)
    ensures Shift(10)(5) == 15
    ensures forall x :: Shift(k)(x) - k == x
  {
    // ? assert Shift(k) == (y => y + k);
    // ? assert Shift(1) == (x => 1 + x);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a function that takes a function and returns a new one. Inside its lambda it
  // applies its parameter f (R1), and a caller can pass it one of its own results: Plus(Plus(f, 1), 2).
  // The verifier unfolds both calls and both lambdas by itself. Two function values are known equal
  // only when they are the same lambda: "gives the same result everywhere" is not enough.
  function Plus(f: int -> int, k: int): int -> int
  { x => f(x) + k }                   // ◀ W1

  lemma W1_plus(f: int -> int)
    requires forall x :: f(x) >= 0    // ◀ W1
    ensures Plus(Plus(f, 1), 2)(7) >= 3
  {
    // ? assert Plus(Plus(f, 1), 2)(7) == f(7) + 3;
    // ? assert Plus(Plus(f, 1), 2) == Plus(f, 3);
  }
}
