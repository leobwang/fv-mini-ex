/* Guide for M012 (Function by method).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/01_specs_lemmas_proof_engineering/M012_function_by_method/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M012` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Fib, no sum of squares).
Assumed: Dafny basics (functions, methods, `requires`/`ensures`, loops with invariants).
*/
module M012Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Pow2(n) = 2^n, recursing one step back.
  function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }

  // Lucas(n): 2, 1, 3, 4, 7, 11, ... Each value is the sum of the TWO before it.
  function Lucas(n: nat): nat {
    if n == 0 then 2 else if n == 1 then 1 else Lucas(n - 1) + Lucas(n - 2)
  }

  // ==== Part R ===============================================================================

  // R1 · `function F(x) { e } by method { body }` changes the GOAL LIST. F has two bodies: the
  // expression e is what F means (callers and proofs see only e), and the method body is what
  // compiled code runs. The method body gets one goal, like a hidden `ensures`: every `return v;`
  // must give v == e. Dafny reports a miss as a postcondition whose related location is the line
  // `by method`. The body has no named result: it ends with `return v;`.
  function R1_Max(a: int, b: int): int
  {
    if a < b then b else a
  }
  by method
  {
    if a < b { return b; }      // ◀ R1
    // ? assert a >= b;
    return a;
  }

  // Callers see the expression, never the method body.
  lemma R1_caller()
  {
    // ? assert R1_Max(3, 7) == 7;
  }

  // R2 · a loop invariant that ties a local to the function at the loop index, `p == F(i)`,
  // changes the GOAL LIST (the three loop goals). It is kept by one pass because the verifier
  // unfolds F(i + 1) one level by itself: F(i + 1) is defined from F(i).
  method R2_pow(n: nat) returns (p: nat)
    ensures p == Pow2(n)
  {
    p := 1;
    for i := 0 to n
      invariant p == Pow2(i)        // ◀ R2
    {
      // ? assert Pow2(i + 1) == 2 * Pow2(i);
      p := 2 * p;
    }
  }

  // R3 · simultaneous assignment `x, y := e1, e2;` changes the CONTEXT: both right-hand sides are
  // evaluated with the OLD values, then both variables change at once.
  method R3_shift(a: int, b: int) returns (x: int, y: int)
    ensures x == b && y == a + b
  {
    x, y := a, b;
    x, y := y, x + y;               // ◀ R3
  }

  // Two separate assignments are not the same: the second one already sees the new x.
  method R3_sequential(a: int, b: int) returns (x: int, y: int)
  {
    x, y := a, b;
    x := y;
    y := x + y;
    // ? assert y == a + b;
    // ? assert y == b + b;
  }

  // R4 · a function that looks back TWO steps needs an invariant on two consecutive values,
  // `x == F(i)` and `y == F(i + 1)`. It changes the GOAL LIST: with only `x == F(i)`, one pass
  // must produce F(i + 1) from nothing it knows. With both, F(i + 2) unfolds to y + x.
  method R4_lucas(n: nat) returns (x: nat)
    ensures x == Lucas(n)
  {
    var y := 1;
    x := 2;
    for i := 0 to n
      invariant x == Lucas(i)
      invariant y == Lucas(i + 1)   // ◀ R4
    {
      // ? assert x + y == Lucas(i + 2);
      x, y := y, x + y;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3 + R4: Pell(n): 0, 1, 2, 5, 12, ... (twice the previous plus the one before),
  // with a loop carrying two consecutive values as its by method.
  function Pell(n: nat): nat
  {
    if n < 2 then n else 2 * Pell(n - 1) + Pell(n - 2)
  }
  by method
  {
    var x: nat, y: nat := 0, 1;
    for i := 0 to n
      invariant x == Pell(i) && y == Pell(i + 1)   // ◀ W1
    {
      x, y := y, 2 * y + x;         // ◀ W1
    }
    return x;
  }

  // W2 · R1 + R2: Tri(n) = 0 + 1 + ... + n, defined recursively, with a loop as its by method.
  //   the loop counts i = 1 .. n, so before pass i the total holds Tri(i - 1);
  //   after the loop (i = n + 1) that is Tri(n), the value R1 asks the return to give.
  function Tri(n: nat): nat
  {
    if n == 0 then 0 else n + Tri(n - 1)
  }
  by method
  {
    var t := 0;
    for i := 1 to n + 1
      // ? invariant t == Tri(i)
      invariant t == Tri(i - 1)     // ◀ W2
    {
      t := t + i;
    }
    // ? assert t == Tri(n);
    return t;
  }
}
