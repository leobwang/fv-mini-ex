/* Guide for M054 (Fibonacci).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/05_number_theory_and_arithmetic/M054_fibonacci/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M054` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Fibonacci numbers).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops, recursive functions).
*/
module M054Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Pow2(n) = 2^n, defined recursively: each value from the one before.
  function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }

  // Sq(n) = n * n, built by adding odd numbers: Sq(n + 1) = Sq(n) + Odd(n), where Odd(n) = 2n + 1
  // is itself defined recursively. Sq needs a SECOND running value to be computed in a loop.
  function Odd(n: nat): nat { if n == 0 then 1 else Odd(n - 1) + 2 }
  function Sq(n: nat): nat { if n == 0 then 0 else Sq(n - 1) + Odd(n - 1) }

  // Trib(n) = the tribonacci numbers 0, 0, 1, 1, 2, 4, 7, 13, …: each is the sum of the three before.
  function Trib(n: nat): nat {
    if n < 2 then 0 else if n == 2 then 1 else Trib(n - 1) + Trib(n - 2) + Trib(n - 3)
  }

  // ==== Part R ===============================================================================

  // R1 · `for i := 0 to n` with `invariant p == F(i)` changes the GOAL LIST: the loop is replaced by
  // two proof obligations ("p == F(0) on entry"; "p == F(i) plus one pass gives p == F(i + 1)"),
  // and then the code after the loop may assume p == F(n) (the invariant at i = n). For the second
  // obligation the verifier unfolds F(i + 1) by itself, so the body only has to compute F(i + 1)
  // from F(i). It unfolds only a level or two: F(i + 3) is out of reach (second probe). The loop
  // index is the argument of F.
  method R1_track(n: nat) returns (p: nat)
    ensures p == Pow2(n)
  {
    p := 1;
    for i := 0 to n
      invariant p == Pow2(i)        // ◀ R1
    {
      // ? assert Pow2(i + 1) == 2 * Pow2(i);
      // ? assert Pow2(i + 3) == 8 * Pow2(i);
      p := 2 * p;
    }
    // ? assert p == Pow2(n);
  }

  // R2 · `x, y := e1, e2;` (simultaneous assignment) changes the CONTEXT: both right-hand sides are
  // evaluated FIRST, with the old values, and then assigned. So `x, y := y, x;` swaps, where the two
  // statements `x := y; y := x;` would copy y into both.
  method R2_swap(a: int, b: int) returns (x: int, y: int)
    ensures x == b && y == a
  {
    x, y := a, b;
    x, y := y, x;                   // ◀ R2
    // ? assert y == a;
  }

  // R3 · a second running value: `invariant d == Odd(i)` changes the GOAL LIST. When F(i + 1) is
  // built from something other than F(i) (here Sq(i + 1) = Sq(i) + Odd(i)), an invariant about s
  // alone is not kept: after one pass the verifier knows nothing about d. A second invariant pins d
  // down, and the body updates both values.
  method R3_two_values(n: nat) returns (s: nat)
    ensures s == Sq(n)
  {
    s := 0;
    var d := 1;
    for i := 0 to n
      invariant s == Sq(i)
      invariant d == Odd(i)         // ◀ R3
    {
      // ? assert Sq(i + 1) == Sq(i) + Odd(i);
      s, d := s + d, d + 2;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3 + R2: tribonacci with a window of three consecutive values.
  //   invariant: x, y, z are Trib at i, i + 1, i + 2 (R1 for each, R3: each needs the next);
  //   in the body: shift the window in one simultaneous assignment (R2);
  //   after the loop: x is Trib(n).
  method W1_trib(n: nat) returns (t: nat)
    ensures t == Trib(n)
  {
    var x, y, z := 0, 0, 1;
    for i := 0 to n
      invariant x == Trib(i)          // ◀ W1
      invariant y == Trib(i + 1)      // ◀ W1
      invariant z == Trib(i + 2)      // ◀ W1
    {
      // ? assert Trib(i + 3) == Trib(i + 2) + Trib(i + 1) + Trib(i);
      x, y, z := y, z, x + y + z;
    }
    t := x;
  }
}
