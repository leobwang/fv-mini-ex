/* Guide for E022 (Division with remainder).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E022_divmod/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E022` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no division, no remainder).
Assumed: Dafny basics (methods, `requires`/`ensures`, `if`, `while` loops with invariants, `nat`).
*/
module E022Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Fib(k) = the k-th Fibonacci number: 0, 1, 1, 2, 3, 5, … (used by W1 only).
  function Fib(k: nat): nat { if k < 2 then k else Fib(k - 1) + Fib(k - 2) }

  // ==== Part R ===============================================================================

  // R1 · `returns (lo: int, hi: int)` and `lo, hi := e1, e2;`. A method may have several
  // out-parameters; each `ensures` may relate them to each other and to the inputs (GOAL LIST).
  // A simultaneous assignment changes the CONTEXT: all right-hand sides are evaluated FIRST, with
  // the old values, then assigned together. So `lo, hi := hi, lo;` swaps; the two lines
  // `lo := hi; hi := lo;` would not (hi would get the new lo).
  method R1_order(x: int, y: int) returns (lo: int, hi: int)
    ensures lo <= hi
    ensures (lo == x && hi == y) || (lo == y && hi == x)
  {
    lo, hi := x, y;
    // ? assert lo <= hi;
    if lo > hi {
      lo, hi := hi, lo;      // ◀ R1
      // ? assert lo == y && hi == x;
    }
  }

  // R2 · an invariant that relates SEVERAL changing variables changes the GOAL LIST. Not
  // "accumulator == F(counter)": here both x and y move on every pass, and what stays true is a
  // relation between them (their total). After the loop the verifier knows the invariants and the
  // negated guard, and nothing else: the negated guard often IS one half of the postcondition.
  method R2_meet(n: nat) returns (x: nat, y: nat)
    ensures x + y == n
    ensures x <= y <= x + 1
  {
    x, y := n, 0;
    while x > y
      invariant x + y == n   // ◀ R2
      invariant y <= x + 1   // ◀ R2
    {
      x, y := x - 1, y + 1;
    }
    // ? assert x <= y;
    // ? assert x == n / 2;
    // ? assert x == y;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the pair (Fib(n), Fib(n + 1)) as two out-parameters. The simultaneous
  // assignment `a, b := b, a + b;` uses the OLD a and b on its right (R1). The invariant relates
  // a, b and i (R2); with i <= n and the negated guard it gives i == n after the loop.
  method W1_fib_pair(n: nat) returns (a: nat, b: nat)
    ensures a == Fib(n) && b == Fib(n + 1)
  {
    a, b := 0, 1;
    var i := 0;
    while i < n
      invariant i <= n                              // ◀ W1
      invariant a == Fib(i) && b == Fib(i + 1)      // ◀ W1
    {
      a, b := b, a + b;
      i := i + 1;
      // ? assert b == Fib(i + 1);
    }
  }
}
