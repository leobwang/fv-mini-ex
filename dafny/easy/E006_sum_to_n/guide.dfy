/* Guide for E006 (Sum 0..n by loop).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E006_sum_to_n/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E006` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sum 0 + 1 + ... + n).
Assumed: Dafny basics (methods, `requires`/`ensures`, `if`, assignment, `int` and `nat`).
*/
module E006Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None: every entry is a method on plain `int`s and `nat`s. Loop counters are `i`, `x`, `y`.

  // ==== Part R ===============================================================================

  // R1 · `while G invariant J { body }` changes the GOAL LIST. Three goals replace the loop:
  // J holds before the first pass; one pass of the body, started with J and G, ends with J again;
  // and the code after the loop is proved from J and !G ALONE. Everything else the verifier knew
  // about a variable the loop changes is forgotten. A bound invariant `i <= n` with the guard
  // `i < n` gives i == n after the loop.
  method R1_exit(n: nat) returns (i: int)
    ensures i == n
  {
    i := 0;
    while i < n
      invariant i <= n       // ◀ R1
    {
      // ? assert i < n;
      i := i + 1;
    }
    // ? assert !(i < n);
    // ? assert i == n;
  }

  // R2 · an accumulator invariant `invariant c == F(i)` changes the GOAL LIST: it is the loop's
  // "meaning so far", usually the postcondition with the bound n replaced by the counter i. It must
  // hold before the loop (i = 0) and at the END of every pass, not in the middle of the body.
  // After the loop, R1's i == n turns it into the postcondition.
  method R2_accumulate(n: nat) returns (c: int)
    ensures c == 3 * n
  {
    c := 0;
    var i := 0;
    while i < n
      invariant i <= n
      invariant c == 3 * i   // ◀ R2
    {
      c := c + 3;
      // ? assert c == 3 * i;
      i := i + 1;
    }
  }

  // R3 · `decreases e` changes the GOAL LIST: every pass must make e smaller, and e must stay
  // >= 0 (for an int) while the loop runs. That proves the loop ends. Dafny guesses e for guards
  // like `i < n` (it takes n - i), so a counting loop needs no `decreases`. Here the guard is
  // x != y: Dafny's guess (the distance between x and y) does not shrink on every pass (from
  // x = 4, y = 6 the body sets y = 2 and the distance stays 2); x + y does, so write it.
  method R3_decreases(a: nat, b: nat) returns (g: nat)
    requires a > 0 && b > 0
    ensures g > 0
  {
    var x, y := a, b;
    while x != y
      invariant x > 0 && y > 0
      decreases x + y        // ◀ R3
    {
      if x > y { x := x - y; } else { y := y - x; }
    }
    // ? assert x == y;
    g := x;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: s = 1 + 3 + 5 + ... (n odd numbers) is n * n. Two invariants: a bound for
  // the counter (R1) and the closed form for the accumulator (R2). In the body, add the odd number
  // for the CURRENT i first, then move i on.
  method W1_odd_sum(n: nat) returns (s: int)
    ensures s == n * n
  {
    s := 0;
    var i := 0;
    while i < n
      invariant i <= n               // ◀ W1
      invariant s == i * i           // ◀ W1
    {
      s := s + 2 * i + 1;
      i := i + 1;
      // ? assert s == i * i;
    }
    // ? assert s == i * i && i == n;
  }
}
