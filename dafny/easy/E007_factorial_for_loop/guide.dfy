/* Guide for E007 (Factorial by for-loop).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E007_factorial_for_loop/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E007` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (no factorial).
Part W: none; the exercise itself is the combination of R1 and R2.
Assumed: Dafny basics (methods, `ensures`, `while` loops with `invariant`, recursive functions).
*/
module E007Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Pow2(k) = 2 * 2 * ... * 2 (k factors), so Pow2(0) = 1. Like the exercise's spec function, it
  // is defined from the value one step smaller: Pow2(k) = 2 * Pow2(k - 1).
  function Pow2(k: nat): nat { if k == 0 then 1 else 2 * Pow2(k - 1) }

  // ==== Part R ===============================================================================

  // R1 · `for i := lo to hi` with `invariant J` changes the GOAL LIST. i takes lo, lo + 1, ...,
  // hi - 1 (hi is excluded). The verifier knows lo <= i < hi in the body and lo <= i <= hi at the
  // loop head by itself, and proves: J at i = lo, J kept by one pass (from i to i + 1), and the
  // code after the loop from J at i = hi. The body cannot assign i, and no `decreases` is needed.
  // With lo = 1, the number of passes already done at the loop head is i - 1, not i.
  method R1_for(n: nat) returns (c: nat)
    ensures c == n
  {
    c := 0;
    for i := 1 to n + 1
      invariant c == i - 1      // ◀ R1
      // ? invariant c == i
      // ? invariant i <= n + 1
    {
      // ? assert 1 <= i <= n;
      c := c + 1;
    }
  }

  // R2 · an invariant that follows a recursive function, `invariant p == Pow2(i)`, changes the GOAL
  // LIST as R1. One pass must turn p == Pow2(i) into 2 * p == Pow2(i + 1): the verifier unfolds
  // Pow2(i + 1) to 2 * Pow2(i) by itself (i + 1 is not 0), so the body needs no extra step. The
  // start value must make J true at i = lo: p := 1, since Pow2(0) is 1.
  method R2_follow(n: nat) returns (p: nat)
    ensures p == Pow2(n)
  {
    p := 1;
    // ? p := 0;
    for i := 0 to n
      invariant p == Pow2(i)    // ◀ R2
    {
      // ? assert Pow2(i + 1) == 2 * Pow2(i);
      p := 2 * p;
    }
  }
}
