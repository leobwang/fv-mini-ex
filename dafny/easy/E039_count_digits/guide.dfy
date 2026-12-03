/* Guide for E039 (Count digits).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E039_count_digits/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E039` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no digit counting).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, `nat`, functions).
*/
module E039Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Tri(n) = n + (n - 1) + ... + 1, and DigitSum(n) = the sum of the decimal digits of n. Both
  // recurse on the REMAINING input: Tri on n - 1, DigitSum on n / 10 (n without its last digit).
  function Tri(n: nat): nat { if n == 0 then 0 else n + Tri(n - 1) }
  function DigitSum(n: nat): nat { if n == 0 then 0 else n % 10 + DigitSum(n / 10) }

  // ==== Part R ===============================================================================

  // R1 · `m := m / 10;` on a nat changes the CONTEXT: afterwards m is the old m divided by 10,
  // rounded DOWN (the last decimal digit is dropped; m % 10 is that digit). For m >= 10 the
  // verifier knows m / 10 < m, so a loop that divides on every pass ends: Dafny guesses the
  // termination measure from the guard. Without the division the loop makes no progress.
  method R1_divide(n: nat) returns (m: nat)
    ensures m < 10
  {
    m := n;
    while m >= 10
    {
      // ? assert m / 10 < m;
      // ? assert 10 * (m / 10) + m % 10 == m;
      // ? assert (m / 10) * 10 == m;
      m := m / 10;           // ◀ R1
    }
  }

  // R2 · `invariant done + F(m) == F(n)` ("work done so far + work left = total") changes the
  // GOAL LIST. It is the usual invariant when the spec function F recurses on the REMAINING input
  // m: one pass moves one unit of work from F(m) into the accumulator. In the body the verifier
  // unfolds F(m) one level by itself. After the loop, the negated guard makes F(m) the base case,
  // and the invariant becomes the postcondition.
  method R2_done_plus_left(n: nat) returns (s: nat)
    ensures s == Tri(n)
  {
    s := 0;
    var m: nat := n;
    while m > 0
      invariant s + Tri(m) == Tri(n)   // ◀ R2
    {
      // ? assert Tri(m) == m + Tri(m - 1);
      s := s + m;
      m := m - 1;
    }
    // ? assert Tri(m) == 0;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: sum the decimal digits of n with a loop. Each pass adds the last digit m % 10
  // to s and drops it from m (R1). The invariant: digits added so far + digit sum of what is
  // left = digit sum of n (R2). The loop stops at m == 0, where DigitSum(m) is 0.
  method W1_digit_sum(n: nat) returns (s: nat)
    ensures s == DigitSum(n)
  {
    s := 0;
    var m: nat := n;
    while m > 0
      invariant s + DigitSum(m) == DigitSum(n)   // ◀ W1
    {
      s := s + m % 10;
      m := m / 10;
    }
    // ? assert DigitSum(m) == 0;
  }
}
