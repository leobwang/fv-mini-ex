// E039 | Count digits | 2-3 min | invariant, done + remaining
// GOAL
//   Count decimal digits with a loop and prove it matches the recursive NumDigits. NumDigits is a
//   ghost function: the ensures and the invariant may use it, the code may not.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · CountDigits
  1. A copy m := n that each pass divides by 10, dropping its last digit (R1), and a digit
     counter d. Loop while m >= 10: the loop stops while one digit is still left in m, so d
     starts at 1 to count that digit.                                                         R1
  2. One invariant, "done + remaining = total": the digits counted plus the digits still in m
     give the digits of n. Shape: d + NumDigits(m) == NumDigits(n) + c, with the constant c
     fixed by the start values (at the start m == n).                                         R2
  3. In the body: drop a digit (m := m / 10) and count it (d := d + 1). The verifier unfolds
     NumDigits(m) one level by itself, so no extra step is needed.                            R1, R2
  4. After the loop m < 10, so NumDigits(m) == 1, and the invariant gives the postcondition.  R2, W1
  Checkpoints. Without the invariant: one error, "a postcondition could not be proved on this
  return path", on ensures d == NumDigits(n). The invariant without its constant (c = 0), or d
  starting at 0: "this loop invariant could not be proved on entry". Without d := d + 1: "this
  invariant could not be proved to be maintained by the loop". Without m := m / 10: "cannot
  prove termination; try supplying a decreases clause for the loop", on the while. The guard
  m > 0 instead of m >= 10: "this invariant could not be proved to be maintained by the loop".
*/

// BEGIN SPEC
ghost function NumDigits(n: nat): nat { if n < 10 then 1 else 1 + NumDigits(n / 10) }

method CountDigits(n: nat) returns (d: nat)
  ensures d == NumDigits(n)
// END SPEC
{
  var m := n;
  d := 1;
  while m >= 10
    invariant d + NumDigits(m) == NumDigits(n) + 1
  {
    m := m / 10;
    d := d + 1;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep dividing a copy m of n by 10 (R1). What does NumDigits(m) still have to contribute?
H2. A "done + remaining = total" invariant (R2, as in W1): relate d, NumDigits(m) and NumDigits(n)
    in one equation that is true at the start (d = 1, m = n) and at the end gives d.
H3. invariant d + NumDigits(m) == NumDigits(n) + 1   (loop while m >= 10)
*/
