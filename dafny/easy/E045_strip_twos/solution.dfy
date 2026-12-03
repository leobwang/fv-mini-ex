// E045 | Strip factors of two | 2-3 min | loop decreases, invariant
// GOAL
//   The loop is written. Add the invariant(s) and the termination measure.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · StripTwos
  1. The start m, k := n, 0 and the loop "halve m while it is even" are written.
  2. A conserved-quantity invariant: n can be rebuilt from the current m and k, in the shape
     n == m * …(k). It holds at the start (k = 0) and each halving keeps it. It is the second
     half of the postcondition, so after the loop it gives that half.                         R3
  3. The fact the measure needs: halving makes m smaller only when m != 0 (0 is even, and
     0 / 2 is 0, so the loop would never stop). Here the step 2 invariant together with
     n > 0 already gives it (m == 0 would make n == 0), so an explicit invariant m > 0 is
     optional.                                                                                 R2
  4. The termination measure: the guard m % 2 == 0 is an == test, and Dafny guesses a measure
     only from <, <=, >, >= and != guards; write `decreases` with the variable that shrinks on
     every pass.                                                                               R1
  5. After the loop the negated guard !(m % 2 == 0) is the first half of the postcondition.
  Checkpoints. Without the step 4 clause: one error, "cannot prove termination; try supplying a
  decreases clause for the loop", at the while. Without the step 2 invariant: one error, "a
  postcondition could not be proved on this return path", at the method's `{`, related
  location the n == m * Pow2(k) half of the ensures. Without both invariants (the R2
  experience: no fact gives m != 0): that error and "decreases expression might not decrease"
  at the while. Without only m > 0: it still verifies (step 3).
*/

// BEGIN SPEC
function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }

method StripTwos(n: nat) returns (m: nat, k: nat)
  requires n > 0
  ensures m % 2 == 1 && n == m * Pow2(k)
// END SPEC
{
  m, k := n, 0;
  while m % 2 == 0
    invariant m > 0 && n == m * Pow2(k)
    decreases m
  {
    m, k := m / 2, k + 1;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two questions (R3, R1): what stays the same about n, m and k each time you halve m, and
    which number shrinks on every pass?
H2. One conserved-quantity invariant that rebuilds n from m and k (R3), and `decreases` on the
    shrinking variable (R1). Halving shrinks m only if m != 0 (R2; 0 is even): that fact follows
    from the R3 invariant and n > 0, so a separate m > 0 invariant is optional.
H3. invariant n == m * Pow2(k)    decreases m      (adding m > 0 to the invariant is harmless)
*/
