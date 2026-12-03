// M055 | Integer square root | 5-10 min | nonlinear loop invariant [R12]
// GOAL
//   Compute floor(sqrt(n)): the largest r with r * r <= n.
//   Optional stretch: the same by bisection on [0, n + 1), in O(log n) steps (W1).
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · ISqrt
  1. Start r at 0: 0 * 0 <= n holds for every n.                                              R1
  2. One while loop that steps r up while the NEXT square still fits. The guard may be any
     expression, a product included; it compares (r + 1) * (r + 1) with n.                    R1
  3. One invariant: the lower half of the postcondition, which the loop keeps true.          R1
     It already mentions only r and n, so it needs no change (H3).
  4. Body: r := r + 1. The new r * r is exactly the guard's product, so the invariant is kept
     with no help. Termination: Dafny guesses the measure from the comparison in the guard.   R2
  5. After the loop: the invariant gives the lower half of the postcondition, the false guard
     the upper half.                                                                          R1
  Optional stretch (O(log n)): keep a window lo < hi with lo * lo <= n < hi * hi, start at
  [0, n + 1), halve it at mid := (lo + hi) / 2 while lo + 1 < hi, and return lo, as in W1.    W1
  Checkpoints. Without the invariant of step 3: one error, "a postcondition could not be
  proved on this return path", on the ensures. The guard written as !(n < (r + 1) * (r + 1))
  instead of a comparison: one error, "cannot prove termination; try supplying a decreases
  clause for the loop", on the while.
*/

// BEGIN SPEC
method ISqrt(n: nat) returns (r: nat)
  ensures r * r <= n < (r + 1) * (r + 1)
// END SPEC
{
  r := 0;
  while (r + 1) * (r + 1) <= n
    invariant r * r <= n
  {
    r := r + 1;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start at 0 and increase r while the next square still fits (R1: a loop whose guard is a product).
H2. The false guard gives the upper half of the postcondition at exit, the invariant the lower
    half (R1). Write the guard as a comparison, so Dafny guesses the termination measure (R2).
H3. while (r + 1) * (r + 1) <= n  invariant r * r <= n
*/
