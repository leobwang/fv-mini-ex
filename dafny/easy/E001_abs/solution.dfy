// E001 | Absolute value | 1-3 min | method, ensures, if [R01]
// GOAL
//   Implement Abs so the verifier proves both postconditions.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Abs
  1. Split on the sign of x: if x < 0 { … } else { … }.                                     R2
  2. Assign the out-parameter y in each branch. On that path both ensures must hold:
     y >= 0, and y == x or y == -x (one side of the || is enough on each path).               R1, W1
  Checkpoints. No split, only y := x: one error, "a postcondition could not be proved on this
  return path", on ensures y >= 0. The two branches swapped: the same error. A branch that does
  not assign y: "out-parameter 'y' … might be uninitialized at this return point", plus that
  postcondition error once on each of the two ensures. Assigning y twice in a branch is legal.
*/

// BEGIN SPEC
method Abs(x: int) returns (y: int)
  ensures y >= 0
  ensures y == x || y == -x
// END SPEC
{
  if x < 0 { y := -x; } else { y := x; }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Which value y should be depends on the sign of x: split on it (R2).
H2. if … else, and in each branch an assignment to y (R1). Check both ensures on each path
    separately; the || needs only one of its sides there (W1).
H3. if x < 0 { y := -x; } else { … }
*/
