// E021 | Distance on nat | 1-2 min | nat subtraction
// GOAL
//   Return the distance between two naturals.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Dist
  1. Split on which input is larger: if a >= b { … } else { … }.                          R2
  2. In each branch, subtract the smaller input from the larger and assign d. a - b is an int;
     storing it in the nat d is a goal, a - b >= 0, and only the branch's guard proves it.  R1, R2
     On each path one side of the ensures' || holds (E001 W1); no assert is needed.
  Checkpoints. Only d := a - b, no split: one error, "value does not satisfy the subset
  constraints of 'nat'", on a - b. The two branches swapped: that error once in each branch.
  The else branch missing: "a postcondition could not be proved on this return path" on the
  ensures, plus "out-parameter 'd' … might be uninitialized at this return point". The guard
  a > b instead of a >= b also verifies.
*/

// BEGIN SPEC
method Dist(a: nat, b: nat) returns (d: nat)
  ensures a + d == b || b + d == a
// END SPEC
{
  if a >= b { d := a - b; } else { d := b - a; }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. "d := a - b;" alone fails: on nats, a - b is an int and may be negative, but d is a nat (R1).
H2. Split on which input is larger (R2). In each branch subtract the smaller from the larger:
    the guard is what proves the difference is >= 0.
H3. if a >= b { d := a - b; } else { … }, and the else branch is the mirror image.
*/
