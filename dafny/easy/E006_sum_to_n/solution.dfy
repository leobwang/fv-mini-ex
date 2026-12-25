// E006 | Sum 0..n by loop | 2-3 min | while, invariant, decreases [R03]
// GOAL
//   Compute 0 + 1 + ... + n with a while loop and prove it equals n(n+1)/2.
//   The check does not see the loop: assigning the closed form n * (n + 1) / 2 to s passes too.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · SumTo
  1. Start the result s at 0 and a counter i at 0.
  2. One loop, while i < n. After it the verifier knows only the invariants and !(i < n).      R1
  3. Two invariants:
       a bound for the counter, so that !(i < n) gives i == n:   0 <= i <= n                  R1
       the sum so far, in closed form:   s == …(i)                                             R2
         (the postcondition, with the bound n replaced by i)
  4. In the body: move i on to i + 1, then add the new i to s. At the end of the pass s must be
     0 + 1 + … + i for the NEW i. (Adding i + 1 to s first and then moving i on works too; adding
     the old i does not: see Traps.)                                                            R2
  5. Termination: for the guard i < n Dafny guesses `decreases n - i` itself; writing it is
     allowed but not needed.                                                                  R3
  Checkpoints. Without the bound invariant: one error, "a postcondition could not be proved on
  this return path", on the ensures (i <= n alone is enough as the bound). Without the
  closed-form invariant: the same error. The body as `s := s + i;` then `i := i + 1;`: one error,
  "this invariant could not be proved to be maintained by the loop", on the closed-form
  invariant. Without `s := 0;`: "variable 's' … might be uninitialized here" errors, "this loop
  invariant could not be proved on entry" and "out-parameter 's' … might be uninitialized at this
  return point". The untouched stub: the postcondition error and that out-parameter error.
*/

// BEGIN SPEC
method SumTo(n: nat) returns (s: nat)
  ensures s == n * (n + 1) / 2
// END SPEC
{
  s := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant s == i * (i + 1) / 2
  {
    i := i + 1;
    s := s + i;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A counter i and an accumulator s, both starting at 0, and one while loop. After the loop the
    verifier knows only the invariants and the negated guard (R1).
H2. Two invariants, as in W1: a bound for i, so that !(i < n) gives i == n (R1), and the closed
    form of the sum at the current i (R2). In the body, move i on first, then add the new i to s.
H3. invariant 0 <= i <= n   invariant s == i * (i + 1) / 2
*/
