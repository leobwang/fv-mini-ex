// E022 | Division with remainder | 2-3 min | multiple returns
// GOAL
//   Compute quotient and remainder by repeated subtraction. The BANNED line forbids / and %
//   outside the spec.
// BANNED: /, %
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · DivMod
  1. Start both out-parameters in one simultaneous assignment: no b taken out yet (q = 0), so
     the remainder r is all of a.                                                             R1
  2. One loop: while b still fits into r (r >= b). Termination is guessed from the guard: r
     shrinks by b > 0 on every pass, so no `decreases` is needed.
  3. One invariant, relating the two changing variables to the input: what was taken out
     (q copies of b) plus what is left (r) is all of a. It is the first half of the ensures,
     and every pass keeps it true.                                                            R2
  4. In the body: take one more b out, q and r together, with a simultaneous assignment.
     r - b stays a nat because the guard gives r >= b.                                        R1, W1
  5. After the loop: the invariant gives the first half of the ensures, the negated guard
     !(r >= b) gives the second, r < b.                                                       R2
  Checkpoints. Without the invariant: one error, "a postcondition could not be proved on this
  return path", on the first half of the ensures. The guard r > b instead of r >= b: the same
  error on r < b. In the body r - 1 instead of r - b: "this invariant could not be proved to be
  maintained by the loop". Starting with only q := 0: "variable 'r' … might be uninitialized"
  errors and "this loop invariant could not be proved on entry". The guard r > 0: "value does
  not satisfy the subset constraints of 'nat'" on r - b.
*/

// BEGIN SPEC
method DivMod(a: nat, b: nat) returns (q: nat, r: nat)
  requires b > 0
  ensures a == q * b + r && r < b
// END SPEC
{
  q, r := 0, a;
  while r >= b
    invariant a == q * b + r
  {
    q, r := q + 1, r - b;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start with q = 0 and r = a, and take b out of r while it still fits (R1 for the start).
H2. One loop whose invariant relates q and r to a and b (R2); it holds at the start (q = 0) and
    after each pass. After the loop, the negated guard is r < b. The body moves q and r together
    with one simultaneous assignment (R1), as in W1.
H3. invariant a == q * b + r   (with the guard r >= b, whose negation is r < b)
*/
