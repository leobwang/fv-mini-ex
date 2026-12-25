// E007 | Factorial by for-loop | 2-3 min | for loop
// GOAL
//   Compute Fact(n) = 1 * 2 * ... * n (Fact(0) = 1) with a for-loop. Fact is a ghost function: the
//   ensures and the invariant may use it, the code may not.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · ComputeFact
  1. Start value: f := 1, the product of no numbers (Fact(0) is 1, not 0).                   R2
  2. One loop whose index i takes exactly the factors 1, 2, ..., n: for i := lo to hi, with
     hi excluded. Choose lo and hi.                                                          R1
  3. One invariant: f is the factorial of the numbers already multiplied in. Its shape is
     f == Fact(…), the argument written in terms of i: at the loop head, before multiplying
     by i, which numbers are done?                                                           R1, R2
  4. In the body: multiply f by i. Fact unfolds one level by itself, so no step is needed.   R2
  5. After the loop, the invariant at i = hi is the postcondition.                            R1
  Checkpoints. No invariant: one error, "a postcondition could not be proved on this return
  path", on ensures f == Fact(n). Start value f := 0: one error, "this loop invariant could not
  be proved on entry". for i := 1 to n (hi one too small): the postcondition error plus "lower
  bound must not exceed upper bound" on the loop (n may be 0). With lo = 1, invariant
  f == Fact(i): the postcondition error plus "this invariant could not be proved to be
  maintained by the loop".
*/

// BEGIN SPEC
ghost function Fact(n: nat): nat { if n == 0 then 1 else n * Fact(n - 1) }

method ComputeFact(n: nat) returns (f: nat)
  ensures f == Fact(n)
// END SPEC
{
  f := 1;
  for i := 1 to n + 1
    invariant f == Fact(i - 1)
  {
    f := f * i;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Which range should i run over so that you multiply by 1, 2, ..., n? The upper bound is
    excluded (R1).
H2. Loop i from 1 to n + 1 (R1). The invariant says f is Fact of the numbers multiplied so far,
    as R2's p == Pow2(i), but shifted by one because i starts at 1 (R1's c == i - 1).
H3. f := 1;  for i := 1 to n + 1  invariant f == Fact(i - 1)  { … }
*/
