// M054 | Fibonacci | 5-8 min | two-variable invariant [R10]
// GOAL
//   Compute Fib(n) iteratively in O(n). Fib is a ghost function: it exists only for the spec
//   (ensures, invariants, asserts), so the method cannot call it and must build the value itself.
//   The spec cannot check the running time (an exponential recursion, in ComputeFib itself or in
//   a helper, also passes): the loop is the exercise.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · ComputeFib
  1. Two running values x and y, started at the first two Fibonacci numbers, and one loop:
     for i := 0 to n.                                                                          R1
  2. One invariant with two conjuncts: x and y are two CONSECUTIVE Fibonacci numbers, the
     window at position i:   x == Fib(i) && y == Fib(…)                                         R1, R3
     (x alone is not kept: the next x is the old y, so y must be pinned down too.)
  3. In the body: slide the window one place in ONE simultaneous assignment; the new y
     needs the old x.                                                                          R2
  4. After the loop the invariant holds at i = n: return x.                                    R1
  Checkpoints. Without the invariant: one error, "a postcondition could not be proved on this
  return path" (ensures f == Fib(n)). With only the x conjunct: "this invariant could not be
  proved to be maintained by the loop". Updating with two statements, x := y; y := x + y;: the
  same error, on the y conjunct. Start values x, y := 1, 1: "this loop invariant could not be
  proved on entry".
*/

// BEGIN SPEC
ghost function Fib(n: nat): nat { if n < 2 then n else Fib(n - 1) + Fib(n - 2) }

method ComputeFib(n: nat) returns (f: nat)
  ensures f == Fib(n)
// END SPEC
{
  var x, y := 0, 1;
  for i := 0 to n
    invariant x == Fib(i) && y == Fib(i + 1)
  {
    x, y := y, x + y;
  }
  f := x;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep the last two Fibonacci numbers in x and y and slide them forward each pass, like the
    three-value window of W1.
H2. A for loop whose invariant says x and y are Fib at two consecutive positions starting at i
    (R1, R3). Update both in one simultaneous assignment (R2). After the loop, x is the answer.
H3. var x, y := 0, 1;   invariant x == Fib(i) && y == Fib(i + 1)
*/
