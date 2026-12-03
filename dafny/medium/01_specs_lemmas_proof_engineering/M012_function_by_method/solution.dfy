// M012 | Function by method | 10-12 min | function by method
// GOAL
//   Fib's recursive definition is the spec; its compiled code runs the by method body instead.
//   Write fast by-method bodies for Fib and for SumSquares.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each by method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Fib
  1. The by method body must return exactly Fib(n): a hidden ensures, reported at `by method`. R1
  2. Fib looks back two steps, so carry two locals x, y, starting at Fib(0) and Fib(1).        R4
  3. One loop: for i := 0 to n. One invariant, the pair of consecutive values (as in W1):      R2, R4
       x holds Fib at the loop index, y the value after it   (the formula is H3)
  4. In the body: move the pair one index on in ONE simultaneous assignment.                   R3
  5. After the loop (i = n), return x.                                                         R1
  Checkpoints. Without the invariant: one error, "a postcondition could not be proved on this
  return path" at `return x;` (related location: `by method`). With only the x half of the
  invariant: "this invariant could not be proved to be maintained by the loop" on it. The update
  written as two assignments (x := y; y := x + y;): the same error on the invariant. Without
  `return x;`: the postcondition error, plus "out-parameter '#result' ... might be uninitialized".
*/

// BEGIN SPEC
function Fib(n: nat): nat
{
  if n < 2 then n else Fib(n - 1) + Fib(n - 2)
}
// END SPEC
by method
{
  var x, y := 0, 1;
  for i := 0 to n
    invariant x == Fib(i) && y == Fib(i + 1)
  {
    x, y := y, x + y;
  }
  return x;
}

/* SKELETON · SumSquares
  1. The by method body must return exactly SumSquares(n).                                     R1
  2. A running total s (start 0) and one loop, for i := 1 to n + 1, adding i * i in pass i.    R2
  3. Invariant: before pass i, s holds the terms 1 .. i - 1:  s == SumSquares(…)  (as in W2).  R2
  4. After the loop (i = n + 1) the invariant is s == SumSquares(n): return s.                 R1
  Checkpoints. Without the invariant: "a postcondition could not be proved on this return path"
  at `return s;` (related location: `by method`), and "value does not satisfy the subset
  constraints of 'nat'" on the same line. The invariant off by one (SumSquares(i)): "this loop
  invariant could not be proved on entry".
*/

// BEGIN SPEC
function SumSquares(n: nat): nat
{
  if n == 0 then 0 else n * n + SumSquares(n - 1)
}
// END SPEC
by method
{
  var s := 0;
  for i := 1 to n + 1
    invariant s == SumSquares(i - 1)
  {
    s := s + i * i;
  }
  return s;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each by-method body is a loop shaped like E007's, ending in `return` (R1, R2). See also M054,
    later in the track, for the same Fib loop as a plain method.
H2. Fib looks back two steps: carry Fib at i and i + 1 in x, y and step both with one
    simultaneous assignment (R3, R4, as in W1). SumSquares needs one running total; counting
    i from 1 to n + 1, its invariant is about i - 1 (W2).
H3. var x, y := 0, 1; for i := 0 to n invariant x == Fib(i) && y == Fib(i + 1) { ... } return x;
    for i := 1 to n + 1 invariant s == SumSquares(i - 1)
*/
