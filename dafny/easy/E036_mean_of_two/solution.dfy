// E036 | Mean of two | 1-3 min | real, as real, Floor
// GOAL
//   Implement Mean on reals, then use it on integers (convert first) and round down.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and the method below have a SKELETON: the order in which those entries are used.

/* SKELETON · Mean
  1. The ensures says Mean(a, b) lies as far above a as b lies above it: the midpoint. Write it
     as one real expression; every constant in it is a real literal.                         R1
  Checkpoints. The constant written as an int: the type error "type of right argument to /
  (int) must agree with the result type (real)", and nothing in the file is verified. The
  division applied to b alone (no parentheses): one error, "a postcondition could not be
  proved on this return path", on the ensures.
*/

// BEGIN SPEC
function Mean(a: real, b: real): real
  ensures Mean(a, b) - a == b - Mean(a, b)
// END SPEC
{
  (a + b) / 2.0
}

/* SKELETON · FloorMean
  1. Turn x and y into reals and pass them to Mean, exactly as the ensures does.              R2
  2. Round that real down to an int and assign it to f: convert first, round last.           R3, W1
  Checkpoints. An empty body: "a postcondition could not be proved on this return path" twice
  on the ensures (once per comparison); also expect "out-parameter 'f' … might be uninitialized
  at this return point". Mean(x, y) without step 1: the type error "incorrect argument type at
  index 0 for function parameter 'a' (expected real, found int)" (and the same for index 1).
  Step 1 without step 2: the type error "RHS (of type real) not assignable to LHS (of type
  int)". `as int` instead of step 2's rounding: "Verification out of resource" on FloorMean
  (Dafny tries to prove the mean is a whole number, which is false for odd x + y).
*/

// BEGIN SPEC
method FloorMean(x: int, y: int) returns (f: int)
  ensures f as real <= Mean(x as real, y as real) < f as real + 1.0
// END SPEC
{
  f := Mean(x as real, y as real).Floor;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Mean is the midpoint of a and b (R1). FloorMean converts, calls Mean, rounds down (R2, R3).
H2. In a real expression every constant is a real literal: 2 is an int, 2.0 a real (R1). Convert
    each int argument with `as real` before calling Mean (R2), then round down with .Floor (R3).
H3. (a + b) / 2.0      f := Mean(…, …).Floor;
*/
