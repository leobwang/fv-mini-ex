// E090 | C-style truncated division | 2-3 min | Euclidean / and %, truncated division, multiple returns, if
// GOAL
//   CDivMod(a, m), for m > 0, divides the way C, Java and Rust do: the quotient q is a / m rounded
//   toward zero, and the remainder r == a - q * m has the sign of a (or is 0), with -m < r < m.
//   Dafny's own / and % are Euclidean instead: for m > 0, a % m is in 0 .. m - 1 even when a < 0
//   (Dafny: -7 / 3 == -3 and -7 % 3 == 2; C: -2 and -1). Build the C pair from Dafny's.
//   Integers only (int, no real); every / and % has a positive divisor.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · CDivMod
  1. Start from Dafny's pair, in one simultaneous assignment (E022): q is a / m, r is a % m.
     The verifier knows a == q * m + r and 0 <= r < m by itself, so every ensures holds except
     the sign rule for a < 0.                                                                  R1
  2. Find the inputs where Dafny's r has the wrong sign for C. There, shift the pair by one m
     toward zero: q one up, r down by m. The equation a == q * m + r survives the shift by
     itself.                                                                                   R2
  3. Guard that shift with an `if` with no `else`. Each ensures is checked on both paths, so
     the guard must hold exactly where the shift is needed.                                    R3
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" on each of
  the first three ensures, and "out-parameter 'r' … might be uninitialized". Step 1 alone: one
  error, "a postcondition could not be proved on this return path", on ensures a < 0 ==> r <= 0.
  A guard that also shifts when r is already 0: the same error on ensures -m < r < m.
*/

// BEGIN SPEC
method CDivMod(a: int, m: int) returns (q: int, r: int)
  requires m > 0
  ensures a == q * m + r
  ensures -m < r < m
  ensures a >= 0 ==> r >= 0
  ensures a < 0 ==> r <= 0
// END SPEC
{
  q, r := a / m, a % m;
  // WHY: for a < 0 the C remainder is r - m, unless r is 0 (then -m would break -m < r).
  if a < 0 && r != 0 { q, r := q + 1, r - m; }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Dafny's a % m is never negative (R1). For which a, and which values of a % m, is that wrong
    for C? Try a = -7 and a = -6 with m = 3.
H2. Start from q, r := a / m, a % m; (R1). Shift the pair q + 1, r - m (R2) under an `if` (R3)
    whose guard is "a is negative and r is not already 0".
H3. q, r := a / m, a % m;
    if a < 0 && r != 0 { q, r := q + 1, r - m; }
*/
