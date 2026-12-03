// E003 | Min as a function | 1-3 min | function, if-then-else expression
// GOAL
//   Write the body of the function Min (an expression, not statements), then use it in Min3.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and the method below each have a SKELETON: the order in which those entries are used.

/* SKELETON · Min
  1. The body is ONE expression, not statements: no `:=`, no `return`, no braces around arms.   R1
  2. Choose between a and b with a conditional expression: if <test> then <one> else <other>.
     Both ensures are goals about that expression; in each arm the test (or its negation) is
     known, and that is what makes "<= a and <= b" provable there.                               R2
  Checkpoints. Body just `a`: one error, "a postcondition could not be proved on this return
  path", pointing at `a`, with the related location `Min(a, b) <= b`. The two arms swapped: that
  error twice, once at each arm. Statement syntax `if a <= b { a } else { b }`: a parse error,
  "then expected".
*/

// BEGIN SPEC
function Min(a: int, b: int): int
  ensures Min(a, b) <= a && Min(a, b) <= b
  ensures Min(a, b) == a || Min(a, b) == b
// END SPEC
{
  if a <= b then a else b
}

/* SKELETON · Min3
  1. One assignment to m that calls Min twice (code may call a function).                      R3
     The grouping does not have to match the ensures: Min's two ensures already say that each
     call is the smaller of its arguments, so every grouping equals the smallest of the three. R3
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" on the
  ensures, plus "out-parameter 'm' … might be uninitialized at this return point". Only
  m := Min(a, b): the postcondition error alone. Another grouping, m := Min(c, Min(b, a)):
  verifies.
*/

// BEGIN SPEC
method Min3(a: int, b: int, c: int) returns (m: int)
  ensures m == Min(a, Min(b, c))
// END SPEC
{
  m := Min(Min(a, b), c);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A function body is one expression (R1); statements like "m := ..." are not allowed there.
H2. Min: the conditional expression (R2). Min3: call Min from code (R3); any grouping works,
    because Min's ensures make every grouping equal to the smallest of the three.
H3. if a <= b then a else b      and      m := Min(Min(a, b), c);
*/
