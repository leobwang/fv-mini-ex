// E044 | Horner's rule | 2-3 min | for downto
// GOAL
//   Evaluate a polynomial (coefficients c[0] + c[1] x + c[2] x^2 + ...) right to left. Eval is a
//   ghost function: the ensures and the invariant may use it, the code may not.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Horner
  1. Start value: r := 0, the value of the empty polynomial (Eval of [] is 0).               R2
  2. One loop that visits the coefficients from the highest index down to 0:
     for i := hi downto lo, with hi excluded. Choose hi and lo.                               R1
  3. One invariant: r is the value (at x) of the coefficients already processed. Going down,
     at the loop head those are a suffix of c, so its shape is r == Eval(…, x), the argument
     a slice of c written in terms of i.                                                      R1, R2, W1
  4. In the body: prepend c[i] to the processed part. Eval unfolds one level on the suffix
     by itself, so no step is needed; the new r follows from Eval's definition.               R2
  5. After the loop, the invariant at i = lo is the postcondition.                            R1
  Checkpoints. No invariant: one error, "a postcondition could not be proved on this return
  path", on ensures r == Eval(c, x). Start value r := 1: one error, "this loop invariant could
  not be proved on entry". for i := |c| - 1 downto 0: that error plus "lower bound must not
  exceed upper bound" (c may be empty). A forward loop for i := 0 to |c| with the same
  invariant: "could not be proved on entry" and "could not be proved to be maintained by the
  loop". The body r := r + c[i] * x: one error, the invariant is not maintained.
*/

// BEGIN SPEC
ghost function Eval(c: seq<int>, x: int): int
{
  if |c| == 0 then 0 else c[0] + x * Eval(c[1..], x)
}

method Horner(c: seq<int>, x: int) returns (r: int)
  ensures r == Eval(c, x)
// END SPEC
{
  r := 0;
  for i := |c| downto 0
    invariant r == Eval(c[i..], x)
  {
    r := r * x + c[i];
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Which coefficients has r taken in after a few passes of a loop that runs downward (R1)?
    The values of what suffix (R2)?
H2. Loop i from |c| down to 0 (R1). The invariant says r is Eval of the suffix already processed,
    as W1's k == CountEven(…). Prepending c[i] to a suffix whose value is r gives c[i] + x * r.
H3. r := 0;  for i := |c| downto 0  invariant r == Eval(c[i..], x)  { … }
*/
