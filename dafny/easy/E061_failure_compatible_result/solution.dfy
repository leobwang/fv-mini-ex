// E061 | Two digits with :- | 2-3 min | failure-compatible datatype, :- in a function
// GOAL
//   Result<T> is Ok(value) or Err(msg). Its three members (IsFailure, PropagateFailure, Extract)
//   make it failure-compatible, so `var x :- e;` works on it. Digit(c) is Ok(c's value, 0 to 9)
//   when c is one of '0'..'9', and otherwise Err("not a digit: " + [c]), a message naming c.
//   Implement TwoDigits(a, b), the number written "ab": Ok(10 * a's value + b's value) when both
//   are digits, otherwise the Err of the FIRST non-digit (a before b). Write it with `:-`.
//
// GUIDE
//   Entry R1 (the one new construct) and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · TwoDigits
  1. Read a's digit with `:-`, binding its value to x. If Digit(a) is an Err, that Err is the
     whole result and nothing after the line is evaluated; after it, x is a's value.          R1
  2. The same for b on the next line, binding y. It must come second: when both are
     non-digits, a's error is the result.                                                     W1
  3. The last line is the success: Ok of the two-digit number made from x and y.              R1
  Checkpoints. The stub Err("TODO"): three errors "a postcondition could not be proved on
  this return path", one per ensures. Steps 1 and 2 in the other order: one such error, on
  the second ensures (Digit(a).Err? ==> …). The digits swapped in step 3, 10 * y + x: one
  such error, on the first ensures.
*/

// BEGIN SPEC
datatype Result<T> = Ok(value: T) | Err(msg: string) {
  predicate IsFailure() { Err? }
  function PropagateFailure<U>(): Result<U> requires IsFailure() { Err(msg) }
  function Extract(): T requires !IsFailure() { value }
}

function Digit(c: char): Result<int> {
  if '0' <= c <= '9' then Ok(c as int - '0' as int) else Err("not a digit: " + [c])
}

function TwoDigits(a: char, b: char): Result<int>
  ensures Digit(a).Ok? && Digit(b).Ok? ==> TwoDigits(a, b) == Ok(10 * Digit(a).value + Digit(b).value)
  ensures Digit(a).Err? ==> TwoDigits(a, b) == Err(Digit(a).msg)
  ensures Digit(a).Ok? && Digit(b).Err? ==> TwoDigits(a, b) == Err(Digit(b).msg)
// END SPEC
{
  var x :- Digit(a);
  var y :- Digit(b);
  Ok(10 * x + y)
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three cases, but you need no if: `:-` handles the two error cases by itself (R1).
H2. Two `:-` lines, a's first (W1 shows why the order matters), then one Ok(…) line (R1).
H3. var x :- Digit(a);   then the same for b, then Ok(10 * x + y)
*/
