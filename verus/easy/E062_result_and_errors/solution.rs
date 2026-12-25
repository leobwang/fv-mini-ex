// E062 | Result and errors | 2-3 min | Result, Ok/Err, r is Ok, r->Ok_0, ? on Result
// GOAL
//   A byte c: u8 is an ASCII digit when b'0' <= c <= b'9' (bytes 48 to 57); its value is then
//   c - b'0', from 0 to 9. digit(c) returns Ok(value) for a digit and Err(DigitErr::NotDigit)
//   otherwise. two_digits(a, b) reads the two-digit decimal number with digits a, b: it returns
//   Ok(10 * value(a) + value(b)) when both are digits, and an Err otherwise. Write it with `?`
//   on digit: an Err from either call is returned at once, without a match.
//   The check does not see whether two_digits uses `?`, only its result: `if let` passes too.
// BANNED: match
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub enum DigitErr {
    NotDigit,
}

pub open spec fn is_digit(c: u8) -> bool {
    b'0' <= c <= b'9'
}
// END SPEC

/* SKELETON · digit
  1. Test whether c is a digit, in exec code: b'0' <= c && c <= b'9'.
  2. A digit: return Ok with its value c - b'0'. Anything else: return Err(DigitErr::NotDigit).
     The subtraction belongs inside the digit branch, where it cannot go below 0.           R1
  Checkpoints. Returning Ok(c - b'0') without the test: "possible arithmetic
  underflow/overflow" on c - b'0', and "postcondition not satisfied" on the first ensures
  clause. Returning Ok(c) for a digit: "postcondition not satisfied" on the second clause.
*/
// BEGIN SPEC
fn digit(c: u8) -> (r: Result<u8, DigitErr>)
    ensures
        r is Ok <==> is_digit(c),
        r is Ok ==> r->Ok_0 == c - b'0',
// END SPEC
{
    if b'0' <= c && c <= b'9' { Ok(c - b'0') } else { Err(DigitErr::NotDigit) }
}

/* SKELETON · two_digits
  1. The value of a: digit(a), unwrapped by `?`. If a is not a digit, two_digits returns that
     Err on this line; otherwise the bound value is a - b'0', at most 9.                      R2
  2. The value of b the same way.                                                             R2
  3. The last line: Ok of 10 times the first value plus the second (at most 99, so no u8
     overflow).                                                                               R1
  Checkpoints. With let y = b - b'0'; in place of the `?` line for b: "possible arithmetic
  underflow/overflow" on b - b'0' and on 10 * x + y. With digit(b).unwrap() in place of the
  `?`: "`DigitErr` doesn't implement `std::fmt::Debug`", a Rust error before verification. With
  the bare 10 * x + y as the last line, not wrapped in Ok: "mismatched types", also from Rust.
*/
// BEGIN SPEC
fn two_digits(a: u8, b: u8) -> (r: Result<u8, DigitErr>)
    ensures
        r is Ok <==> is_digit(a) && is_digit(b),
        r is Ok ==> r->Ok_0 == 10 * (a - b'0') + (b - b'0'),
// END SPEC
{
    let x = digit(a)?;
    let y = digit(b)?;
    Ok(10 * x + y)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A fn that returns a Result ends every path with Ok(value) or Err(error), and the ensures read
    them with `r is Ok` and `r->Ok_0` (R1). `?` on a Result either gives the Ok value or returns
    the Err from the fn on the spot (R2).
H2. digit: an if/else on the digit test, Ok in one branch and Err in the other (R1). two_digits:
    two `let … = digit(…)?;` lines, then Ok of the number (R2, R1). The early Err returns satisfy
    the ensures because digit's spec says Err means "not a digit".
H3. digit: if b'0' <= c && c <= b'9' { Ok(c - b'0') } else { Err(DigitErr::NotDigit) }.
    two_digits: let x = digit(a)?; then the same for b into y; the last line is Ok(10 * x + y).
*/
