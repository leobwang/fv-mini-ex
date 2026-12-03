// E082 | Checked multiply-add | 2-3 min | i64 checked_mul, checked_add, ? on Option, i128 widening
// GOAL
//   For a, b, c: i64, return Some(a * b + c) when the exact integer a * b + c lies in i64's range
//   [i64::MIN, i64::MAX] = [-2^63, 2^63 - 1], and None when it does not. None must mean exactly
//   that the final value does not fit, even when the product a * b alone does not fit in i64.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · mul_add
  1. Do not chain the checks at i64. a * b can overflow i64 while a * b + c fits (a * b = 2^63,
     c = -1), so a None from an i64 checked_mul is not a None of the answer.                  R2
  2. Widen a, b and c to i128 and chain the checked multiply and add there, unwrapping each
     with `?`. An early None now means the integer a * b is outside i128's range, too far for
     any i64 c to bring back, so returning None there is right.                              R1 R2
  3. Test the i128 value against i64's range: None outside it, Some(… as i64) inside, where the
     cast is exact.                                                                            R3
  Checkpoints. With the i64 chain a.checked_mul(b)?.checked_add(c) as the whole body:
  "postcondition not satisfied" on `r is Some <==> …`. Without the range test (Some(t as i64) at
  once): "postcondition not satisfied" on both clauses, with the note "value may be out of range
  of the target type". With plain * and + at i128 instead of the checked chain: "possible
  arithmetic underflow/overflow" on the multiplication and on the addition.
*/
// BEGIN SPEC
fn mul_add(a: i64, b: i64, c: i64) -> (r: Option<i64>)
    ensures
        r is Some <==> i64::MIN <= (a as int) * (b as int) + (c as int) <= i64::MAX,
        r is Some ==> r->0 == (a as int) * (b as int) + (c as int),
// END SPEC
{
    // WHY: at i128 a None from checked_mul means a * b is outside i128, which no i64 c can undo.
    let t = (a as i128).checked_mul(b as i128)?.checked_add(c as i128)?;
    if t < i64::MIN as i128 || t > i64::MAX as i128 {
        None
    } else {
        Some(t as i64)
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Try a.checked_mul(b)?.checked_add(c) first and read the failed postcondition: which inputs
    give None although a * b + c fits? R2's chain needs its requires for the same reason.
H2. Do the chain one size up, at i128 (R1, R2): its None exits are then correct without any
    proof. The result t is an i128; finish with R3's range test and a cast back to i64.
H3. let t = (a as i128).checked_mul(b as i128)?.checked_add(c as i128)?; then
    if t < i64::MIN as i128 || t > i64::MAX as i128 { None } else { … }
*/
