// E048 | Question mark on Option | 1-2 min | ? on Option, checked_mul, checked_add
// GOAL
//   For a, b, c, d: u64, return Some(a * b + c * d) when the products a * b, c * d and their sum
//   all fit in u64 (each at most u64::MAX = 2^64 - 1), and None otherwise. Write it with `?`:
//   each checked step that fails returns None at once, without a match.
//   The check does not see whether you use `?`, only the result: `if let` passes too.
// BANNED: match
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · dot2
  1. The first product with a.checked_mul(b) (R2), unwrapped by `?` (R1): if it is None, dot2
     returns None on that line; otherwise the bound value is a * b.                         R1 R2
  2. The second product c * d the same way.                                                  R1 R2
  3. The last line: the checked sum of the two values. It is already an Option<u64>, so it is
     returned as it is.                                                                       R2
  Checkpoints. With `Some(x + y)` as the last line (plain `+`): "possible arithmetic
  underflow/overflow" on `x + y`. With `.unwrap()` in place of a `?`: "precondition not
  satisfied" on the unwrap, and "postcondition not satisfied" on the first ensures clause (for
  the first `?`, on the second clause too).
*/
// BEGIN SPEC
fn dot2(a: u64, b: u64, c: u64, d: u64) -> (r: Option<u64>)
    ensures
        r is Some <==> (a * b <= u64::MAX && c * d <= u64::MAX && a * b + c * d <= u64::MAX),
        r is Some ==> r->0 == a * b + c * d,
// END SPEC
{
    let x = a.checked_mul(b)?;
    let y = c.checked_mul(d)?;
    x.checked_add(y)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each checked_* call returns an Option whose spec says exactly when it is None (R2). `?` on it
    either gives the value or returns None from dot2 on the spot (R1).
H2. Two `let … = …?;` lines for the products, then the checked sum as the last expression (R1,
    R2). The early None returns satisfy the ensures because checked_mul's spec says None means the
    product is above u64::MAX.
H3. let x = a.checked_mul(b)?; then the same for c and d into y; the last line is
    x.checked_add(y).
*/
