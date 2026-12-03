// E042 | ASCII upper case | 1-2 min | u8, byte literals
// GOAL
//   Upper-case one ASCII byte; leave every other byte unchanged.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · to_upper
  1. Test whether c is a lower-case letter, in exec code: the two halves of the ensures' chained
     comparison joined by &&, with byte literals as the bounds.                          R1, R2
  2. The branch where the test holds returns c - 32. The test puts c >= b'a' (97) in its
     context, so the u8 subtraction cannot underflow.                                          R2
  3. The other branch returns c unchanged: it knows the test was false.                        R2
  Checkpoints. Returning c - 32 alone: "possible arithmetic underflow/overflow" on `c - 32` and
  "postcondition not satisfied" on the second ensures. Testing only c <= b'z': the same two
  errors. Testing only b'a' <= c: "postcondition not satisfied" on the second ensures. Writing
  the test as b'a' <= c <= b'z': "cannot use `vstd::prelude::spec_chained_cmp` in executable
  context".
*/
// BEGIN SPEC
fn to_upper(c: u8) -> (r: u8)
    ensures
        b'a' <= c <= b'z' ==> r == c - 32,
        !(b'a' <= c <= b'z') ==> r == c,
// END SPEC
{
    if b'a' <= c && c <= b'z' {
        c - 32
    } else {
        c
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two cases, as in the ensures: one `if` whose test is "c is a lower-case letter", with the
    bounds written as byte literals (R1).
H2. Exec code has no chained comparisons: join the two halves with && (R2). Inside the branch
    where the test holds, c >= b'a' (97) is known, so c - 32 cannot underflow (R1, R2); the
    other branch knows the test was false.
H3. if b'a' <= c && c <= b'z' { … } else { … }: the first branch subtracts 32, the second
    returns c as is.
*/
