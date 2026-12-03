// E044 | Narrowing casts | 1-3 min | exec as casts, value known only when it fits
// GOAL
//   low_byte: keep the low 8 bits. to_u8: convert only when the value fits.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · low_byte
  1. Reduce x into the range of u8 first: x % 256 is below 256, and it is exactly the value
     the ensures asks for.                                                                    R2
  2. Cast the reduced value to u8: it fits, so the cast is exact and r == x % 256.            R1
  Checkpoint. Casting x itself (x as u8, no reduction): "postcondition not satisfied" on
  `r == x % 256`, with the note "value may be out of range of the target type".
*/
// BEGIN SPEC
fn low_byte(x: u32) -> (r: u8)
    ensures r == x % 256,
// END SPEC
{
    (x % 256) as u8
}

/* SKELETON · to_u8
  1. Test x < 256 before casting: on that branch the context knows x fits in u8.              R3
  2. There return Some of x cast to u8 (exact by R1); on the other branch return None.        R1
  Checkpoint. Without the test (always Some(x as u8)): "postcondition not satisfied" on
  `r is Some <==> x < 256` and on `r is Some ==> r->0 == x`. Trust these error lines: the ✔/✘
  tree marks the second clause ✔ although it is reported as failed.
*/
// BEGIN SPEC
fn to_u8(x: u32) -> (r: Option<u8>)
    ensures
        r is Some <==> x < 256,
        r is Some ==> r->0 == x,
// END SPEC
{
    if x < 256 { Some(x as u8) } else { None }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A bare x as u8 compiles, but the postcondition fails: the verifier knows the value of a narrowing
    cast only when the value fits in u8 (R1). It does not know that x as u8 is x % 256.
H2. Make the value fit before casting: low_byte reduces it with % (R2), to_u8 tests it with an if
    (R3). W1 tests first on another object, then casts a value that division keeps small.
H3. low_byte: (x % 256) as u8    to_u8: on the branch x < 256 return Some(x as u8), else None.
*/
