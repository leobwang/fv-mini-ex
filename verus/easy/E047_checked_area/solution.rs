// E047 | Checked area | 2-3 min | checked_mul, checked_add, Option
// GOAL
//   A w-by-h rectangle plus a margin m (all u64): return Some(w * h + m) when that value fits in
//   a u64 (at most u64::MAX = 2^64 - 1), and None when it does not. Use u64's checked_mul and
//   checked_add: vstd gives each a spec that says exactly when it returns Some.
//
// GUIDE
//   Entries R1 (the construct) and W1 (it twice in a row), each an experiment (toggle its step,
//   see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · area_plus
  1. Multiply with w.checked_mul(h) and match on the result.                                   R1
  2. Some(a): a is w * h, and a.checked_add(m) is already the answer (its spec is the same iff,
     for a + m).                                                                               R1
  3. None: return None. The product alone is above u64::MAX, and adding m >= 0 keeps it there:
     that step is linear, so it needs no assert (W1 shows the order where one is needed).      W1
  Checkpoints. Returning None in the Some arm: "postcondition not satisfied" on the
  `r is Some <==> …` clause. Writing Some(a + m) instead of the checked add: "possible arithmetic
  underflow/overflow" on `a + m`.
*/
// BEGIN SPEC
fn area_plus(w: u64, h: u64, m: u64) -> (r: Option<u64>)
    ensures
        r is Some <==> w * h + m <= u64::MAX,
        r is Some ==> r->0 == w * h + m,
// END SPEC
{
    match w.checked_mul(h) {
        Some(a) => a.checked_add(m),
        None => None,
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. x.checked_mul(y) returns Some exactly when the int product x * y fits, and then holds it (R1).
    checked_add is the same for x + y.
H2. Two checked steps, the multiplication first: match on w.checked_mul(h); in the Some arm the
    checked add decides the rest. The None arm needs no proof: w * h > u64::MAX already gives
    w * h + m > u64::MAX (compare W1, where the multiplication comes second).
H3. match w.checked_mul(h) { Some(a) => …, None => None }, where … is one checked call on a.
*/
