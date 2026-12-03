// E039 | Double every element | 2-3 min | spec closures, map_values
// GOAL
//   Return a Vec with every element of v doubled (widened to u64).
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · double_all
  1. A new Vec r: Vec<u64> and one loop, for i in 0..v.len(), whose body pushes the doubled
     v[i] onto the end of r.                                                                  R2
  2. Invariant: "r holds the doubled part of v scanned so far". Its shape is a subrange of v@
     that ends at i (written i as int), mapped with the same spec closure as the ensures:     R1 R2
       r@ == v@.subrange(…, i as int).map_values(|x: u32| …)
     It must hold at i = 0, when r is still empty, so it cannot talk about all of v@.
  3. In the body: widen v[i] to u64 BEFORE multiplying, so the doubling cannot overflow,
     then push the result.                                                                    R3
  4. After the loop i == v.len(), so the subrange is all of v@ and the invariant is the
     postcondition: nothing more to add.
  Checkpoints. Without the invariant: "postcondition not satisfied". Without the push:
  "invariant not satisfied at end of loop body". Multiplying first, (2 * v[i]) as u64:
  "possible arithmetic underflow/overflow" on 2 * v[i]. An invariant about all of v@
  (no subrange): "invariant not satisfied before loop" and "invariant not satisfied at end
  of loop body".
*/
// BEGIN SPEC
fn double_all(v: &Vec<u32>) -> (r: Vec<u64>)
    ensures r@ == v@.map_values(|x: u32| (2 * x) as u64),
// END SPEC
{
    let mut r: Vec<u64> = Vec::new();
    for i in 0..v.len()
        invariant r@ == v@.subrange(0, i as int).map_values(|x: u32| (2 * x) as u64),
    {
        r.push(2 * (v[i] as u64));
    }
    r
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Like E019: push one element per pass of a for loop over 0..v.len() (R2), and widen before
    you multiply (R3).
H2. The invariant says r is the prefix of v scanned so far, mapped with the ensures' spec
    closure (R1): r2_map_tail's invariant with a prefix in place of the tail (R2). Push
    2 * (v[i] as u64), not (2 * v[i]) as u64 (R3). At the end i == v.len().
H3. invariant r@ == v@.subrange(0, i as int).map_values(|x: u32| (2 * x) as u64),
*/
