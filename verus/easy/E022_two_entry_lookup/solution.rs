// E022 | Two-entry lookup | 2-3 min | Map, map![], dom, m[k]
// GOAL
//   Return Some(value at q) in the spec map map![k1 => v1, k2 => v2] (a later entry wins when
//   k1 == k2), or None if q is not a key, without building a map at runtime.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lookup2
  1. Read the spec map as inserts: map![k1 => v1, k2 => v2] is k1 => v1 inserted first, then
     k2 => v2, which overwrites it when k1 == k2. Its keys are k1 and k2.                  R1 R2
  2. Test q == k2 first and return Some(v2): at k2 the map holds v2 even when k1 == k2.     R1 R3
  3. Otherwise test q == k1 and return Some(v1): here q != k2, so the k1 entry was not
     overwritten.                                                                           R1 R3
  4. Otherwise return None: q is neither key, so it is not in the domain.                  R2 R3
  No loop, no proof lines: an `if … else if … else` expression is the whole body.
  Checkpoints. Testing k1 before k2: "postcondition not satisfied" on `r is Some ==> r->0 == …`
  (✘ on `r.0 == … .index(old(q))`; it fails when k1 == k2). Without the k1 test (step 3):
  the same error on `r is Some <==> … .dom().contains(q)`. Without the k2 test (step 2): the
  error on both postconditions.
*/
// BEGIN SPEC
fn lookup2(k1: u64, v1: u64, k2: u64, v2: u64, q: u64) -> (r: Option<u64>)
    ensures
        r is Some <==> map![k1 => v1, k2 => v2].dom().contains(q),
        r is Some ==> r->0 == map![k1 => v1, k2 => v2][q],
// END SPEC
{
    // WHY: test k2 first; if k1 == k2 the second entry wins.
    if q == k2 {
        Some(v2)
    } else if q == k1 {
        Some(v1)
    } else {
        None
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The keys are k1 and k2 (R2), and the literal is two inserts in order (R1): what is the value
    at k1 when k1 == k2?
H2. One if-else chain returning an Option (R3). Test the key inserted LAST first (R1), then the
    other key, and return None when q is neither (R2).
H3. if q == k2 { Some(v2) } else if q == k1 { … } else { None }
*/
