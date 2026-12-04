// E096 | Add to a HashMap entry | 2-3 min | std HashMap, entry API, or_insert, &mut V, view m@
// GOAL
//   Add d to the value stored under the key k in m: HashMap<u64, u64> (std::collections::HashMap).
//   A missing key counts as 0, so it ends holding d. m@ is the map's view, a spec Map<u64, u64>
//   whose key set is m@.dom(); old(m) / final(m) are m at entry / exit. Use the entry API:
//   m.entry(k).or_insert(0) is a &mut u64 into the map, and you write the new value through it
//   (get and remove, E061's way to read, are banned). The requires keeps the sum within u64.
// BANNED: get, remove
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//   W1 (optional) combines them with an if.
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use std::collections::HashMap;

verus! {

/* SKELETON · add_to
  1. Get a reference r: &mut u64 to k's value with m.entry(k).or_insert(0). If k is absent it is
     added with 0, so *r is the old value when k is present and 0 when it is not.       R1, R2
  2. Write the new value through it: *r is set to *r + d. When r is no longer used, m@ is
     old(m)@ with k mapped to that value.                                                     R3
     The requires bounds *r + d in the present case, and 0 + d fits in the absent one.       R4
  Checkpoints. Without step 2: "postcondition not satisfied" on the ensures. With a copy
  (let mut c: u64 = *m.entry(k).or_insert(0); then c = c + d) instead of a write through r:
  the same error, because the map still holds the old value.
*/
// BEGIN SPEC
fn add_to(m: &mut HashMap<u64, u64>, k: u64, d: u64)
    requires old(m)@.dom().contains(k) ==> old(m)@[k] + d <= u64::MAX,
    ensures final(m)@ == old(m)@.insert(k, ((if old(m)@.dom().contains(k) { old(m)@[k] } else { 0 }) + d) as u64),
// END SPEC
{
    let r = m.entry(k).or_insert(0);
    *r = *r + d;
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two lines: one call that gives a reference into the map (R1, R2), one write through it (R3).
H2. m.entry(k).or_insert(0) returns r: &mut u64 with *r == old(m)@[k] if k is present, else 0
    (R2). After *r = e, the map holds e under k (R3). The requires makes *r + d safe (R4).
H3. let r = m.entry(k).or_insert(0); then *r = *r + d;
*/
