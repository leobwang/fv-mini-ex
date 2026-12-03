// E061 | HashMap counter | 2-3 min | std HashMap, view m@, get, insert
// GOAL
//   Count one more occurrence of the key k in m: HashMap<u64, u64>, a map from keys to counts
//   (std::collections::HashMap). m@ is its view, a spec Map<u64, u64> (E022), and old(m) /
//   final(m) are m at entry / exit. A key that is absent counts as 0, so it ends with count 1.
//   Read the count with m.get(&k) and write the new one with m.insert(k, c).
// BANNED: entry
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//   W1–W2 (optional) combine them with contains_key and remove.
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use std::collections::HashMap;

verus! {

/* SKELETON · bump
  1. Work out the new count c: u64 with a match on m.get(&k). In the Some(v) arm, v is a
     reference &u64 to the stored count (*v == m@[k]), so c is *v + 1. In the None arm, k is
     absent and c is 1.                                                                          R2
  2. Store it: m.insert(k, c), after the match. Now m@ is old(m)@ with k mapped to c.            R1
  Checkpoints. Without step 2: "postcondition not satisfied" on the ensures. With c = *v in the
  Some arm (no + 1): the same error.
*/
// BEGIN SPEC
fn bump(m: &mut HashMap<u64, u64>, k: u64)
    requires old(m)@.contains_key(k) ==> old(m)@[k] < u64::MAX,
    ensures final(m)@ == old(m)@.insert(k, if old(m)@.contains_key(k) { (old(m)@[k] + 1) as u64 } else { 1 }),
// END SPEC
{
    let c: u64 = match m.get(&k) {
        Some(v) => *v + 1,
        None => 1,
    };
    m.insert(k, c);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. vstd specifies HashMap through its view m@: get reads m@, insert updates it (R1, R2).
H2. m.get(&k) is Some(v) exactly when m@.contains_key(k), and then *v == m@[k] (R2). After
    m.insert(k, c), m@ == old(m)@.insert(k, c) (R1). The requires keeps *v + 1 from overflowing.
H3. let c: u64 = match m.get(&k) { Some(v) => *v + 1, None => 1 }; then m.insert(k, c);
*/
