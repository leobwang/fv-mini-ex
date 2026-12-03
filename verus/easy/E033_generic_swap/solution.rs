// E033 | Generic swap | 1-3 min | generics, T: Copy
// GOAL
//   Swap positions i and j of a Vec<T>, for any copyable T.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · swap_elems
  1. Copy both elements out first: a = v[i] and b = v[j]. `T: Copy` lets each read copy the
     element; the two `requires` are the bounds the reads need.                               R1
  2. Then write the copies back crosswise with two `set` calls. Each `set` is one `.update` of
     the `ensures`; a copy keeps its value when the Vec changes afterwards (W1).              R2
  Checkpoints. Without either `set`: "postcondition not satisfied" on the `ensures`. Reading
  v[i] after v.set(i, b) instead of before: the same error (the read sees the new value). The
  order of the two writes does not matter: the reverse order also verifies.
*/
// BEGIN SPEC
fn swap_elems<T: Copy>(v: &mut Vec<T>, i: usize, j: usize)
    requires
        i < v.len(),
        j < v.len(),
    ensures
        final(v)@ == old(v)@.update(i as int, old(v)[j as int]).update(j as int, old(v)[i as int]),
// END SPEC
{
    let a = v[i];
    let b = v[j];
    v.set(i, b);
    v.set(j, a);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Copy both elements into locals before writing either one (R1; W1 copies its `first` the same way).
H2. Two reads, then two writes crosswise with `set` (R2): each `set` adds one `.update` of the
    `ensures`. The order of the two writes does not matter, even when i == j (then both write the
    same value).
H3. let a = v[i]; let b = v[j]; then v.set(i, …) with the copy that belongs at i, and v.set(j, …)
    with the other one.
*/
