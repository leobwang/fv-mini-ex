// E024 | Swap two cells | 1-2 min | &mut, old, final
// GOAL
//   Swap the values behind two mutable references.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · swap
  Read the spec first: *old(b) is b's value on entry, *final(a) is a's value on return.
  1. Save a's entry value in a temporary before anything overwrites it: the last write needs
     it, and exec code cannot read old(a).                                                      R2
  2. Write b's value into *a (now *a is *old(b): the first postcondition).                      R1
  3. Write the temporary into *b (the second postcondition).                                    R1 R2
  Checkpoints. Without step 3: "postcondition not satisfied" on *final(b) == *old(a). Without
  step 2: the same error on *final(a) == *old(b). Without the temporary (`*a = *b; *b = *a;`):
  "postcondition not satisfied" on *final(b) == *old(a), since *a already holds b's value.
  Deleting only the `let` is a Rust error (cannot find value), not a Verus one.
*/
// BEGIN SPEC
fn swap(a: &mut u64, b: &mut u64)
    ensures
        *final(a) == *old(b),
        *final(b) == *old(a),
// END SPEC
{
    let t = *a;
    *a = *b;
    *b = t;
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Plain Rust works; the point is reading the spec: *old(x) is x on entry, *final(x) is x on
    return (R1, R2).
H2. The first write destroys one of the two entry values, and exec code cannot say old(a). Save
    that value in a temporary before the first write (R2), then write each cell once (R1).
H3. let t = *a; then *a = *b; the last write puts t where *old(a) must end up.
*/
