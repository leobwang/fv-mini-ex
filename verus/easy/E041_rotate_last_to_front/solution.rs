// E041 | Rotate last to front | 1-3 min | Vec pop, insert, unwrap
// GOAL
//   Move the last element of a non-empty Vec to the front, in place.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · rotate_right
  1. Take the last element off: v.pop() returns an Option holding it, and v loses its last
     entry.                                                                                    R1
  2. Get the element out of the Option with unwrap, call it x; the `requires` v.len() > 0
     makes the Option Some.                                                                    R2
  3. Put it back in front with insert at index 0: x goes before every entry, which all move one
     place right.                                                                              R3
  No loop, no invariant, no assert: the vstd specs of pop and insert give the postcondition.
  Checkpoints. Without the R3 step: "postcondition not satisfied" on the ensures. With
  v.push(x) in place of the insert: the same error. With v.insert(1, x): "precondition not
  satisfied" on the insert (after the pop, v may be empty) and "postcondition not satisfied".
*/
// BEGIN SPEC
fn rotate_right(v: &mut Vec<u64>)
    requires v.len() > 0,
    ensures final(v)@ == seq![old(v)@.last()] + old(v)@.drop_last(),
// END SPEC
{
    let x = v.pop().unwrap();
    v.insert(0, x);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two Vec methods do all the work: one takes from the back (R1), one puts at any index (R3).
H2. pop returns an Option holding the last element (R1); unwrap it, which the `requires` allows
    (R2); insert at index 0 puts it in front (R3).
H3. let x = v.pop().unwrap(); then R3's insert, with index 0.
*/
