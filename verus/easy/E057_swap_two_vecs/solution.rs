// E057 | Swap two Vecs | 1 min | std::mem::swap, &mut, final
// GOAL
//   Given two Vec<u64> behind mutable references a and b, leave the shorter one in a: afterwards
//   a.len() <= b.len(), and either both are unchanged or their contents are exchanged (old(a) is a
//   on entry, final(a) is a on return). A Vec is not Copy, so `let t = *a;` does not compile.
//
// GUIDE
//   Entry R1 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · order_by_len
  1. Only one case needs work: a is longer than b (compare a.len() and b.len()). There, exchange
     the two Vecs whole with std::mem::swap(a, b). In the other case leave both alone: the first
     alternative of the second `ensures` then holds by itself.                                  R1
  Checkpoints. Without the swap: "postcondition not satisfied" on
  final(a)@.len() <= final(b)@.len(); the second `ensures` still holds.
*/
// BEGIN SPEC
fn order_by_len(a: &mut Vec<u64>, b: &mut Vec<u64>)
    ensures
        final(a)@.len() <= final(b)@.len(),
        (final(a)@ == old(a)@ && final(b)@ == old(b)@) || (final(a)@ == old(b)@ && final(b)@ == old(a)@),
// END SPEC
{
    if a.len() > b.len() {
        std::mem::swap(a, b);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Only the case a.len() > b.len() needs code; the other case changes nothing (R1).
H2. In that case exchange the two Vecs whole, not element by element: std::mem::swap moves the two
    Vec values (pointer, length, capacity), so no element is copied. W1 does the same on u64 cells.
H3. if a.len() > b.len() { std::mem::swap(a, b); }
*/
