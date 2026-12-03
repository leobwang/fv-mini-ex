// E053 | Multiset by hand | 1-2 min | vstd::multiset::Multiset, empty, insert, count, len, contains
// GOAL
//   A multiset (a bag) is a set that keeps repeats: m.count(x) is how many copies of x the
//   multiset m holds, m.len() is the total number of copies, and m.contains(x) means
//   m.count(x) > 0. Write the body of bag(a, b, c), the multiset with one copy each of a, b and c
//   (so a value given twice has two copies). one_if(p) is 1 when p holds and 0 otherwise. The
//   lemma bag_facts and its empty body are frozen: your bag alone must make it verify.
//
// GUIDE
//   Entries R1 (the construct) and W1 (it with a Seq's multiset), each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::multiset::Multiset;

verus! {

// BEGIN SPEC
spec fn one_if(p: bool) -> nat {
    if p { 1 } else { 0 }
}
// END SPEC

/* SKELETON · bag
  1. Start from the multiset with no copies at all.                                          R1
  2. Add one copy of a, then of b, then of c: one insert per copy, chained.                  R1
  Checkpoints. With the stub (step 2 missing): "postcondition not satisfied" on the count
  clause and on the len clause of bag_facts. With the insert for c missing (or the one for b):
  the same two failures. Verus reports at most two failures per function, so a third false
  clause stays unreported until these are fixed.
*/
// BEGIN SPEC
spec fn bag(a: int, b: int, c: int) -> Multiset<int>
// END SPEC
{
    Multiset::empty().insert(a).insert(b).insert(c)
}

// BEGIN SPEC
proof fn bag_facts(a: int, b: int, c: int)
    ensures
        forall|x: int| bag(a, b, c).count(x) == one_if(x == a) + one_if(x == b) + one_if(x == c),
        bag(a, b, c).len() == 3,
        bag(a, b, c).contains(b),
        bag(a, b, c) == bag(c, b, a),
{
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The verifier already knows how count, len and contains behave on a multiset built with
    Multiset's own constructors (R1). You only have to build the right multiset.
H2. Start from Multiset::empty() and add the three values one copy at a time with insert (R1).
    Inserting the same value twice keeps two copies, which is what the count clause asks for.
H3. Multiset::empty().insert(a)… with one .insert per value; the order of the inserts does not
    matter (R1's probe: pair(x, y) == pair(y, x)).
*/
