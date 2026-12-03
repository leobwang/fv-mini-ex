// M050 | Running statistics | 10-15 min | struct invariant, Ghost field, &mut self, sum spec
// GOAL
//   Stats keeps count, total and max of all values added so far; the ghost field `seen` records
//   them. Implement `add` so that `well_formed` is preserved.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The method below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · add
  1. Unfold sum on the pushed log: assert self.seen@.push(x).drop_last() =~= self.seen@.
     The same assertion also keeps the old witness for max valid (W2).                       R3
  2. Update max: take x when it is bigger than max (or when the stats are empty).             R4
  3. count + 1 and total + x. Neither can overflow: the `requires` on old(self) bound them.    R2
  4. Record x in the ghost field: seen becomes Ghost(the old seen@ with x pushed).            R1
  5. When max is now x, the `exists` conjunct needs a witness: the new last index of seen@.
     Assert what the element there is.                                                      R5
  6. At the return every conjunct of well_formed must hold for the new field values (R2):
     count is the length, total is the sum (step 1), max bounds every element (step 2) and is
     one of them (steps 1 and 5).
  Checkpoints. Without the R3 step: "postcondition not satisfied" on final(self).well_formed(),
  with ✘ on the total == sum conjunct and on the exists conjunct. Without the max update: the
  same error, ✘ on the forall bound. Without the R5 step: the same error on
  final(self).well_formed(), but the ✔/✘ tree shows every conjunct ✔ and Verus adds "failed to
  prove an assertion even though all of its sub-assertions succeeded" (see Reading the verifier
  output in cheatsheet.md). Without the R1 step: the same error, and "assertion failed" on the
  R5 assert.
*/
// BEGIN SPEC
spec fn sum(s: Seq<u64>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { sum(s.drop_last()) + s.last() }
}

struct Stats {
    count: u64,
    total: u64,
    max: u64,
    seen: Ghost<Seq<u64>>,
}

impl Stats {
    spec fn well_formed(&self) -> bool {
        &&& self.count == self.seen@.len()
        &&& self.total == sum(self.seen@)
        &&& forall|i: int| 0 <= i < self.seen@.len() ==> self.seen@[i] <= self.max
        &&& self.seen@.len() == 0 ==> self.max == 0
        &&& self.seen@.len() > 0 ==> exists|i: int| 0 <= i < self.seen@.len() && self.seen@[i] == self.max
    }

    fn new() -> (s: Stats)
        ensures s.well_formed(), s.seen@ == Seq::<u64>::empty(),
    {
        Stats { count: 0, total: 0, max: 0, seen: Ghost(Seq::empty()) }
    }

    fn add(&mut self, x: u64)
        requires
            old(self).well_formed(),
            old(self).count < u64::MAX,
            old(self).total + x <= u64::MAX,
        ensures
            final(self).well_formed(),
            final(self).seen@ == old(self).seen@.push(x),
// END SPEC
    {
        assert(self.seen@.push(x).drop_last() =~= self.seen@);
        if self.count == 0 || x > self.max {
            self.max = x;
        }
        self.count = self.count + 1;
        self.total = self.total + x;
        self.seen = Ghost(self.seen@.push(x));
        // WHY: the exists for max needs a witness; the new last index is one when max == x.
        assert(self.seen@[self.seen@.len() - 1] == x);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Update the three exec fields, then the ghost field (R1), so that every conjunct of
    well_formed holds at the return (R2). W1 and W2 in the guide have the same shape.
H2. sum peels the LAST element: assert that seen@ with x pushed, minus its last element, is
    seen@ (R3); that also keeps the old max witness. max: take x when it is bigger (R4). When max
    becomes x, the exists needs the new last index as its witness (R5). The requires make
    count + 1 and total + x safe.
H3. first:  assert(self.seen@.push(x).drop_last() =~= self.seen@);
    max:    if self.count == 0 || x > self.max { self.max = x; }
    last:   assert(self.seen@[self.seen@.len() - 1] == x);   (after the ghost update)
*/
