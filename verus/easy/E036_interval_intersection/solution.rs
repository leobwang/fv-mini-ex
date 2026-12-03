// E036 | Interval intersection | 2-3 min | impl, &self methods, spec methods
// GOAL
//   Intersect two closed integer intervals. An interval with lo > hi is empty.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The method below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · intersect
  1. Read the spec through the spec method: r.contains(x) means r.lo <= x <= r.hi, and the
     same for self and other.                                                                  R1
  2. Work out each end of r from the ends of the two inputs, read as self.lo, other.lo, self.hi,
     other.hi. x lies in both intervals exactly when it is above both lower ends and below both
     upper ends. Each end of r is one `if` expression choosing between two fields (E002).      R2
  3. Return a struct literal Interval { lo: …, hi: … }: the verifier then knows r.lo and r.hi.  R3
  4. The ensures is a forall with <==>: both directions, for every x. An empty result needs no
     special case: when lo > hi, r.contains(x) is false for every x, which is what the spec asks
     when the inputs do not overlap.                                                           R4
  Checkpoints. A lower end chosen wrongly (the smaller of self.lo and other.lo, or self.lo
  alone): "postcondition not satisfied" on the ensures. The same error for an upper end chosen
  wrongly (the larger of the two, or self.hi alone). The ✔/✘ tree puts ✘ under
  `r.contains(x) ==>` here, but it does so whatever the body, also when r is too small (e.g. an
  empty interval for overlapping inputs). To see which direction fails, bind
  `let r = Interval { … };` and before returning r probe
  assert(forall|x: int| r.contains(x) ==> self.contains(x) && other.contains(x));   fails: too large
  assert(forall|x: int| self.contains(x) && other.contains(x) ==> r.contains(x));   fails: too small
  For the four wrong ends above the first probe fails (r contains a point an input does not).
*/
// BEGIN SPEC
struct Interval {
    lo: i64,
    hi: i64,
}

impl Interval {
    spec fn contains(&self, x: int) -> bool {
        self.lo <= x <= self.hi
    }

    fn intersect(&self, other: &Interval) -> (r: Interval)
        ensures forall|x: int| r.contains(x) <==> self.contains(x) && other.contains(x),
// END SPEC
    {
        Interval {
            lo: if self.lo >= other.lo { self.lo } else { other.lo },
            hi: if self.hi <= other.hi { self.hi } else { other.hi },
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Read r.contains(x) as r.lo <= x <= r.hi (R1): x must be above both lower ends and below both
    upper ends.
H2. The lower end of r is the larger of self.lo and other.lo, the upper end the smaller of
    self.hi and other.hi: one `if` expression each on the fields (R2), in a struct literal (R3).
    Empty results need no special case: lo > hi already means empty, and both directions of the
    <==> (R4) still hold.
H3. Interval { lo: if self.lo >= other.lo { self.lo } else { other.lo }, hi: (the smaller one) }
*/
