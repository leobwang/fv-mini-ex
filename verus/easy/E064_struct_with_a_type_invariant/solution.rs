// E064 | Struct with a type invariant | 2-3 min | #[verifier::type_invariant], use_type_invariant, private fields in a mod, pub closed spec fn
// GOAL
//   Interval holds two u64 bounds lo and hi in private fields inside `mod iv`. Its type invariant
//   inv says lo <= hi: Verus proves it for every value built with a struct literal Interval { .. },
//   and `use_type_invariant` gives it back for a value you are handed. Specs see the bounds only
//   through the spec fns lo() and hi(). Implement width(), which is hi - lo; new(a, b), the
//   interval from min(a, b) to max(a, b) (the smaller and the larger of a and b); and extend(d),
//   the same interval with hi raised by d.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · width
  1. The ensures speak of self.hi() and self.lo(); inside `mod iv` these are just the fields
     (as int), so the goal is r == self.hi - self.lo.                                         R2
  2. The answer is self.hi - self.lo, an exec u64 subtraction: it must not go below 0. Nothing
     says lo <= hi for the `self` you are handed until you ask for inv: one
     `proof { use_type_invariant(self); }` line before the subtraction.                        R1
  Checkpoints. Without the R1 step: "possible arithmetic underflow/overflow" on
  self.hi - self.lo.
*/
// BEGIN SPEC
mod iv {
    use vstd::prelude::*;

    pub struct Interval {
        lo: u64,
        hi: u64,
    }

    impl Interval {
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            self.lo <= self.hi
        }

        pub closed spec fn lo(self) -> int {
            self.lo as int
        }

        pub closed spec fn hi(self) -> int {
            self.hi as int
        }

        pub fn width(&self) -> (r: u64)
            ensures
                r == self.hi() - self.lo(),
// END SPEC
        {
            proof { use_type_invariant(self); }
            self.hi - self.lo
        }

        /* SKELETON · new
          1. Every struct literal must satisfy inv, so build it with the smaller argument in lo:
             split on a <= b and write one literal per branch.                                 R3
          Checkpoints. With a single literal Interval { lo: a, hi: b } and no split:
          "constructed value may fail to meet its declared type invariant" on the literal (and
          nothing else: after that error Verus assumes lo <= hi, so the ensures look fine).
        */
// BEGIN SPEC
        pub fn new(a: u64, b: u64) -> (r: Interval)
            ensures
                r.lo() == (if a <= b { a } else { b }),
                r.hi() == (if a <= b { b } else { a }),
// END SPEC
        {
            if a <= b { Interval { lo: a, hi: b } } else { Interval { lo: b, hi: a } }
        }

        /* SKELETON · extend
          1. Here `self` is taken by value, so ask for inv with a reference: &self.               R4
          2. Return a literal with the same lo and hi + d. Its inv, lo <= hi + d, follows from
             the old inv (step 1); hi + d fits in u64 by the `requires`.                     R3, W1
          Checkpoints. Without the step 1 line: "constructed value may fail to meet its declared
          type invariant" on the literal. With use_type_invariant(self) (no &): "use of moved
          value: `self`", a Rust error, so nothing is verified.
        */
// BEGIN SPEC
        pub fn extend(self, d: u64) -> (r: Interval)
            requires
                self.hi() + d <= u64::MAX,
            ensures
                r.lo() == self.lo(),
                r.hi() == self.hi() + d,
// END SPEC
        {
            proof { use_type_invariant(&self); }
            Interval { lo: self.lo, hi: self.hi + d }
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. width and extend need the invariant of the value they are handed, and Verus hands it over
    only when asked (R1, R4). new only has to put the smaller argument in lo (R3).
H2. width: use_type_invariant(self) on a &self, then subtract (R1). new: if a <= b one literal,
    otherwise the other (R3). extend: self is by value, so use_type_invariant(&self) (R4), then
    build the literal with hi + d; its inv follows from the old one (W1).
H3. width: proof { use_type_invariant(self); } then self.hi - self.lo.
    extend: proof { use_type_invariant(&self); } then Interval { lo: self.lo, hi: self.hi + d }.
*/
