// E089 | Use a type invariant | 1-2 min | use_type_invariant(self), use_type_invariant(&*self) in a &mut self method, field assignment re-checks the type invariant
// GOAL
//   A Percent holds a percentage v: u8 in a private field. Its view self@ is v as a nat. Its
//   invariant is Style T: a #[verifier::type_invariant] predicate inv, here v <= 100, rather than
//   a well_formed() precondition. Verus proves inv for every Percent that is built or assigned,
//   but assumes it for a Percent you are handed only when you ask. Implement get(), which returns
//   the percentage and passes the bound r <= 100 on to callers, and complement(), which replaces
//   the percentage p by 100 - p in place.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub struct Percent {
    v: u8,
}

impl View for Percent {
    type V = nat;

    closed spec fn view(&self) -> nat {
        self.v as nat
    }
}
// END SPEC

impl Percent {
// BEGIN SPEC
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        self.v <= 100
    }
// END SPEC

    /* SKELETON · get
      1. Inside this file self@ is just the field, so the goals are r == self.v and r <= 100.
         Return the field.
      2. r <= 100 is inv, which is not known for the `self` you are handed until you ask: one
         `proof { use_type_invariant(self); }` line before the return.                        R1
      Checkpoints. Without the R1 step: "postcondition not satisfied" on r <= 100.
    */
// BEGIN SPEC
    pub fn get(&self) -> (r: u8)
        ensures
            r == self@,
            r <= 100,
// END SPEC
    {
        proof { use_type_invariant(self); }
        self.v
    }

    /* SKELETON · complement
      1. Here self is a &mut Percent, so ask for inv with a shared reborrow, &*self, before
         touching the field.                                                                  R2
      2. Assign the field 100 - v. The u8 subtraction needs v <= 100 (step 1). The assignment
         itself makes Verus re-check inv for the new value, 100 - v <= 100, which holds.        R3
      Checkpoints. Without the step 1 line: "possible arithmetic underflow/overflow" on
      100 - self.v. With use_type_invariant(self) (no &*): "this type is not a datatype", an
      error that stops Verus before it verifies anything.
    */
// BEGIN SPEC
    pub fn complement(&mut self)
        ensures
            final(self)@ == 100 - old(self)@,
// END SPEC
    {
        proof { use_type_invariant(&*self); }
        self.v = 100 - self.v;
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both functions need inv of the Percent they are handed, and Verus hands it over only when
    asked (R1 for &self, R2 for &mut self).
H2. get: use_type_invariant on self, then return the field (R1). complement: use_type_invariant
    on &*self, then assign the field 100 - v (R2); that assignment keeps inv (R3).
H3. get: proof { use_type_invariant(self); } then self.v.
    complement: proof { use_type_invariant(&*self); } then self.v = 100 - self.v;
*/
