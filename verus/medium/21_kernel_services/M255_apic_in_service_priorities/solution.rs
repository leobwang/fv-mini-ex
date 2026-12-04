// M255 | APIC in-service priority stack | 15-20 min | &mut Vec push/pop with old/final, pairwise forall predicate, exec >> as the spec >>, proof fn by (bit_vector), induction lemma with decreases, bound by contradiction
// GOAL
//   The x86 local APIC delivers interrupt vectors v: u8. Vectors 0-31 are reserved for CPU
//   exceptions (FIRST_EXTERNAL_VECTOR = 32), and class(v) = v >> 4 is v's priority class (0-15).
//   Model (single CPU): the in-service register (ISR) is a stack isr of the vectors whose handlers
//   are running, innermost last; wf(s) says every vector is >= 32 and classes strictly rise along
//   s. try_deliver(isr, v) pushes v and returns true exactly when v >= 32 and isr is empty or
//   class(v) is above the last vector's class; otherwise it returns false, isr unchanged. eoi(isr)
//   pops and returns the innermost vector (None when empty). depth_bound(s): wf(s) implies
//   s.len() <= 14. A subset of KVM's lapic.c (apic_set_isr, apic_set_eoi): the 256-bit hardware
//   ISR is this stack, its highest set bit the last entry. Not modeled: TPR/PPR, IRR, EOI broadcast.
//
// GUIDE
//   Entries R1–R8 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · try_deliver
  1. Reject a reserved vector first: if v < FIRST_EXTERNAL_VECTOR, return false and leave isr
     alone.                                                                                    R2
  2. Reject a vector that does not outrank the innermost one. With n = isr.len(), compare the
     exec classes v >> 4 and isr[n - 1] >> 4, and test n > 0 first, on the left of the &&: the
     read needs a last element.                                                             R2 R3
  3. Otherwise push v and return true. wf of the longer stack needs no step: the test of step 2
     puts class(v) above the last class, and wf puts every earlier class below it.             R1
  Checkpoints (try each on a copy: `./check -v --scratch <copy>`). Without step 1:
  "postcondition not satisfied" on the wf clause and on the `r <==> …` clause (once each, at the
  final `true`). Without `n > 0 &&`: "possible arithmetic underflow/overflow" on `n - 1`. With `<`
  in place of `<=` in step 2 (an equal class accepted): the same two postcondition failures as
  without step 1.
*/
// BEGIN SPEC
// Vectors 0-31 are reserved for CPU exceptions.
pub const FIRST_EXTERNAL_VECTOR: u8 = 32;

// The priority class of a vector: its top four bits.
pub open spec fn class(v: u8) -> u8 {
    v >> 4
}

// The in-service stack s, innermost last: no reserved vector, and classes strictly rise.
pub open spec fn wf(s: Seq<u8>) -> bool {
    &&& forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] >= FIRST_EXTERNAL_VECTOR
    &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> class(#[trigger] s[i]) < class(#[trigger] s[j])
}

pub fn try_deliver(isr: &mut Vec<u8>, v: u8) -> (r: bool)
    requires
        wf(old(isr)@),
    ensures
        wf(final(isr)@),
        r <==> v >= FIRST_EXTERNAL_VECTOR && (old(isr).len() == 0 || class(v) > class(old(isr)@.last())),
        r ==> final(isr)@ == old(isr)@.push(v),
        !r ==> final(isr)@ == old(isr)@,
// END SPEC
{
    if v < FIRST_EXTERNAL_VECTOR {
        return false;
    }
    let n = isr.len();
    // WHY: `n > 0` on the left guards both `n - 1` and the read isr[n - 1].
    if n > 0 && (v >> 4) <= (isr[n - 1] >> 4) {
        return false;
    }
    isr.push(v);
    true
}

/* SKELETON · eoi
  1. Retire the innermost vector: pop it and return what the pop returns. Every clause, wf of
     the shorter stack included, follows with no step.                                         R4
  Checkpoints (try each on a copy: `./check -v --scratch <copy>`). With the stub `None`:
  "postcondition not satisfied" on the clause for a non-empty ISR.
*/
// BEGIN SPEC
pub fn eoi(isr: &mut Vec<u8>) -> (r: Option<u8>)
    requires
        wf(old(isr)@),
    ensures
        wf(final(isr)@),
        old(isr).len() == 0 ==> r is None && final(isr)@ == old(isr)@,
        old(isr).len() > 0 ==> r == Some(old(isr)@.last()) && final(isr)@ == old(isr)@.drop_last(),
        r matches Some(x) ==> forall|k: int| 0 <= k < final(isr).len() ==> class(#[trigger] final(isr)@[k]) < class(x),
// END SPEC
{
    isr.pop()
}

/* SKELETON · depth_bound
  1. A bit-vector lemma about one vector v: u8, a proof fn by (bit_vector): a vector that is not
     reserved (its requires) has class at least 2 and at most 15. That requires is the only fact
     the bit-vector solver sees.                                                               R5
  2. An induction lemma over the positions i of a wf stack s, with decreases i: going up the
     stack, each level raises the class by at least one, starting from the bottom vector, whose
     class step 1 bounds below. The base case calls step 1 at s[0]; the inductive case calls the
     lemma itself at i - 1. (The formula is in H3.)                                       R7 R6
  3. depth_bound by contradiction: when s.len() > 14, call step 2 at the first position past the
     bound and step 1 at the vector there; their facts contradict.                         R8 W1
  Write the two lemmas after depth_bound's body (outside the spec regions).
  Checkpoints (try each on a copy: `./check -v --scratch <copy>`). Without step 1's call in the
  base case, or without the recursive call: "postcondition not satisfied" on the induction
  lemma's ensures. Without `by (bit_vector)` on step 1: "postcondition not satisfied" on both of
  its ensures. Without its `requires`: "bitvector assertion not satisfied". Without either call in
  depth_bound: "postcondition not satisfied" on `s.len() <= 14`. With step 2 called at
  15 (step 1 still at s[14]): "precondition not satisfied" on the call, and the same
  postcondition failure.
*/
// BEGIN SPEC
pub proof fn depth_bound(s: Seq<u8>)
    requires
        wf(s),
    ensures
        s.len() <= 14,
// END SPEC
{
    if s.len() > 14 {
        class_at_least(s, 14);
        // WHY: class_at_least gives class(s[14]) >= 16; the bit-vector lemma caps it at 15.
        class_range(s[14]);
    }
}

proof fn class_range(v: u8)
    by (bit_vector)
    requires
        v >= 32,
    ensures
        v >> 4 >= 2,
        v >> 4 <= 15,
{
}

proof fn class_at_least(s: Seq<u8>, i: int)
    requires
        wf(s),
        0 <= i < s.len(),
    ensures
        class(s[i]) >= i + 2,
    decreases i,
{
    if i == 0 {
        // WHY: the ordinary solver knows nothing about `>>`, so the base case needs the lemma.
        class_range(s[0]);
    } else {
        class_at_least(s, i - 1);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. try_deliver is two early rejects, then a push (R2, R3, R1); eoi is one call (R4). depth_bound
    is W1 with a different bottom: a bit-vector lemma about one vector (R5), an induction over
    positions (R7), and a contradiction at the first position past 14 (R8).
H2. In try_deliver, `n > 0 && (v >> 4) <= (isr[n - 1] >> 4)` guards the read (R2), and the exec
    shifts are the spec classes (R3). In W1 the bottom crate's tier is at least 0 for free; here
    the bottom vector's class is at least 2 only by the bit-vector lemma at s[0] (R6), so the
    induction claims i + 2, not i. The inductive case is the recursive call on i - 1 (R7); wf at
    the pair (i - 1, i) is used with no step.
H3. The two lemma statements (R5, R7); the bodies and depth_bound's calls are yours:
    proof fn class_range(v: u8) by (bit_vector) requires v >= 32 ensures v >> 4 >= 2, v >> 4 <= 15
    proof fn class_at_least(s: Seq<u8>, i: int) requires wf(s), 0 <= i < s.len()
        ensures class(s[i]) >= i + 2  decreases i
*/
