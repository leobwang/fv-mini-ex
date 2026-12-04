// M065 | Lookup with a custom equality | 10-15 min | PartialEqSpecImpl, impl PartialEq, obeys_eq_spec, eq_spec vs spec ==, generic search loop, early return
// GOAL
//   A Key names a record: id is the record's number and rev its revision. Two keys are the same
//   record when their ids match, whatever their revs. vstd states what a type's exec == means
//   through PartialEqSpecImpl (frozen below for Key): k.eq_spec(&o) is the spec meaning of
//   k == o (for Key, k.id == o.id), and Key::obeys_eq_spec() == true promises that exec ==
//   returns exactly eq_spec. eq_spec is not spec == (equality of values, every field):
//   Key { id: 7, rev: 1 } and Key { id: 7, rev: 2 } are eq_spec-equal, so exec == on them must
//   return true, yet they are not spec ==.
//   1. Write impl PartialEq for Key. vstd checks that your eq returns eq_spec.
//   2. Write the generic find(v, x) for any T: PartialEq whose obeys_eq_spec() holds: return
//      Some(i) with i < v.len() and v[i].eq_spec(x), or None when no element of v is
//      eq_spec-equal to x. Any hit will do: the ensures do not ask for the first. Returning
//      at the first hit is the short way; a scan that keeps the last hit also verifies.
//   3. Write find_by_id(v, id) by calling find with a probe key of that id. A loop over v that
//      compares .id directly also verifies, and teaches nothing.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The impl and the functions below each have a SKELETON: the order in which those entries
//   are used.

use vstd::prelude::*;
use vstd::std_specs::cmp::{PartialEqSpec, PartialEqSpecImpl};

verus! {

// BEGIN SPEC
pub struct Key {
    pub id: u32,
    pub rev: u16,
}

impl PartialEqSpecImpl for Key {
    open spec fn obeys_eq_spec() -> bool {  // exec == on Key returns eq_spec
        true
    }

    open spec fn eq_spec(&self, other: &Key) -> bool {
        self.id == other.id
    }
}
// END SPEC

/* SKELETON · eq
  vstd gives PartialEq::eq the ensures `Self::obeys_eq_spec() ==> r == self.eq_spec(other)`.
  Key's SpecImpl above makes obeys_eq_spec() true, so eq must return exactly eq_spec: "the
  ids match". The impl restates no contract.                                                  R1
  1. Compare the field that eq_spec compares, and no other: two revisions of one record are exec ==.
  Checkpoints. Returning false (the stub), or also comparing rev: "postcondition not
  satisfied", pointing into vstd (std_specs/cmp.rs) and at eq's body "at the end of the
  function body", with the tree line `obeys_eq_spec() ==> %return == old(self).eq_spec(old(other))`.
  Deleting the impl: rustc E0277 "can't compare `Key` with `Key`" at the frozen SpecImpl.
*/
impl PartialEq for Key {
    fn eq(&self, other: &Key) -> bool {
        self.id == other.id
    }
}

/* SKELETON · find
  The body is checked for an unknown T. The only fact about T's exec == is eq's ensures:
  under T::obeys_eq_spec(), `v[i] == *x` returns v[i].eq_spec(x). Not x.eq_spec(&v[i]): for
  a generic T, eq_spec has no symmetry law, so write v[i] on the left.                        R2
  1. One loop over the positions, for i in 0..v.len(). In the body, test v[i] == *x and on
     true return Some(i): the test's result is all that exit needs.                         R2, R3
  2. Invariants. Inside the loop the `requires` is not known:
       T::obeys_eq_spec()        restated from `requires`; without it the test says nothing  W1
       no element before position i is eq_spec-equal to x (a forall over j < i)             R3
  3. After the loop return None: the second invariant at i = v.len() is the None clause.
  Checkpoints. Without the restated `requires`, or with the test written *x == v[i]:
  "postcondition not satisfied" on the Some clause "at this exit" (✘
  `old(v).view().index(i).eq_spec(old(x))`), and "invariant not satisfied at end of loop body"
  on the second invariant. Without the second invariant: "postcondition not satisfied" on the
  None clause, at the final None.
*/
// BEGIN SPEC
fn find<T: PartialEq>(v: &Vec<T>, x: &T) -> (r: Option<usize>)
    requires
        T::obeys_eq_spec(),
    ensures
        r matches Some(i) ==> i < v.len() && v[i as int].eq_spec(x),
        r is None ==> forall|i: int| 0 <= i < v.len() ==> !v[i].eq_spec(x),
// END SPEC
{
    for i in 0..v.len()
        invariant
            T::obeys_eq_spec(),  // WHY: without it, v[i] == *x is an unconstrained bool
            forall|j: int| 0 <= j < i ==> !v[j].eq_spec(x),
    {
        if v[i] == *x {  // WHY: *x == v[i] gives x.eq_spec(&v[i]); no symmetry law
            return Some(i);
        }
    }
    None
}

/* SKELETON · find_by_id
  1. Build a probe key with the wanted id. Its rev can be anything: 0 will do.
  2. Return find(v, &probe). Key's SpecImpl is known here, so find's ensures unfold by
     themselves: v[i].eq_spec(&probe) is v[i].id == probe.id, that is v[i].id == id.        R4, W2
  The key found is eq_spec-equal to the probe (so exec == to it), but need not be spec == to
  it: its rev may differ. The ensures ask only about .id, so nothing more is needed.          R4
  Checkpoints. Returning None (the stub): "postcondition not satisfied" on the None clause,
  ✘ `!(old(v).view().index(i).id == old(id))`.
*/
// BEGIN SPEC
fn find_by_id(v: &Vec<Key>, id: u32) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < v.len() && v[i as int].id == id,
        r is None ==> forall|i: int| 0 <= i < v.len() ==> v[i].id != id,
// END SPEC
{
    let probe = Key { id, rev: 0 };
    find(v, &probe)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. eq compares one field (R1). find is a front-to-back scan that returns at the first hit
    (R3), testing with exec == on T (R2). find_by_id is one call to find with a probe key (R4,
    W2's probe letter).
H2. find's loop restates T::obeys_eq_spec(), or v[i] == *x is a bool with no meaning (W1). Its
    other invariant says that no earlier element is eq_spec-equal to x: the negation of W1's
    "every earlier element is", in R3's Option shape. Keep v[i] on the left of == (R2).
H3. eq:          self.id == other.id
    find:        for i in 0..v.len()
                     invariant T::obeys_eq_spec(), forall|j: int| 0 <= j < i ==> !v[j].eq_spec(x),
                 { if v[i] == *x { return Some(i); } }
                 None
    find_by_id:  find(v, &Key { id, rev: 0 })
*/
