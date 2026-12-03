// E065 | Trait with laws | 2-3 min | trait, spec fn and proof fn members, impl, generic proof fn
// GOAL
//   The trait Monoid declares an operation op(a, b) on int, an element id(), and two laws as
//   proof fn members: id is an identity on both sides, and op is associative. Prove fold3 for
//   every type M that implements Monoid, from the laws alone. Then prove the laws in
//   impl Monoid for Mul, where op(a, b) is a * b and id() is 1.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma and the impl below each have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
trait Monoid {
    spec fn op(a: int, b: int) -> int;

    spec fn id() -> int;

    proof fn law_id(a: int)
        ensures
            Self::op(Self::id(), a) == a,
            Self::op(a, Self::id()) == a,
    ;

    proof fn law_assoc(a: int, b: int, c: int)
        ensures
            Self::op(Self::op(a, b), c) == Self::op(a, Self::op(b, c)),
    ;
}

struct Mul;
// END SPEC

/* SKELETON · fold3
  M is any type that implements Monoid: M::op and M::id have no known body here. The only
  facts about them are the laws, and a law is known only at the arguments you call it with.
  1. Remove the M::id() on the left: call law_id at the argument that M::id() is combined
     with (it is not a, b or c alone).                                                         R1
  2. What is left is associativity at (a, b, c): call law_assoc.                               R1
  Checkpoints. Without either call: "postcondition not satisfied" on the ensures of fold3.
*/
// BEGIN SPEC
proof fn fold3<M: Monoid>(a: int, b: int, c: int)
    ensures
        M::op(M::id(), M::op(M::op(a, b), c)) == M::op(a, M::op(b, c)),
// END SPEC
{
    M::law_id(M::op(M::op(a, b), c));
    M::law_assoc(a, b, c);
}

/* SKELETON · law_assoc
  1. Each proof fn in the impl has the trait's ensures as its goal, with Self::op meaning Mul's
     op (a * b) and Self::id meaning 1. The ensures are not repeated in the impl.             R2
  2. law_id needs nothing: 1 * a and a * 1 are multiplications by a literal, which Verus
     does by itself. Its body stays empty.
  3. law_assoc is (a * b) * c == a * (b * c): a product of variables, which Verus does not do
     by itself. One assert with nonlinear arithmetic proves it.                               R2
  Checkpoints. Without the step in law_assoc: "postcondition not satisfied", pointing at the
  law_assoc ensures in the trait.
*/
impl Monoid for Mul {
    // BEGIN SPEC
    spec fn op(a: int, b: int) -> int {
        a * b
    }

    spec fn id() -> int {
        1
    }
    // END SPEC

    proof fn law_id(a: int) {
    }

    proof fn law_assoc(a: int, b: int, c: int) {
        assert((a * b) * c == a * (b * c)) by (nonlinear_arith);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. fold3 cannot see Mul or any other impl: it must call the laws, like lemmas, as
    M::law_id(..) and M::law_assoc(..) (R1). The impl's proof fns prove the laws for Mul (R2).
H2. In fold3, M::id() is combined with M::op(M::op(a, b), c): law_id at that term removes it,
    and law_assoc(a, b, c) turns the rest into the right side (W1 combines two laws the same
    way). law_assoc for Mul is associativity of *, a nonlinear fact: assert it by
    (nonlinear_arith) (R2).
H3. fold3: M::law_id(M::op(M::op(a, b), c)); then the associativity law at (a, b, c).
    law_assoc: assert((a * b) * c == a * (b * c)) by (nonlinear_arith);
*/
