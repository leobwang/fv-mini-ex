// M098 | Design a write-once register algebra | 10-15 min | impl ResourceAlgebra and PCM, closed spec fn valid/op/unit, RA laws, Resource alloc/update/split/validate/validate_2, frame-preserving update, duplicable elements
// GOAL
//   A write-once register (a OnceCell, a config value fixed at boot) as ghost state. Its pieces
//   are the values of the frozen enum Once: Unit (holds nothing), Pending (the one right to
//   write), Written(v) (a receipt: the value is v) and Invalid. You design the resource algebra
//   (RA) on Once: valid(x) says which pieces can exist, op(a, b) is what two holders have
//   together, and unit() is the piece that changes nothing (op(x, unit()) == x). Verus checks the
//   laws: op associative and commutative, valid_op (a valid op(a, b) has a valid a), unit()
//   valid. Write the bodies of valid, op and unit; the law proofs may stay empty.
//   A Resource<Once> is a tracked piece at a location loc(). vstd can alloc a valid value at a
//   new loc, update it by a frame-preserving update (every piece c with op(old, c) valid also has
//   op(new, c) valid), split it into left and right when it is op(left, right), and validate_2
//   two pieces at one loc (their op is valid); validate (from M097) says one piece is valid.
//   Prove the six frozen clients with them: they hold only for a design that means "written
//   once, then the same value everywhere", with Unit as the unit and Invalid as the one piece
//   nobody can hold.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The algebra and each proof fn below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::resource::pcm::{PCM, Resource};
use vstd::resource::algebra::ResourceAlgebra;

verus! {

// BEGIN SPEC
enum Once {
    Unit,
    Pending,
    Written(u64),
    Invalid,
}
// END SPEC

/* SKELETON · the algebra (impl ResourceAlgebra for Once, impl PCM for Once)
  Once is private, so op and unit must be `closed` (an `open` one may not name its variants);
  valid may be either, `closed` keeps the three uniform. Inside this file a closed body is
  still known. The law proofs stay empty: Verus proves them
  from op's body, provided op is a `match (a, b)` whose first two arms return the other piece
  when one side is Unit (R1). Each frozen client below fixes part of the table.
  1. valid: which pieces can exist. Invalid is the one that cannot: op returns it for two
     pieces no two holders may have together.                                               R1
  2. op, a `match (a, b)`: the two Unit arms first, then the other pairs. For each pair ask
     "can two holders have these at once?" (a valid result) or not (Invalid). The clients
     answer it: dup and agree for two receipts, no_double_write and write for Pending.       R1
  3. unit: the piece that changes nothing.                                                  R1
  Checkpoints (measured on the solution). Without the `(x, Unit)` arm: "postcondition not
  satisfied" at the end of associative, commutative and op_unit. The clause it names is the
  law's ensures in vstd's algebra.rs / pcm.rs, and the ✔/✘ tree spells it out, e.g.
  `op(old(self), unit()) == old(self)` with ✘ on `old(self) is Invalid`. With
  Written(x)·Written(y) = Written(x) for every y: "postcondition not satisfied" at the end of
  commutative, and on `x == y` in agree. With the larger of x and y instead: only agree fails.
  With valid always true: "postcondition not satisfied" on `x == y` in agree, on `false` in
  no_double_write and on `false` in invalid_never_held. With Pending·Pending = Pending:
  "precondition not satisfied" at the update in write (the tree prints the clause as
  `frame_preserving_update(r.value(), tmp%)`). With `open spec fn op` (or `unit`): no
  verification, "disallowed: pattern constructor for a non-visible datatype" ("constructor").
*/
impl ResourceAlgebra for Once {
    closed spec fn valid(self) -> bool {
        !(self is Invalid)
    }

    closed spec fn op(a: Self, b: Self) -> Self {
        match (a, b) {
            (Once::Unit, x) => x,
            (x, Once::Unit) => x,
            (Once::Written(x), Once::Written(y)) => if x == y { Once::Written(x) } else { Once::Invalid },
            _ => Once::Invalid,
        }
    }

    proof fn associative(a: Self, b: Self, c: Self) {
    }

    proof fn commutative(a: Self, b: Self) {
    }

    proof fn valid_op(a: Self, b: Self) {
    }
}

impl PCM for Once {
    closed spec fn unit() -> Self {
        Once::Unit
    }

    proof fn op_unit(self) {
    }

    proof fn unit_valid() {
    }
}

/* SKELETON · new_register
  1. Return a fresh resource holding Pending: Resource::alloc, whose requires is that the value
     is valid under your valid (R2).                                                          R2
  Checkpoints. The stub's `Resource::alloc(Once::Unit)`: "postcondition not satisfied" on
  `r.value() == Once::Pending`. With a valid that rejects Pending: "precondition not
  satisfied" at the alloc call (the tree prints the clause as `tmp%.valid()`).
*/
// BEGIN SPEC
proof fn new_register() -> (tracked r: Resource<Once>)
    ensures
        r.value() == Once::Pending,
// END SPEC
{
    Resource::alloc(Once::Pending)
}

/* SKELETON · write
  r is owned here (by value), so it can be updated and returned.
  1. Update r to Written(v) (R3). update's requires is frame_preserving_update(Pending,
     Written(v)): every piece c that some other holder may have next to Pending must also fit
     next to Written(v). With your table the verifier checks that from op's body alone.      R3
  Checkpoints. The stub's `r`: "postcondition not satisfied" on `out.value() == Once::Written(v)`.
  With `Resource::alloc(Once::Written(v))`: "postcondition not satisfied" on
  `out.loc() == r.loc()` (alloc picks a new loc). If op(Pending, Pending) is valid in your
  table: "precondition not satisfied" at the update.
*/
// BEGIN SPEC
proof fn write(tracked r: Resource<Once>, v: u64) -> (tracked out: Resource<Once>)
    requires
        r.value() == Once::Pending,
    ensures
        out.loc() == r.loc(),
        out.value() == Once::Written(v),
// END SPEC
{
    r.update(Once::Written(v))
}

/* SKELETON · dup
  1. Split r into two receipts for v (R4). split's requires is r.value() == op(left, right),
     which your op gives for left == right == Written(v): a receipt is duplicable.           R4
  Checkpoints. The stub's `(r, Resource::alloc(Once::Unit))`: "postcondition not satisfied" on
  `out.1.loc() == r.loc()` and `out.1.value() == Once::Written(v)`. If op(Written(v), Written(v))
  is not Written(v): "precondition not satisfied" at the split.
*/
// BEGIN SPEC
proof fn dup(tracked r: Resource<Once>, v: u64) -> (tracked out: (Resource<Once>, Resource<Once>))
    requires
        r.value() == Once::Written(v),
    ensures
        out.0.loc() == r.loc(),
        out.1.loc() == r.loc(),
        out.0.value() == Once::Written(v),
        out.1.value() == Once::Written(v),
// END SPEC
{
    r.split(Once::Written(v), Once::Written(v))
}

/* SKELETON · agree
  a is a tracked &mut and b a tracked &: neither may be consumed.
  1. Validate the two pieces together (R5): afterwards op(a.value(), b.value()) is known valid,
     and a is unchanged. Your op makes two receipts with different values Invalid.           R5
  Checkpoints. The stub's empty body: "postcondition not satisfied" on `x == y`. With
  `b.validate_2(a)`: no verification, E0596 "cannot borrow `*b` as mutable, as it is behind a
  `&` reference": validate_2 is called on the `&mut` piece.
*/
// BEGIN SPEC
proof fn agree(tracked a: &mut Resource<Once>, tracked b: &Resource<Once>, x: u64, y: u64)
    requires
        old(a).loc() == b.loc(),
        old(a).value() == Once::Written(x),
        b.value() == Once::Written(y),
    ensures
        *final(a) == *old(a),
        x == y,
// END SPEC
{
    a.validate_2(b);
}

/* SKELETON · no_double_write
  1. As in agree (R5). Your op makes Pending next to a receipt Invalid, so the known fact
     "op(a.value(), b.value()) is valid" is false, and so is the goal.                       R5
  Checkpoints. The stub's empty body: "postcondition not satisfied" on `false`.
*/
// BEGIN SPEC
proof fn no_double_write(tracked a: &mut Resource<Once>, tracked b: &Resource<Once>, v: u64)
    requires
        old(a).loc() == b.loc(),
        old(a).value() == Once::Pending,
        b.value() == Once::Written(v),
    ensures
        false,
// END SPEC
{
    a.validate_2(b);
}

/* SKELETON · invalid_never_held
  r is a tracked &: it is only looked at.
  1. Learn that r's value is valid, as in M097 (`r.validate()`, its R4). Your valid rejects
     Invalid, so the known fact is false, and so is the goal.                           M097 R4
  Checkpoints. The stub's empty body: "postcondition not satisfied" on `false`. With the roles
  of Unit and Invalid swapped (unit() == Invalid, valid rejecting Unit, op returning Unit for
  clashes): every other client and law verifies; this one fails on `false`.
*/
// BEGIN SPEC
proof fn invalid_never_held(tracked r: &Resource<Once>)
    requires
        r.value() == Once::Invalid,
    ensures
        false,
// END SPEC
{
    r.validate();
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Read each client as a row of op's table: dup needs Written(v)·Written(v) = Written(v), agree
    needs Written(x)·Written(y) invalid for x != y, no_double_write needs Pending·Written(v)
    invalid, write needs Pending·c valid only for c = Unit, and invalid_never_held needs
    Invalid not valid. Then each body is one vstd call.
H2. valid: not Invalid. op: `match (a, b)` with (Unit, x) => x and (x, Unit) => x first (R1),
    then the receipt pair, then `_ => Once::Invalid`. Clients: alloc (R2), update (R3),
    split (R4), validate_2 (R5), validate (M097).
H3. (Once::Written(x), Once::Written(y)) => if x == y { Once::Written(x) } else { Once::Invalid },
    new_register: Resource::alloc(Once::Pending)     write: r.update(Once::Written(v))
    dup: r.split(Once::Written(v), Once::Written(v))   agree, no_double_write: a.validate_2(b);
    invalid_never_held: r.validate();
*/
