// M097 | Semaphore permits as a resource algebra | 10-15 min | vstd::resource::pcm Resource and PCM, algebra::ResourceAlgebra, Resource split/join/validate/extract, Loc, ensures false
// GOAL
//   A counting semaphore with 3 permits, sequential model. Tix is a resource algebra (RA): a
//   carrier type with an operation op (here the counts n add up), a validity predicate valid
//   (n <= 3) and a unit (n == 0); its laws are given, already proved. A Resource<Tix> is a
//   tracked (proof-only, uncopyable) piece of ghost state at a location loc(), with a value(): a
//   piece can be split into two at the same loc whose values op back to it, two pieces at one loc
//   can be joined, and the pieces at a loc always op to a valid value. No vstd function makes a
//   piece with n > 0 at an existing loc from nothing: Resource::create_unit(loc) makes only the
//   unit (n == 0), update needs a frame-preserving change (none raises n here), and
//   Resource::alloc's piece is at a loc nothing is known about. A Pool pairs the exec count
//   `avail` with the Resource holding the permits not handed out; wf() says the two agree.
//   new_pool (given) starts with 3.
//   Implement acquire (hand out a piece with n == 1, or None when avail is 0) and release (take
//   one back with no run-time check: avail + 1 must not overflow, and avail stays <= 3), and
//   prove no_fourth: four one-permit pieces at one loc cannot all exist. A dropped permit is
//   lost (tracked values may be dropped), but more than 3 can never be out at once.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::pcm::{PCM, Resource};

verus! {

// BEGIN SPEC
pub struct Tix {
    pub n: nat,
}

impl ResourceAlgebra for Tix {
    open spec fn valid(self) -> bool { self.n <= 3 }

    open spec fn op(a: Self, b: Self) -> Self { Tix { n: a.n + b.n } }

    proof fn associative(a: Self, b: Self, c: Self) {
    }

    proof fn commutative(a: Self, b: Self) {
    }

    proof fn valid_op(a: Self, b: Self) {
    }
}

impl PCM for Tix {
    open spec fn unit() -> Self { Tix { n: 0 } }

    proof fn op_unit(self) {
    }

    proof fn unit_valid() {
    }
}

struct Pool {
    avail: u64,
    permits: Tracked<Resource<Tix>>,
}

impl Pool {
    spec fn wf(&self) -> bool {
        self.permits@.value().n == self.avail
    }

    spec fn loc(&self) -> Loc {
        self.permits@.loc()
    }
}

fn new_pool() -> (pool: Pool)
    ensures
        pool.wf(),
        pool.avail == 3,
{
    Pool { avail: 3, permits: Tracked(Resource::alloc(Tix { n: 3 })) }
}
// END SPEC

/* SKELETON · acquire
  Outside vstd, value() and loc() of a Resource are only names: what you know about them comes
  from the ensures of its proof fns (split, join, validate, extract). The pool's Resource sits in
  the Tracked field pool.permits, behind &mut. split and join take a Resource by value, so it
  must first be moved out of the field (extract), and a Resource put back before the return.
  1. If avail is 0, return None: there is nothing to split off.
  2. Move the pool's Resource out of its field with extract, in a `let tracked` (R2).           R2
  3. Split it into the pool's new share (n == avail - 1) and one permit (n == 1). The split's
     requires, value() == Tix::op(left, right), is a goal; step 1 is what makes it true (R1).   R1
  4. Put the pool's share back into the field with an assignment, and subtract 1 from avail:
     wf() holds again (R2).                                                                     R2
  5. Return the permit, wrapped: Some(Tracked(..)).
  Checkpoints (measured on the solution). Without step 1: "precondition not satisfied" on the
  split (nothing says avail >= 1), plus "possible arithmetic underflow/overflow" on
  `pool.avail - 1`. Without the assignment in step 4: "postcondition not satisfied" on
  `final(pool).wf()` and on `final(pool).loc() == old(pool).loc()` (extract leaves the field
  unspecified). Without `pool.avail = pool.avail - 1;`: "postcondition not satisfied" on
  `final(pool).wf()` and on the `match r` clause. With `pool.permits@.extract()`: no
  verification, "cannot take mutable borrow of ghost-mode place" (`@` is a spec copy). With
  `let Tracked(all) = pool.permits;`: E0507 "cannot move out of `pool.permits` which is behind a
  mutable reference"; its help line ("consider borrowing here": `&pool.permits`) is E0507 again,
  "cannot move out of a shared reference". With `pool.permits.borrow_mut().split(..)`: E0507
  "cannot move out of a mutable reference" (split takes the Resource by value: extract first).
*/
// BEGIN SPEC
fn acquire(pool: &mut Pool) -> (r: Option<Tracked<Resource<Tix>>>)
    requires
        old(pool).wf(),
    ensures
        final(pool).wf(),
        final(pool).loc() == old(pool).loc(),
        match r {
            Some(t) => old(pool).avail > 0 && final(pool).avail == old(pool).avail - 1
                && t@.value().n == 1 && t@.loc() == old(pool).loc(),
            None => old(pool).avail == 0 && final(pool).avail == 0,
        },
// END SPEC
{
    if pool.avail == 0 {
        return None;
    }
    let tracked all = pool.permits.borrow_mut().extract();
    let tracked (rest, one) = all.split(Tix { n: (pool.avail - 1) as nat }, Tix { n: 1 });
    pool.permits = Tracked(rest);
    pool.avail = pool.avail - 1;
    Some(Tracked(one))
}

/* SKELETON · release
  The permit p comes back. p.loc() == pool.loc() and p.value().n == 1 are all you know about it.
  There is no run-time bound check: avail + 1 <= 3 holds because the pool's share and p together
  are a valid Tix, and only a join followed by validate tells the verifier so.
  1. Move the pool's Resource out of its field (extract) and join p into it: the join's
     requires is the equal loc (R3). The joined value has n == avail + 1.                  R2 → R3
  2. validate the joined Resource: its value is valid, so avail + 1 <= 3 (R4).                  R4
  3. Put the joined Resource back into the field and add 1 to avail.                            R2
  Checkpoints (measured on the solution). Without the validate: "possible arithmetic
  underflow/overflow" on `pool.avail + 1` and "postcondition not satisfied" on
  `final(pool).avail <= 3`. Validating the pool's Resource before the join instead
  (`pool.permits.borrow().validate()`): only the postcondition `final(pool).avail <= 3` fails,
  since that gives avail <= 3, not avail + 1 <= 3. With `back.validate();` outside `proof { }`:
  no verification, "cannot call function `…::validate` with mode proof". Without the join (p
  dropped, the extracted Resource put back, `proof { all.validate(); }` in place of the
  validate): "postcondition not satisfied" on `final(pool).wf()` and on
  `final(pool).avail <= 3`; with that validate deleted too, also "possible arithmetic
  underflow/overflow" on `pool.avail + 1`. With `pool.permits.borrow_mut().join(p)`:
  E0507 "cannot move out of a mutable reference" (join takes the Resource by value).
*/
// BEGIN SPEC
fn release(pool: &mut Pool, Tracked(p): Tracked<Resource<Tix>>)
    requires
        old(pool).wf(),
        p.loc() == old(pool).loc(),
        p.value().n == 1,
    ensures
        final(pool).wf(),
        final(pool).loc() == old(pool).loc(),
        final(pool).avail == old(pool).avail + 1,
        final(pool).avail <= 3,
// END SPEC
{
    let tracked all = pool.permits.borrow_mut().extract();
    let tracked back = all.join(p);
    // WHY: only the joined piece's validity gives avail + 1 <= 3 (the pool's alone gives avail <= 3).
    proof { back.validate(); }
    pool.permits = Tracked(back);
    pool.avail = pool.avail + 1;
}

/* SKELETON · no_fourth
  The postcondition is `false`: the proof must show that the requires cannot all hold, by
  deriving something impossible from them.
  1. Join the four pieces one after another, each a `let tracked` (R3): one piece with n == 4
     at their common loc.                                                                       R3
  2. validate it (R4): valid() says n <= 3, which contradicts n == 4.                           R4
  Checkpoints (measured on the solution). The empty body: "postcondition not satisfied" on
  `false`. Without the validate: the same. Joining only three of the pieces before validating:
  the same (n == 3 is valid).
*/
// BEGIN SPEC
proof fn no_fourth(
    tracked p1: Resource<Tix>,
    tracked p2: Resource<Tix>,
    tracked p3: Resource<Tix>,
    tracked p4: Resource<Tix>,
)
    requires
        p1.loc() == p2.loc(),
        p1.loc() == p3.loc(),
        p1.loc() == p4.loc(),
        p1.value().n == 1,
        p2.value().n == 1,
        p3.value().n == 1,
        p4.value().n == 1,
    ensures
        false,
// END SPEC
{
    let tracked a = p1.join(p2);
    let tracked b = a.join(p3);
    let tracked c = b.join(p4);
    c.validate();
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Permits move between the pool's Resource and their holders, and never appear: acquire
    splits one off the pool's piece (R1), release joins it back (R3), and validate (R4) turns
    "the pieces together are valid" into the bound you need, in release and in no_fourth.
H2. Both exec fns go out and back through the field: extract into a `let tracked`, work on the
    owned Resource, assign it back (R2), as W1 (split) and W2 (join, validate) do on a Table.
    acquire guards avail == 0 first. no_fourth: three joins, then validate.
H3. acquire: let tracked all = pool.permits.borrow_mut().extract();
             let tracked (rest, one) = all.split(Tix { n: (pool.avail - 1) as nat }, Tix { n: 1 });
             pool.permits = Tracked(rest);
    release: let tracked all = pool.permits.borrow_mut().extract();
             let tracked back = all.join(p);
             proof { back.validate(); }
    no_fourth: let tracked a = p1.join(p2); ... c.validate();
*/
