/* Guide for M104 (Reference-count ghost algebra).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/08_concurrency/M104_refcount_pcm_ghost_steps/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M104` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no RcC, no reference count).
Assumed: Verus basics (requires/ensures, &mut parameters with old/final, enums with match and `is`,
Option, spec fn, proof fn) and trait impls. Helpful, and explained again here: M097 (a Resource:
split, join, validate) and M098 (your own algebra: valid and op, alloc, update, validate_2).
*/
use vstd::prelude::*;
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::pcm::{PCM, Resource};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Bus is a resource algebra for one bus. The driver's piece knows how many people are aboard
// (people == Some(n)); at most one piece has that. A couple's ticket (pairs == 1) stands for two of
// those people. op adds the tickets of two pieces, and two drivers make Wreck, which cannot exist.
// valid: the tickets in a piece account for at most the people aboard (single travellers have no
// ticket, and other holders may have more tickets).
pub enum Bus {
    At { people: Option<nat>, pairs: nat },
    Wreck,
}

pub open spec fn driver(n: nat) -> Bus {
    Bus::At { people: Some(n), pairs: 0 }
}

pub open spec fn couple(k: nat) -> Bus {
    Bus::At { people: None, pairs: k }
}

impl ResourceAlgebra for Bus {
    open spec fn valid(self) -> bool {
        match self {
            Bus::Wreck => false,
            Bus::At { people, pairs } => people is Some ==> 2 * pairs <= people->0,
        }
    }

    open spec fn op(x: Self, y: Self) -> Self {
        match (x, y) {
            (Bus::At { people: None, pairs: j }, Bus::At { people: p, pairs: k }) => Bus::At { people: p, pairs: j + k },
            (Bus::At { people: p, pairs: j }, Bus::At { people: None, pairs: k }) => Bus::At { people: p, pairs: j + k },
            _ => Bus::Wreck,
        }
    }

    proof fn associative(x: Self, y: Self, z: Self) {
    }

    proof fn commutative(x: Self, y: Self) {
    }

    proof fn valid_op(x: Self, y: Self) {
    }
}

impl PCM for Bus {
    open spec fn unit() -> Self {
        couple(0)
    }

    proof fn op_unit(self) {
    }

    proof fn unit_valid() {
    }
}

// A draft of valid that asks for an exact match: everybody aboard is on a ticket. It is not used in
// an impl: as a valid, it breaks the law valid_op (see the cheatsheet).
spec fn exact(b: Bus) -> bool {
    match b {
        Bus::Wreck => false,
        Bus::At { people, pairs } => people is Some ==> 2 * pairs == people->0,
    }
}

// ==== Part R ==================================================================================

// R1 · the body of `valid` changes the GOAL LIST and the CONTEXT: the law valid_op ("if op(x, y) is
// valid, so is x") is a goal about it, and wherever a piece is validated (R5, R6) your valid is what
// becomes known. A valid piece must stay valid when part of it is split off to another holder.
// So a bound "at most" passes the law, and "exactly" does not. Alone, a piece without the driver
// can be refused nothing: it does not know the count.
proof fn r1_valid() {
    // ? assert(Bus::op(driver(5), couple(2)) == Bus::At { people: Some(5), pairs: 2 });
    // ? assert(Bus::op(driver(5), couple(2)).valid());
    // ? assert(Bus::op(driver(5), couple(3)).valid());
    // ? assert(couple(100).valid());
    // ? assert(Bus::op(driver(5), driver(5)).valid());
    // ? assert(exact(Bus::op(driver(4), couple(2))));
    // ? assert(exact(driver(4)));
}

// R2 · `Resource::alloc(v)` then `.split(left, right)` change the CONTEXT: alloc (its requires,
// v.valid(), is a GOAL) gives a tracked piece holding v at a new loc, and split (its requires,
// value() == op(left, right), is a GOAL) turns it into two pieces at that same loc. Two pieces that
// belong together must start as one: two allocs give two locs, not known to be equal.
proof fn r2_first_couple() -> (tracked out: (Resource<Bus>, Resource<Bus>))
    ensures
        out.0.loc() == out.1.loc(),
        out.0.value() == driver(2),
        out.1.value() == couple(1),
{
    // ? let tracked d = Resource::alloc(driver(2)); let tracked c = Resource::alloc(couple(1)); assert(d.loc() == c.loc());
    // ? let tracked bad = Resource::alloc(Bus::At { people: Some(1), pairs: 1 });
    let tracked both = Resource::alloc(Bus::At { people: Some(2), pairs: 1 });
    both.split(driver(2), couple(1))
}

// R3 · `d.update(new)` changes the GOAL, then the CONTEXT: d is consumed, and a piece holding new
// is returned at the same loc. Its requires is frame_preserving_update(d.value(), new): every piece
// c that fits next to d.value() (op(d.value(), c) valid) still fits next to new. This is how a new
// ticket is made: raise the count and add the ticket in ONE update, then split the ticket off.
proof fn r3_board(tracked d: Resource<Bus>, n: nat) -> (tracked out: (Resource<Bus>, Resource<Bus>))
    requires
        d.value() == driver(n),  // ◀ R3
    ensures
        out.0.loc() == d.loc() && out.1.loc() == d.loc(),
        out.0.value() == driver(n + 2),
        out.1.value() == couple(1),
{
    let tracked both = d.update(Bus::At { people: Some(n + 2), pairs: 1 });
    both.split(driver(n + 2), couple(1))
}

proof fn r3_alternatives(tracked d: Resource<Bus>, n: nat)
    requires
        d.value() == driver(n),
{
    // ? let tracked (d2, c) = d.split(driver(n + 2), couple(1));
    // ? let tracked both = d.update(Bus::At { people: Some(n), pairs: 1 });
    // ? let tracked d2 = d.update(driver(n + 2));
}

// R4 · `a.join(b)` changes the CONTEXT: both pieces are consumed, and one piece at that loc holds
// op(a.value(), b.value()). Its requires, equal locs, is a GOAL. Join comes before an update that
// lowers the count: next to the driver's piece alone someone may hold a ticket for the two people
// who leave, so lowering it is not frame-preserving. With that ticket inside the piece it is.
proof fn r4_alight(tracked d: Resource<Bus>, tracked c: Resource<Bus>, n: nat) -> (tracked out: Resource<Bus>)
    requires
        d.loc() == c.loc(),  // ◀ R4
        d.value() == driver(n),
        c.value() == couple(1),  // ◀ R4
    ensures
        out.loc() == d.loc(),
        out.value() == driver((n - 2) as nat),
{
    let tracked both = d.join(c);
    // ? assert(both.value() == Bus::At { people: Some(n), pairs: 1 });
    both.update(driver((n - 2) as nat))
}

proof fn r4_driver_alone(tracked d: Resource<Bus>, n: nat)
    requires
        d.value() == driver(n),
        n >= 2,
{
    // ? let tracked d2 = d.update(driver((n - 2) as nat));
}

// R5 · `r.validate()` changes the CONTEXT: r.value().valid() becomes known. A piece you hold is
// valid, so a joined piece says something about the two pieces together. r is only borrowed: it is
// still there afterwards.
proof fn r5_two_aboard(tracked d: Resource<Bus>, tracked c: Resource<Bus>, n: nat)
    requires
        d.loc() == c.loc(),
        d.value() == driver(n),
        c.value() == couple(1),
    ensures
        n >= 2,
{
    // ? d.validate(); c.validate(); assert(n >= 2);
    let tracked both = d.join(c);
    // ? assert(n >= 2);
    both.validate();  // ◀ R5
}

proof fn r5_too_late(tracked d: Resource<Bus>, tracked c: Resource<Bus>, n: nat)
    requires
        d.loc() == c.loc(),
        d.value() == driver(n),
        c.value() == couple(1),
{
    let tracked both = d.join(c);
    let tracked d2 = both.update(driver((n - 2) as nat));
    // ? d2.validate(); assert(n >= 2);
}

// R6 · `a.validate_2(b)` (a a tracked &mut, b a tracked &) changes the CONTEXT: it adds
// op(a.value(), b.value()).valid() without consuming either piece, and a is unchanged. Its
// requires, equal locs, is a GOAL. If your valid rejects that op, the known fact is false.
proof fn r6_too_few_people(tracked d: &mut Resource<Bus>, tracked c: &Resource<Bus>)
    requires
        old(d).loc() == c.loc(),  // ◀ R6
        old(d).value() == driver(3),
        c.value() == couple(2),
    ensures
        false,
{
    d.validate_2(c);  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R4 + R5 twice over: two couples leave together. Join both tickets, validate while the count
// and the tickets are in one piece, then update to the lowered count.
proof fn w1_two_couples_leave(
    tracked d: Resource<Bus>,
    tracked c1: Resource<Bus>,
    tracked c2: Resource<Bus>,
    n: nat,
) -> (tracked out: Resource<Bus>)
    requires
        d.loc() == c1.loc(),
        d.loc() == c2.loc(),
        d.value() == driver(n),
        c1.value() == couple(1),
        c2.value() == couple(1),
    ensures
        n >= 4,
        out.loc() == d.loc(),
        out.value() == driver((n - 4) as nat),
{
    let tracked one = d.join(c1);
    let tracked all = one.join(c2);
    all.validate();  // ◀ W1
    all.update(driver((n - 4) as nat))
}

} // verus!
