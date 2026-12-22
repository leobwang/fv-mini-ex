/* Guide for M104 (Reference-count ghost algebra).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is a step of that entry. Comment it out (Cmd+/) and save: the error
    that the step fixes appears. Most steps are the call that the entry teaches; a step on a
    `requires` line takes away a fact that the call needs. cheatsheet.md lists, for every step, the
    error you should see. R1 and R2 have no step, only probes.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/08_concurrency/M104_refcount_pcm_ghost_steps/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M104` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no RcC, no authority, no count).
Assumed: Verus basics (requires/ensures, &mut parameters with old/final, enums with match and `is`,
Option, spec fn, proof fn) and trait impls. Helpful, and explained again here: M097 (a Resource:
split, join, validate) and M098 (your own algebra: valid and op, alloc, update, validate_2).
*/
use vstd::prelude::*;
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::pcm::{PCM, Resource};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Van is a resource algebra for the load of one van, which has 10 places. A piece is a reservation:
// room for `small` boxes (1 place each) and `large` crates (2 places each). op adds up two
// reservations. valid: a piece takes at most 10 places. Every piece is judged by the same fixed
// limit, 10: no piece knows what the others hold.
pub struct Van {
    pub small: nat,
    pub large: nat,
}

pub open spec fn boxes(k: nat) -> Van {
    Van { small: k, large: 0 }
}

pub open spec fn crates(k: nat) -> Van {
    Van { small: 0, large: k }
}

impl ResourceAlgebra for Van {
    open spec fn valid(self) -> bool {
        self.small + 2 * self.large <= 10
    }

    open spec fn op(x: Self, y: Self) -> Self {
        Van { small: x.small + y.small, large: x.large + y.large }
    }

    proof fn associative(x: Self, y: Self, z: Self) {
    }

    proof fn commutative(x: Self, y: Self) {
    }

    proof fn valid_op(x: Self, y: Self) {
    }
}

impl PCM for Van {
    open spec fn unit() -> Self {
        boxes(0)
    }

    proof fn op_unit(self) {
    }

    proof fn unit_valid() {
    }
}

// A draft of valid that wants every place reserved. It is not used in an impl: as a valid, it
// breaks the law valid_op (see R1).
spec fn full(v: Van) -> bool {
    v.small + 2 * v.large == 10
}

// ==== Part R ==================================================================================

// R1 · the body of `valid` changes the GOAL LIST and the CONTEXT: the law valid_op ("if op(x, y) is
// valid, so is x") is a goal about it, and wherever a piece is validated (R5, R6) your valid is what
// becomes known. valid sees one piece, never the pieces that others hold. So it must still accept
// a piece after a part of it was split off to another holder; `full` does not.
proof fn r1_valid() {
    // ? assert(Van::op(boxes(3), crates(2)) == Van { small: 3, large: 2 });
    // ? assert(Van::op(boxes(6), crates(2)).valid());
    // ? assert(boxes(6).valid());
    // ? assert(Van::op(boxes(7), crates(2)).valid());
    // ? assert(full(Van::op(boxes(6), crates(2))));
    // ? assert(full(boxes(6)));
}

// R2 · `Resource::alloc(v)` then `.split(left, right)` change the CONTEXT: alloc (its requires,
// v.valid(), is a GOAL) gives a tracked piece holding v at a new loc, and split (its requires,
// value() == op(left, right), is a GOAL) turns it into two pieces at that same loc. Two pieces that
// belong together must start as one: two allocs give two locs, not known to be equal.
proof fn r2_new_van() -> (tracked out: (Resource<Van>, Resource<Van>))
    ensures
        out.0.loc() == out.1.loc(),
        out.0.value() == boxes(4),
        out.1.value() == crates(3),
{
    // ? let tracked b = Resource::alloc(boxes(4)); let tracked c = Resource::alloc(crates(3)); assert(b.loc() == c.loc());
    // ? let tracked bad = Resource::alloc(Van { small: 5, large: 3 });
    let tracked all = Resource::alloc(Van { small: 4, large: 3 });
    all.split(boxes(4), crates(3))
}

// R3 · `r.update(new)` changes the GOAL, then the CONTEXT: r is consumed, and a piece holding new
// is returned at the same loc. Its requires is frame_preserving_update(r.value(), new): every piece
// c that fits next to r.value() (op(r.value(), c) valid) still fits next to new. Here: new takes no
// more places than r did. split divides what a piece holds and changes nothing, so update first,
// to one piece that holds everything you want to hand out.
proof fn r3_crate_to_boxes(tracked r: Resource<Van>) -> (tracked out: (Resource<Van>, Resource<Van>))
    requires
        r.value() == crates(1),
    ensures
        out.0.loc() == r.loc() && out.1.loc() == r.loc(),
        out.0.value() == boxes(1),
        out.1.value() == boxes(1),
{
    let tracked r = r.update(boxes(2));  // ◀ R3
    r.split(boxes(1), boxes(1))
}

proof fn r3_alternatives(tracked r: Resource<Van>)
    requires
        r.value() == crates(1),
{
    // ? let tracked three = r.update(boxes(3));
    // ? let tracked one = r.update(boxes(1));
}

// R4 · `a.join(b)` changes the CONTEXT: both pieces are consumed, and one piece at that loc holds
// op(a.value(), b.value()). Its requires, equal locs, is a GOAL. Join comes before an update that
// neither piece allows alone: a crate needs two places, and a gives up only one.
proof fn r4_boxes_to_crate(tracked a: Resource<Van>, tracked b: Resource<Van>) -> (tracked out: Resource<Van>)
    requires
        a.loc() == b.loc(),  // ◀ R4
        a.value() == boxes(1),
        b.value() == boxes(1),
    ensures
        out.loc() == a.loc(),
        out.value() == crates(1),
{
    let tracked a = a.join(b);  // ◀ R4
    // ? assert(a.value() == boxes(2));
    a.update(crates(1))
}

// R5 · `r.validate()` changes the CONTEXT: r.value().valid() becomes known. A piece you hold is
// valid, so a joined piece says something about the two pieces together. r is only borrowed: it is
// still there afterwards.
proof fn r5_room_for_both(tracked a: Resource<Van>, tracked b: Resource<Van>, j: nat, k: nat)
    requires
        a.loc() == b.loc(),
        a.value() == boxes(j),
        b.value() == crates(k),
    ensures
        j + 2 * k <= 10,
{
    // ? a.validate(); b.validate(); assert(j + 2 * k <= 10);
    let tracked both = a.join(b);
    // ? assert(j + 2 * k <= 10);
    both.validate();  // ◀ R5
}

proof fn r5_too_late(tracked r: Resource<Van>, j: nat)
    requires
        r.value() == boxes(j),
{
    let tracked empty = r.update(boxes(0));
    // ? empty.validate(); assert(j <= 10);
}

// R6 · `a.validate_2(b)` (a a tracked &mut, b a tracked &) changes the CONTEXT: it adds
// op(a.value(), b.value()).valid() without consuming either piece, and a is unchanged. Its
// requires, equal locs, is a GOAL. If your valid rejects that op, the known fact is false.
proof fn r6_overloaded(tracked a: &mut Resource<Van>, tracked b: &Resource<Van>)
    requires
        old(a).loc() == b.loc(),  // ◀ R6
        old(a).value() == crates(4),
        b.value() == boxes(3),
    ensures
        false,
{
    a.validate_2(b);  // ◀ R6
}

// ==== Part W ==================================================================================

// W1 · R4 → R5 → R3 → R2: two holders give up one box each for a shared crate. Join, validate while
// everything is in one piece, update, then split the result for the two of them.
proof fn w1_trade(tracked a: Resource<Van>, tracked b: Resource<Van>, j: nat, k: nat) -> (tracked out: (
    Resource<Van>,
    Resource<Van>,
))
    requires
        a.loc() == b.loc(),
        a.value() == boxes(j + 1),
        b.value() == boxes(k + 1),
    ensures
        j + k <= 8,
        out.0.loc() == a.loc() && out.1.loc() == a.loc(),
        out.0.value() == boxes(j + k),
        out.1.value() == crates(1),
{
    let tracked r = a.join(b);
    r.validate();  // ◀ W1
    let tracked r = r.update(Van { small: j + k, large: 1 });  // ◀ W1
    r.split(boxes(j + k), crates(1))
}

} // verus!
