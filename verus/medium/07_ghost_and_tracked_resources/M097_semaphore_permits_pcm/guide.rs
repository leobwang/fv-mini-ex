/* Guide for M097 (Semaphore permits as a resource algebra).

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
  - From a terminal: `tools/check-file verus/medium/07_ghost_and_tracked_resources/M097_semaphore_permits_pcm/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M097` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Tix, no Pool).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, structs, u32/u64,
spec fn, proof fn, proof { } blocks), M087 (tracked values, `let tracked`, `.borrow_mut()` on a
Tracked field, an exec number that follows a tracked amount) and M095 (a Loc as the id that ties
a ghost token to its owner).
*/
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::pcm::{PCM, Resource};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Seats is a resource algebra for a table for four: a piece Seats { s } stands for s seats, op
// adds the seats of two pieces, a value is valid when it has at most 4 seats, and the unit has
// none. The laws prove with empty bodies.
pub struct Seats {
    pub s: nat,
}

impl ResourceAlgebra for Seats {
    open spec fn valid(self) -> bool {
        self.s <= 4
    }

    open spec fn op(x: Self, y: Self) -> Self {
        Seats { s: x.s + y.s }
    }

    proof fn associative(x: Self, y: Self, z: Self) {
    }

    proof fn commutative(x: Self, y: Self) {
    }

    proof fn valid_op(x: Self, y: Self) {
    }
}

impl PCM for Seats {
    open spec fn unit() -> Self {
        Seats { s: 0 }
    }

    proof fn op_unit(self) {
    }

    proof fn unit_valid() {
    }
}

// A Table is an exec struct: `free` is a run-time count of free seats, `seats` the Resource that
// holds them. ok() says the count tells the truth; at() is the Loc all its seats live at.
struct Table {
    free: u32,
    seats: Tracked<Resource<Seats>>,
}

impl Table {
    spec fn ok(&self) -> bool {
        self.seats@.value().s == self.free
    }

    spec fn at(&self) -> Loc {
        self.seats@.loc()
    }
}

// ==== Part R ==================================================================================

// R1 · `r.split(a, b)` on a Resource r held by value changes the CONTEXT: r is gone, and there
// are two Resources at r's loc with values a and b. Its requires, r.value() == op(a, b), is a
// GOAL at the call: what is known about r must make it true. Here the requires of r1_split does.
proof fn r1_split(tracked r: Resource<Seats>) -> (tracked out: (Resource<Seats>, Resource<Seats>))
    requires
        r.value().s >= 1,  // ◀ R1
    ensures
        out.0.value().s + 1 == r.value().s,
        out.1.value().s == 1,
        out.0.loc() == r.loc(),
        out.1.loc() == r.loc(),
{
    // ? assert(Seats::op(Seats { s: 2 }, Seats { s: 1 }) == Seats { s: 3 });
    // ? assert(r.value() == Seats::op(Seats { s: (r.value().s - 1) as nat }, Seats { s: 1 }));
    r.split(Seats { s: (r.value().s - 1) as nat }, Seats { s: 1 })
}

// R2 · `t.seats.borrow_mut().extract()` (in a `let tracked`) changes the CONTEXT: the Resource
// moves out of the Tracked field into a variable you own, with the same value and loc, so it
// can be split or joined by value. The field is left holding a Resource about which nothing is
// known; `t.seats = Tracked(x);` puts one back, and afterwards t.seats@ is x.
fn r2_out_and_back(t: &mut Table)
    requires
        old(t).ok(),
    ensures
        final(t).ok(),
        final(t).at() == old(t).at(),
        final(t).free == old(t).free,
{
    let tracked all = t.seats.borrow_mut().extract();
    // ? assert(all.value().s == t.free);
    // ? assert(t.ok());
    t.seats = Tracked(all);  // ◀ R2
}

// R3 · `a.join(b)` on two Resources held by value changes the CONTEXT: both are gone, and one
// Resource at a's loc has value op(a.value(), b.value()). Its requires, a.loc() == b.loc(), is a
// GOAL at the call: pieces of different Resources never join.
proof fn r3_join(tracked a: Resource<Seats>, tracked b: Resource<Seats>) -> (tracked c: Resource<Seats>)
    requires
        a.loc() == b.loc(),  // ◀ R3
    ensures
        c.value().s == a.value().s + b.value().s,
        c.loc() == a.loc(),
{
    let tracked c = a.join(b);
    // ? assert(c.value().s <= 4);
    c
}

// R4 · `r.validate()` changes the CONTEXT: r.value().valid() becomes known (here s <= 4). Any
// Resource you hold is valid, and since joining needs one loc, so is every set of pieces at one
// loc, joined. That is the only way to learn a bound: it does not follow from ok() or from loc().
// It takes r by reference, so r is still there afterwards.
fn r4_one_more(t: &Table) -> (n: u32)
    requires
        t.ok(),
    ensures
        n == t.free + 1,
{
    // ? assert(t.free <= 4);
    proof { t.seats.borrow().validate(); }  // ◀ R4
    t.free + 1
}

proof fn r4_together(tracked a: Resource<Seats>, tracked b: Resource<Seats>)
    requires
        a.loc() == b.loc(),
    ensures
        a.value().s + b.value().s <= 4,
{
    let tracked c = a.join(b);
    c.validate();  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R2 + R1: seat a party of two. The table's Resource goes out of its field (R2), two seats
// are split off (R1), the rest goes back (R2), and `free` follows.
fn w1_seat_pair(t: &mut Table) -> (pair: Tracked<Resource<Seats>>)
    requires
        old(t).ok(),
        old(t).free >= 2,
    ensures
        final(t).ok(),
        final(t).at() == old(t).at(),
        final(t).free == old(t).free - 2,
        pair@.value().s == 2,
        pair@.loc() == old(t).at(),
{
    let tracked all = t.seats.borrow_mut().extract();
    let tracked (rest, two) = all.split(Seats { s: (t.free - 2) as nat }, Seats { s: 2 });
    t.seats = Tracked(rest);  // ◀ W1
    t.free = t.free - 2;  // ◀ W1
    Tracked(two)
}

// W2 · R2 + R3 + R4: a party of two leaves. Their seats join the table's Resource (R2, R3);
// validate bounds the joined count (R4), so `free + 2` needs no run-time check.
fn w2_pair_leaves(t: &mut Table, Tracked(pair): Tracked<Resource<Seats>>)
    requires
        old(t).ok(),
        pair.loc() == old(t).at(),
        pair.value().s == 2,
    ensures
        final(t).ok(),
        final(t).at() == old(t).at(),
        final(t).free == old(t).free + 2,
{
    let tracked all = t.seats.borrow_mut().extract();
    let tracked back = all.join(pair);
    proof { back.validate(); }  // ◀ W2
    t.seats = Tracked(back);
    t.free = t.free + 2;
}

} // verus!
