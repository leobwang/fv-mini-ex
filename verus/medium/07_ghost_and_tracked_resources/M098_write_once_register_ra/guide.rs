/* Guide for M098 (Design a write-once register algebra).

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
  - From a terminal: `tools/check-file verus/medium/07_ghost_and_tracked_resources/M098_write_once_register_ra/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M098` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Once, no register).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, enums and match,
`is`, spec fn, proof fn), trait impls, M086 (tracked parameters and results, `let tracked`) and
M097 (Resource<P> over a given algebra: split, join, validate; pieces at one Loc).
*/
use vstd::prelude::*;
use vstd::resource::pcm::{PCM, Resource};
use vstd::resource::algebra::ResourceAlgebra;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Two small resource algebras, each a carrier enum with valid, op and unit.
//
// Score: the best score on one arcade machine. Anyone may hold a slip that says "the best is at
// least n"; two slips together say the larger n. NoScore is the blank slip (the unit). Any two
// slips may be held at once, so every piece is valid.
enum Score {
    NoScore,
    Best(u8),
}

impl ResourceAlgebra for Score {
    closed spec fn valid(self) -> bool {
        true
    }

    closed spec fn op(a: Self, b: Self) -> Self {
        match (a, b) {
            (Score::NoScore, x) => x,
            (x, Score::NoScore) => x,
            (Score::Best(x), Score::Best(y)) => Score::Best(if x >= y { x } else { y }),
        }
    }

    proof fn associative(a: Self, b: Self, c: Self) {
    }

    proof fn commutative(a: Self, b: Self) {
    }

    proof fn valid_op(a: Self, b: Self) {
    }
}

impl PCM for Score {
    closed spec fn unit() -> Self {
        Score::NoScore
    }

    proof fn op_unit(self) {
    }

    proof fn unit_valid() {
    }
}

// Seat: one numbered seat, which at most one person holds. Nobody is the unit; Double is what two
// holders would make together, which cannot exist.
enum Seat {
    Nobody,
    Held(u8),
    Double,
}

impl ResourceAlgebra for Seat {
    closed spec fn valid(self) -> bool {
        !(self is Double)
    }

    closed spec fn op(a: Self, b: Self) -> Self {
        match (a, b) {
            (Seat::Nobody, x) => x,
            (x, Seat::Nobody) => x,
            _ => Seat::Double,
        }
    }

    proof fn associative(a: Self, b: Self, c: Self) {
    }

    proof fn commutative(a: Self, b: Self) {
    }

    proof fn valid_op(a: Self, b: Self) {
    }
}

impl PCM for Seat {
    closed spec fn unit() -> Self {
        Seat::Nobody
    }

    proof fn op_unit(self) {
    }

    proof fn unit_valid() {
    }
}

// A first draft of Score's op that forgot the arm (x, Score::NoScore) => x, so it needs a `_` arm.
// It is not used in an impl: as an op, it breaks three laws (see the cheatsheet).
spec fn draft_op(a: Score, b: Score) -> Score {
    match (a, b) {
        (Score::NoScore, x) => x,
        (Score::Best(x), Score::Best(y)) => Score::Best(if x >= y { x } else { y }),
        _ => Score::NoScore,
    }
}

// ==== Part R ==================================================================================

// R1 · `impl ResourceAlgebra for T` and `impl PCM for T` change the GOAL LIST: each law (associative,
// commutative, valid_op, op_unit, unit_valid) is a proof fn whose ensures, stated in vstd, is a
// goal about YOUR valid, op and unit. With op written as a `match (a, b)` whose first two arms
// return the other piece when one side is the unit, the solver proves every law with an empty
// body. op and unit must be `closed` (T is private); inside this file their bodies are known, so
// `Score::op(..)` on concrete pieces is computed.
proof fn r1_table() {
    // ? assert(Score::op(Score::Best(4), Score::Best(9)) == Score::Best(9));
    // ? assert(Score::op(Score::Best(4), Score::Best(4)) == Score::Best(4));
    // ? assert(Seat::op(Seat::Held(4), Seat::Held(5)).valid());
    // ? assert(Score::op(Score::Best(4), Score::unit()) == Score::Best(4));
    // ? assert(draft_op(Score::Best(4), Score::NoScore) == Score::Best(4));
}

// R2 · `Resource::alloc(v)` changes the GOAL, then the CONTEXT: its requires `v.valid()` is a goal;
// afterwards you hold a tracked Resource r with r.value() == v at a new location r.loc(). Nothing
// is known about that location, so it is not the location of any piece you already hold.
proof fn r2_new_slip(c: u8) -> (tracked p: Resource<Score>)
    ensures
        p.value() == Score::Best(c),
{
    let tracked p = Resource::alloc(Score::Best(c));
    // ? let tracked bad = Resource::alloc(Seat::Double);
    // ? let tracked q = Resource::alloc(Score::Best(c)); assert(q.loc() == p.loc());
    p
}

// R3 · `r.update(new)` changes the GOAL, then the CONTEXT. It consumes r and returns a piece at the
// same location holding new. Its requires is `frame_preserving_update(r.value(), new)`: every
// piece c that may sit next to r.value() (op(r.value(), c) valid) may also sit next to new.
// A holder whose piece excludes every other non-unit piece can change it freely: a Seat holder
// can move to another seat number. Where every combination is valid, as for Score, every update
// passes, even one that lowers a slip: an algebra protects only what its invalid pieces exclude.
proof fn r3_change_seat(tracked s: Resource<Seat>, n: u8) -> (tracked out: Resource<Seat>)
    requires
        s.value() is Held,  // ◀ R3
    ensures
        out.loc() == s.loc(),
        out.value() == Seat::Held(n),
{
    s.update(Seat::Held(n))
}

proof fn r3_lower_slip(tracked p: Resource<Score>)
    requires
        p.value() == Score::Best(5),
{
    // ? let tracked p2 = p.update(Score::Best(0));
}

// R4 · `r.split(left, right)` changes the GOAL, then the CONTEXT. Its requires
// `r.value() == op(left, right)` is a goal; it returns two pieces at r's location holding left and
// right. A piece x with op(x, x) == x (a score slip) splits into two copies of itself: it is
// duplicable. A Seat is not: op(Held(3), Held(3)) is Double.
proof fn r4_copy_slip(tracked p: Resource<Score>, c: u8) -> (tracked out: (Resource<Score>, Resource<Score>))
    requires
        p.value() == Score::Best(c),  // ◀ R4
    ensures
        out.0.loc() == p.loc() && out.1.loc() == p.loc(),
        out.0.value() == Score::Best(c) && out.1.value() == Score::Best(c),
{
    p.split(Score::Best(c), Score::Best(c))
}

proof fn r4_seat_twice(tracked s: Resource<Seat>)
    requires
        s.value() == Seat::Held(3),
{
    // ? let tracked (s1, s2) = s.split(Seat::Held(3), Seat::Held(3));
    // ? let tracked (s1, s2) = s.split(Seat::Held(3), Seat::Nobody);
}

// R5 · `a.validate_2(b)` (a a tracked &mut, b a tracked & at the same location) changes the CONTEXT:
// it adds `op(a.value(), b.value()).valid()`, and a is unchanged (`*final(a) == *old(a)`). Its
// requires, equal locations, is a GOAL. Two pieces that op makes invalid cannot both be held, so
// from them the verifier learns false.
proof fn r5_one_holder(tracked a: &mut Resource<Seat>, tracked b: &Resource<Seat>)
    requires
        old(a).loc() == b.loc(),  // ◀ R5
        old(a).value() is Held,
        b.value() is Held,
    ensures
        false,
{
    a.validate_2(b);  // ◀ R5
    // ? assert(*a == *old(a));
}

// ==== Part W ==================================================================================

// W1 · R3 + R5: move to seat number n, then learn what any other piece at this location holds.
// After the update the moved piece is still Held (and still at the same location), so
// validate_2 against the other piece says that piece is Nobody: nobody else holds the seat.
proof fn w1_move_then_check(tracked s: Resource<Seat>, tracked other: &Resource<Seat>, n: u8) -> (tracked out: Resource<Seat>)
    requires
        s.loc() == other.loc(),  // ◀ W1
        s.value() is Held,
    ensures
        out.loc() == s.loc(),
        out.value() == Seat::Held(n),
        other.value() == Seat::Nobody,
{
    let tracked mut out = s.update(Seat::Held(n));
    out.validate_2(other);  // ◀ W1
    out
}

} // verus!
