/* Guide for M103 (High-water mark with lower-bound tokens).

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
  - From a terminal: `tools/check-file verus/medium/08_concurrency/M103_high_water_mark_tokens/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M103` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a door that opens once, no mark).
Assumed: Verus basics (fn, requires/ensures, enums with match and `is`, u64, Option, spec fn,
proof fn), E062 (`matches`), E076 and E101 (struct_with_invariants!, atomic_with_ghost! with
`update prev -> next`),
M086 (Tracked<T> in parameters, results and patterns, `let tracked`), M097 (Resource<P>: loc,
value, split, create_unit) and M098 (a resource algebra as `impl ResourceAlgebra` + `impl PCM`;
update and validate_2: R3 and R5 here use them on a pair authority + evidence).
*/
use vstd::prelude::*;
use vstd::atomic_ghost::{AtomicU64, atomic_with_ghost};
use vstd::resource::Loc;
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::pcm::{PCM, Resource};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Low: an atomic u64 holding the lowest price offered so far. It is never above the ghost number
// first. Its ghost part g repeats the value as an int, so every write must update g too.
struct_with_invariants!{
    pub struct Low {
        pub price: AtomicU64<_, Ghost<int>, _>,
        pub first: Ghost<int>,
    }

    pub open spec fn ok(&self) -> bool {
        invariant on price with (first) is (v: u64, g: Ghost<int>) {
            &&& g@ == v
            &&& v <= first@
        }
    }
}

// Latch: the resource algebra of a door that, once opened, stays open. A piece Part { door, seen }
// may hold the one authority, door == Some(b) ("the door is open" iff b), and may hold evidence,
// seen ("the door has been opened"). An authority that says "closed" next to evidence is invalid.
// op puts two pieces together: two authorities clash, and evidence is `or`ed, so op(evidence,
// evidence) is evidence: it can be copied, and no update can make it false. valid, op and unit are
// closed, so their bodies are known in this file only.
pub enum Latch {
    Part { door: Option<bool>, seen: bool },
    Clash,
}

pub open spec fn is_open(b: bool) -> Latch {
    Latch::Part { door: Some(b), seen: false }
}

pub open spec fn evidence() -> Latch {
    Latch::Part { door: None, seen: true }
}

impl ResourceAlgebra for Latch {
    closed spec fn valid(self) -> bool {
        self matches Latch::Part { door, seen } && (seen ==> door != Some(false))
    }

    closed spec fn op(p: Self, q: Self) -> Self {
        match (p, q) {
            (Latch::Part { door: None, seen: s }, Latch::Part { door: d, seen: t }) => Latch::Part { door: d, seen: s || t },
            (Latch::Part { door: d, seen: s }, Latch::Part { door: None, seen: t }) => Latch::Part { door: d, seen: s || t },
            _ => Latch::Clash,
        }
    }

    proof fn associative(p: Self, q: Self, r: Self) {
    }

    proof fn commutative(p: Self, q: Self) {
    }

    proof fn valid_op(p: Self, q: Self) {
    }
}

impl PCM for Latch {
    closed spec fn unit() -> Self {
        Latch::Part { door: None, seen: false }
    }

    proof fn op_unit(self) {
    }

    proof fn unit_valid() {
    }
}

// Door: an atomic flag, 1 when the door is open. The authority lives next to it, as g.
struct_with_invariants!{
    pub struct Door {
        pub flag: AtomicU64<_, Resource<Latch>, _>,
        pub at: Ghost<Loc>,
    }

    pub open spec fn ok(&self) -> bool {
        invariant on flag with (at) is (v: u64, g: Resource<Latch>) {
            &&& g.loc() == at@
            &&& g.value() == is_open(v == 1)
        }
    }
}

// ==== Part R ==================================================================================

// R1 · `update prev -> next; returning ret;` in atomic_with_ghost! changes the CONTEXT of the ghost
// block: prev is the value just before the operation, next the value just after it, ret what the
// operation returns. For fetch_min(p) and fetch_max(p), next is the smaller or larger of prev and
// p, and ret == prev. At the start of the block the invariant holds for prev and g; at its end it
// is a GOAL for next and for g as you left it.
fn r1_offer(l: &Low, p: u64) -> (old: u64)
    requires
        l.ok(),
    ensures
        old <= l.first@,
{
    // ? atomic_with_ghost!(&l.price => fetch_min(p); ghost g => { });
    atomic_with_ghost!(&l.price => fetch_min(p); update prev -> next; returning ret; ghost g => {
        // ? assert(g@ == prev);
        // ? assert(next <= p && next <= prev);
        // ? assert(next == p);
        // ? assert(ret == prev);
        g@ = next as int;
    })
}

// R2 · `let tracked s: T;` before the block and `s = e;` inside it bring a tracked value OUT of the
// ghost block. The declaration has no value yet; the block gives it one, exactly once; after the
// block s is yours, and Tracked(s) returns it. A name bound with `let tracked` inside the block
// ends with the block.
fn r2_out(d: &Door) -> (r: Tracked<Resource<Latch>>)
    requires
        d.ok(),
    ensures
        r@.loc() == d.at@,
{
    let tracked s: Resource<Latch>;
    atomic_with_ghost!(&d.flag => load(); ghost g => {
        let tracked blank = Resource::create_unit(g.loc());
        s = blank;
        // ? s = Resource::create_unit(g.loc());
    });
    // ? let tracked t = blank;
    Tracked(s)
}

// R3 · `r.update(new)` consumes the piece r and returns one at the same location holding new. Its
// GOAL: the change is frame-preserving, that is, every piece that may sit next to r.value() may
// also sit next to new. Someone may hold evidence next to is_open(true), and nobody can hold it
// next to is_open(false). So an open door cannot be closed; a closed one can be opened, and
// evidence can be put into the authority's own piece, but only if that piece says "open".
proof fn r3_add_evidence(tracked r: Resource<Latch>, b: bool) -> (tracked out: Resource<Latch>)
    requires
        r.value() == is_open(b),  // ◀ R3
    ensures
        out.loc() == r.loc(),
        out.value() == (Latch::Part { door: Some(true), seen: true }),
{
    r.update(Latch::Part { door: Some(true), seen: true })
}

proof fn r3_refused(tracked open: Resource<Latch>, tracked shut: Resource<Latch>)
    requires
        open.value() == is_open(true),
        shut.value() == is_open(false),
{
    // ? let tracked p = open.update(is_open(false));
    // ? let tracked p = shut.update(Latch::Part { door: Some(false), seen: true });
    // ? let tracked p = shut.update(is_open(true));
}

// R4 · `r.split(left, right)` consumes r and returns two pieces at the same location. Its GOAL is
// `r.value() == op(left, right)`: an exact equation, so the piece must already hold what both
// parts have together. The bare authority does not contain evidence, so it cannot give any away
// (the probe): put the evidence in first (R3), then split.
proof fn r4_split(tracked r: Resource<Latch>, tracked bare: Resource<Latch>) -> (tracked out: (Resource<Latch>, Resource<Latch>))
    requires
        r.value() == (Latch::Part { door: Some(true), seen: true }),  // ◀ R4
        bare.value() == is_open(true),
    ensures
        out.0.loc() == r.loc() && out.0.value() == is_open(true),
        out.1.loc() == r.loc() && out.1.value() == evidence(),
{
    // ? let tracked (x, y) = bare.split(is_open(true), evidence());
    r.split(is_open(true), evidence())
}

// R5 · `g.validate_2(s);` in the ghost block changes the CONTEXT: the authority g next to the
// atomic and the piece s you hold can exist together, so op(g.value(), s.value()) is valid. The
// invariant ties g to the value just read, so s now says something about that value. s is only
// borrowed (& is enough) and stays usable.
fn r5_check(d: &Door, Tracked(s): Tracked<&Resource<Latch>>) -> (v: u64)
    requires
        d.ok(),
        s.loc() == d.at@,  // ◀ R5
        s.value() == evidence(),
    ensures
        v == 1,
{
    // ? let v0 = atomic_with_ghost!(&d.flag => load(); ghost g => { }); assert(v0 == 1);
    atomic_with_ghost!(&d.flag => load(); returning ret; ghost g => {
        // ? assert(ret == 1);
        // ? s.validate_2(&g);
        g.validate_2(s);  // ◀ R5
        // ? assert(Latch::op(g.value(), s.value()).valid());
    })
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: open the door and keep evidence. In the block the authority must follow
// the write: update takes g away, split gives back two pieces, one returns to g and the other
// leaves through s. Then the invariant holds again for the new value. (`let tracked both = g;` only
// lets the step be toggled: `let tracked both = g.update(..);` does the same in one line.)
fn w1_open(d: &Door) -> (r: Tracked<Resource<Latch>>)
    requires
        d.ok(),
    ensures
        r@.loc() == d.at@,
        r@.value() == evidence(),
{
    let tracked s: Resource<Latch>;
    // ? atomic_with_ghost!(&d.flag => store(0); ghost g => { g = g.update(is_open(false)); });
    atomic_with_ghost!(&d.flag => store(1); ghost g => {
        let tracked both = g;
        let tracked both = both.update(Latch::Part { door: Some(true), seen: true });  // ◀ W1
        let tracked (auth, ev) = both.split(is_open(true), evidence());
        g = auth;
        s = ev;
    });
    Tracked(s)
}

// W2 · R1 + R2 + R3 + R4 on a load: look at the door, and take evidence exactly when it is open.
// The value does not change, but the piece that leaves the block still has to come out of the
// authority. ret is the exec result, usable in the ghost block.
fn w2_look(d: &Door) -> (r: (u64, Tracked<Resource<Latch>>))
    requires
        d.ok(),
    ensures
        r.1@.loc() == d.at@,
        r.1@.value() == (Latch::Part { door: None, seen: r.0 == 1 }),
{
    let tracked s: Resource<Latch>;
    let v = atomic_with_ghost!(&d.flag => load(); returning ret; ghost g => {
        let tracked both = g;
        let tracked both = both.update(Latch::Part { door: Some(ret == 1), seen: ret == 1 });  // ◀ W2
        let tracked (auth, ev) = both.split(is_open(ret == 1), Latch::Part { door: None, seen: ret == 1 });
        g = auth;
        s = ev;
    });
    // ? let v = atomic_with_ghost!(&d.flag => load(); ghost g => { });
    (v, Tracked(s))
}

} // verus!
