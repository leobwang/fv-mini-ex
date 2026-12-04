/* Guide for H047 (Monotonic log sequence numbers as a resource algebra).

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
  - From a terminal: `tools/check-file verus/hard/07_ghost_and_tracked_resources/H047_monotonic_lsn_witnesses/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H047` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Mono, no Log, no head/seen).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, structs, spec fn,
proof fn, proof { } blocks), M087 (tracked values, `let tracked`, `.borrow_mut()` on a Tracked
field, an exec number that follows tracked state), M097 (split, join, validate, extract) and
M098 (an RA as `impl ResourceAlgebra` + `impl PCM`, Resource with loc()/value(), alloc, update,
validate_2: R3 and R5 here are refreshers).
*/
use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::algebra::ResourceAlgebra;
use vstd::resource::pcm::{PCM, Resource};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Badge is a piece of a club badge: color Some(c) says "the club color is c", None says
// nothing, and bad marks a piece that cannot exist. Two holders may both hold badges, but only
// of the same color. blank() is the piece that says nothing; spoiled() is the one fixed invalid
// piece; clash(a, b) says a and b cannot exist together.
pub struct Badge {
    pub color: Option<nat>,
    pub bad: bool,
}

impl Badge {
    pub open spec fn of(c: nat) -> Badge {
        Badge { color: Some(c), bad: false }
    }

    pub open spec fn blank() -> Badge {
        Badge { color: None, bad: false }
    }

    pub open spec fn spoiled() -> Badge {
        Badge { color: None, bad: true }
    }

    pub open spec fn clash(a: Badge, b: Badge) -> bool {
        a.bad || b.bad || (a.color is Some && b.color is Some && a.color != b.color)
    }
}

// Cups is a counting RA: a piece Cups { n } is n of the 6 cups in a cupboard, op adds the
// counts, a value is valid when it has at most 6, and the unit has none. Its laws prove with
// empty bodies.
pub struct Cups {
    pub n: nat,
}

impl ResourceAlgebra for Cups {
    open spec fn valid(self) -> bool {
        self.n <= 6
    }

    open spec fn op(a: Self, b: Self) -> Self {
        Cups { n: a.n + b.n }
    }

    proof fn associative(a: Self, b: Self, c: Self) {
    }

    proof fn commutative(a: Self, b: Self) {
    }

    proof fn valid_op(a: Self, b: Self) {
    }
}

impl PCM for Cups {
    open spec fn unit() -> Self {
        Cups { n: 0 }
    }

    proof fn op_unit(self) {
    }

    proof fn unit_valid() {
    }
}

// A Shelf is an exec struct: `cups` is a run-time count, `r` the Resource holding those cups.
// ok() says the count tells the truth; at() is the Loc of its Resource.
struct Shelf {
    cups: u32,
    r: Tracked<Resource<Cups>>,
}

impl Shelf {
    spec fn ok(&self) -> bool {
        self.r@.value().n == self.cups
    }

    spec fn at(&self) -> Loc {
        self.r@.loc()
    }
}

// A Door checks badges: `color` is the run-time club color, `badge` the door's own badge piece.
struct Door {
    color: u32,
    badge: Tracked<Resource<Badge>>,
}

impl Door {
    spec fn ok(&self) -> bool {
        self.badge@.value() == Badge::of(self.color as nat)
    }
}

// ==== Part R ==================================================================================

// mix is the op of the Badge RA (the impl below uses it). It is an if-chain, and the order of
// its cases is what R1 and R2 are about. The RA laws are stated about mix as lemmas, so that a
// law that fails is reported here, in this file (a law that fails inside an impl is reported in
// vstd's algebra.rs or pcm.rs, at the end of your law proof).
pub open spec fn mix(a: Badge, b: Badge) -> Badge {
    if a == Badge::blank() { b }
    else if b == Badge::blank() { a }  // ◀ R1
    else if Badge::clash(a, b) { Badge::spoiled() }  // ◀ R2
    else { Badge { color: if a.color is Some { a.color } else { b.color }, bad: Badge::clash(a, b) } }
}

// R1 · the unit cases first changes the GOAL that the law op(x, unit()) == x puts on op: it is
// about EVERY x, invalid ones too. A case that rebuilds an invalid x (here: any clash gives
// spoiled()) loses x's data, so x == op(x, unit()) fails for such x. Returning the other side
// unchanged when one side is the unit, before any other case, keeps every x as it is.
proof fn r1_blank_law(x: Badge)
    ensures
        mix(x, Badge::blank()) == x,
{
    // ? assert(mix(Badge { color: Some(3), bad: true }, Badge::blank()) == Badge { color: Some(3), bad: true });
}

// R2 · one fixed invalid piece for every pair that cannot coexist changes the GOAL of the law
// op(a, b) == op(b, a). Without the R2 case the last line builds the result field by field,
// and for two clashing colors it keeps a's color: op(a, b) and op(b, a) are both invalid, but
// different. Returning spoiled() for every clash makes them equal.
proof fn r2_swap_law(a: Badge, b: Badge)
    ensures
        mix(a, b) == mix(b, a),
{
    // ? assert(mix(Badge::of(1), Badge::of(2)) == Badge::spoiled());
}

// The other two laws, about mix. They hold either way; the impl below calls them.
proof fn assoc_law(a: Badge, b: Badge, c: Badge)
    ensures
        mix(a, mix(b, c)) == mix(mix(a, b), c),
{
}

proof fn valid_op_law(a: Badge, b: Badge)
    requires
        !mix(a, b).bad,
    ensures
        !a.bad,
{
}

impl ResourceAlgebra for Badge {
    open spec fn valid(self) -> bool {
        !self.bad
    }

    open spec fn op(a: Self, b: Self) -> Self {
        mix(a, b)
    }

    proof fn associative(a: Self, b: Self, c: Self) {
        assoc_law(a, b, c);
    }

    proof fn commutative(a: Self, b: Self) {
        r2_swap_law(a, b);
    }

    proof fn valid_op(a: Self, b: Self) {
        valid_op_law(a, b);
    }
}

impl PCM for Badge {
    open spec fn unit() -> Self {
        Badge::blank()
    }

    proof fn op_unit(self) {
        r1_blank_law(self);
    }

    proof fn unit_valid() {
    }
}

// R3 · `r.update(v)` on a Resource held by value changes the CONTEXT: r is gone, and there is a
// Resource at r's loc with value v. Its requires is a GOAL at the call: the change must be
// frame-preserving, i.e. every piece c that fits next to the old value (op(old, c) valid) still
// fits next to v. Verus checks that from op's and valid's bodies. Breaking a cup (2 → 1) is
// fine; making one (2 → 3) is not: 4 cups fit next to 2, but not next to 3. Refresher (M098 R3).
proof fn r3_break_one(tracked r: Resource<Cups>) -> (tracked out: Resource<Cups>)
    requires
        r.value().n == 2,
    ensures
        out.loc() == r.loc(),
        out.value().n == 1,
{
    let tracked mut out = r;
    out = out.update(Cups { n: 1 });  // ◀ R3
    // ? out = out.update(Cups { n: 3 });
    out
}

// R4 · update first, then split. split's requires, r.value() == op(left, right), is a GOAL: the
// value you hold must already BE the two pieces you want. When it is not, update it (R3) to a
// value that is, provided that update is frame-preserving. Here: 3 cups are not 1 + 1, but
// breaking one gives 2 == 1 + 1.
proof fn r4_update_then_split(tracked r: Resource<Cups>) -> (tracked out: (Resource<Cups>, Resource<Cups>))
    requires
        r.value().n == 3,
    ensures
        out.0.loc() == r.loc(),
        out.1.loc() == r.loc(),
        out.0.value().n == 1,
        out.1.value().n == 1,
{
    let tracked mut r = r;
    // ? assert(r.value() == Cups::op(Cups { n: 1 }, Cups { n: 1 }));
    r = r.update(Cups { n: 2 });  // ◀ R4
    r.split(Cups { n: 1 }, Cups { n: 1 })
}

// R5 · `a.validate_2(b)` (a: tracked &mut, b: tracked &, same loc) changes the CONTEXT:
// op(a.value(), b.value()) is known valid, and a is unchanged (*final(a) == *old(a)). It is how
// two pieces held by different owners tell you something about each other: here, since two
// different colors clash, the colors are equal. Refresher (M098 R5).
proof fn r5_same_color(tracked a: &mut Resource<Badge>, tracked b: &Resource<Badge>, x: nat, y: nat)
    requires
        old(a).loc() == b.loc(),
        old(a).value() == Badge::of(x),
        b.value() == Badge::of(y),
    ensures
        *final(a) == *old(a),
        x == y,
{
    // ? assert(x == y);
    a.validate_2(b);  // ◀ R5
    // ? assert(mix(a.value(), b.value()).valid());
}

// ==== Part W ==================================================================================

// W1 · extract (M097) + R3 + put back: break one cup of a Shelf. The Resource moves out of the
// Tracked field into a `let tracked` (update takes it by value), is updated, and goes back into
// the field; `cups` follows.
fn w1_break_one(s: &mut Shelf)
    requires
        old(s).ok(),
        old(s).cups >= 1,
    ensures
        final(s).ok(),
        final(s).at() == old(s).at(),
        final(s).cups == old(s).cups - 1,
{
    let tracked all = s.r.borrow_mut().extract();
    // ? assert(all.value().n == s.cups);
    let tracked fewer = all.update(Cups { n: (s.cups - 1) as nat });
    s.r = Tracked(fewer);  // ◀ W1
    s.cups = s.cups - 1;
}

// W2 · R5 through `.borrow_mut()` in exec code: a door checks a visitor's badge b. validate_2
// needs the door's piece as `&mut`, which `d.badge.borrow_mut()` lends inside `proof { }`; it
// leaves the piece unchanged, so the whole door is unchanged.
fn w2_check_badge(d: &mut Door, Tracked(b): Tracked<&Resource<Badge>>, Ghost(c): Ghost<nat>)
    requires
        old(d).ok(),
        b.loc() == old(d).badge@.loc(),
        b.value() == Badge::of(c),
    ensures
        *final(d) == *old(d),
        c == old(d).color,
{
    proof { d.badge.borrow_mut().validate_2(b); }  // ◀ W2
    // ? assert(c == d.color);
}

} // verus!
