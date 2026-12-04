/* Guide for M096 (Fractional read shares of a config).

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
  - From a terminal: `tools/check-file verus/medium/07_ghost_and_tracked_resources/M096_fractional_config_snapshot/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M096` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Store, no config).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, structs, u32,
spec fn, proof fn, proof { } blocks), M086 (Tracked<T> in parameters, results and patterns),
M087 (.borrow_mut() on a Tracked field, a wf-style predicate that must hold again at the return)
and M092 (a vstd ghost resource with an id in an exec struct, .borrow() for a call that only reads).
*/
use vstd::prelude::*;
use vstd::resource::frac::FracGhost;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Pie is an exec struct: `filling` is a run-time code for what is inside (1 is apple). `kept`
// is the part of a fractional ghost, a FracGhost<u32>, that the pie itself still holds. The
// slices handed out are the other parts: FracGhost<u32> values with the same id. All parts hold
// the same value, the filling, and their fractions add up to at most 1. ok() says the exec
// number tells the truth. It does NOT say which fraction the pie keeps: a function below that
// needs to know states it in its requires.
struct Pie {
    filling: u32,
    kept: Tracked<FracGhost<u32>>,
}

impl Pie {
    spec fn ok(&self) -> bool {
        self.filling == self.kept@@
    }
}

// ==== Part R ==================================================================================

// R1 · `let tracked mut g = FracGhost::new(v);` and then `let tracked s = g.split_to(f);` change
// the CONTEXT. new makes a whole: g.frac() == 1real, g@ == v, and an id of its own. split_to cuts
// a part of fraction f off g: s.frac() == f, g.frac() drops by f, and both keep g's id and value.
// Its requires, 0 < f < g.frac(), is a GOAL: a cut must leave something behind. Fractions are
// spec `real` numbers, which are exact (1real / 3real is one third, not a float), and the
// verifier does their arithmetic. There is no step to toggle: without the line, s does not exist.
proof fn r1_cut(v: u32) -> (tracked r: (FracGhost<u32>, FracGhost<u32>))
    ensures
        r.0.id() == r.1.id(),
        r.0@ == v,
        r.1@ == v,
        r.0.frac() == 2real / 3real,
        r.1.frac() == 1real / 3real,
{
    let tracked mut g = FracGhost::new(v);
    // ? assert(g.frac() == 1real);
    let tracked s = g.split_to(1real / 3real);
    // ? assert(1real / 3real + 1real / 3real + 1real / 3real == 1real);
    // ? let tracked t = g.split_to(2real / 3real);
    (g, s)
}

// R2 · `a.agree(b);` changes the CONTEXT: it adds a@ == b@. Two parts with the same id always hold
// the same value, but the verifier knows it only after this call. Its requires (the ids are
// equal) is a GOAL. agree only reads, so both parts may be shared borrows (&FracGhost); a part
// that sits in a Tracked field is lent with .borrow() (W1), and the call is proof code. Another
// fact every part has is also known only after a call: `a.bounded();` (it only reads) adds
// 0 < a.frac() <= 1. The two probes after the first show this.
proof fn r2_same(tracked a: &FracGhost<u32>, tracked b: &FracGhost<u32>)
    requires
        a.id() == b.id(),
    ensures
        a@ == b@,
{
    // ? assert(a@ == b@);
    // ? assert(a.frac() <= 1real);
    // ? a.bounded(); assert(0real < a.frac() <= 1real);
    a.agree(b);  // ◀ R2
}

// R3 · `g.combine(s);` changes the CONTEXT: s is moved into g, g.frac() grows by s.frac(), and g
// keeps its id and its value, which is also s@ (so combine, like agree, says the two held the same
// value). Its requires (the ids are equal) is a GOAL. This is the only way a fraction comes back:
// a part that is dropped is gone for good.
proof fn r3_glue(tracked g: &mut FracGhost<u32>, tracked s: FracGhost<u32>)
    requires
        old(g).id() == s.id(),
        old(g).frac() == 2real / 3real,
        s.frac() == 1real / 3real,
    ensures
        final(g).frac() == 1real,
        final(g).id() == old(g).id(),
{
    g.combine(s);  // ◀ R3
    // ? assert(old(g)@ == s@);
}

// R4 · `g.update(v);` changes the CONTEXT: afterwards g@ == v, with the same id and fraction. Its
// requires, g.frac() == 1real, is a GOAL: only the whole may change the value, since a part held
// by someone else would otherwise keep the old one. So the parts come back first (R3).
proof fn r4_refill(tracked g: &mut FracGhost<u32>, tracked s: FracGhost<u32>, v: u32)
    requires
        old(g).id() == s.id(),
        old(g).frac() + s.frac() == 1real,
    ensures
        final(g)@ == v,
        final(g).frac() == 1real,
        final(g).id() == old(g).id(),
{
    // ? g.update(v);
    g.combine(s);
    g.update(v);  // ◀ R4
}

// ==== Part W ==================================================================================

// W1 · R2 through a Tracked field: whoever holds a slice s of the pie learns, at run time, what
// the slice says, from the pie's exec field. ok() is about the pie's own part; agree (through
// .borrow(), inside proof { }) links that part to s.
fn w1_is_apple(p: &Pie, Tracked(s): Tracked<&FracGhost<u32>>) -> (b: bool)
    requires
        p.ok(),
        s.id() == p.kept@.id(),
    ensures
        b == (s@ == 1),
{
    proof { p.kept.borrow().agree(s); }  // ◀ W1
    p.filling == 1
}

// W2 · R3 + R4 through a Tracked field behind &mut: the last slice comes back, the pie is whole
// again and gets a new filling. combine and update go through .borrow_mut() in one proof { }
// block, and the exec field follows (ok() is checked at the return). How much the pie keeps is
// in the requires here, because ok() does not record it.
fn w2_refill(p: &mut Pie, Tracked(s): Tracked<FracGhost<u32>>, f: u32)
    requires
        old(p).ok(),
        s.id() == old(p).kept@.id(),
        old(p).kept@.frac() + s.frac() == 1real,  // ◀ W2
    ensures
        final(p).ok(),
        final(p).filling == f,
        final(p).kept@.frac() == 1real,
        final(p).kept@.id() == old(p).kept@.id(),
{
    proof {
        p.kept.borrow_mut().combine(s);  // ◀ W2
        p.kept.borrow_mut().update(f);
    }
    p.filling = f;  // ◀ W2
}

} // verus!
