/* Guide for E098 (Bump a PCell through its permission).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or precondition fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/easy/E098_pcell_bump/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E098` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no `+ 1`, no `bump`).
Assumed: Verus basics (fn, requires/ensures, u64, spec fn, `&mut` parameters with old/final).
*/
use vstd::prelude::*;
use vstd::cell::pcell::{PCell, PointsTo};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Every entry works on cells holding a u64: a cell c: PCell<u64>, always borrowed shared (&c), and
// its permission pc: PointsTo<u64>. The spec side: c.id() and pc.id() (CellIds; the permission is
// for c when they are equal) and *pc.value() (the value in the cell; value() returns &u64).

// ==== Part R ==================================================================================

// R1 · `c.read(Tracked(pc))` with a shared permission pc: &PointsTo<u64> adds one goal, then
// changes the CONTEXT. The goal: c.id() == pc.id() (the permission is for this cell). Afterwards
// the value returned is *pc.value(). A parameter `Tracked(pc): Tracked<&PointsTo<u64>>` lends a
// permission to a function without giving it away.
fn r1_is_small(c: &PCell<u64>, Tracked(pc): Tracked<&PointsTo<u64>>) -> (b: bool)
    requires
        pc.id() == c.id(),  // ◀ R1
    ensures
        b == (*pc.value() < 10),
{
    c.read(Tracked(pc)) < 10
}

// R2 · `c.write(Tracked(pc), v);` with a parameter `Tracked(pc): Tracked<&mut PointsTo<u64>>`
// changes the cell although c is only `&PCell<u64>`: the permission is what is mutable. write adds
// the goal c.id() == pc.id(), then changes the CONTEXT: pc.id() is unchanged and *pc.value() == v.
// The old value is forgotten.
fn r2_reset(c: &PCell<u64>, Tracked(pc): Tracked<&mut PointsTo<u64>>)
    requires
        old(pc).id() == c.id(),  // ◀ R2
    ensures
        final(pc).id() == c.id(),
        *final(pc).value() == 0,
{
    c.write(Tracked(pc), 0);  // ◀ R2
    // ? assert(pc.value() == 0);
}

// R3 · inside a function with `Tracked(pc): Tracked<&mut PointsTo<u64>>`, `c.read(Tracked(pc))`
// reads through the mutable permission (Rust lends it as a shared one for that call), and pc can
// be written afterwards. The value read is *old(pc).value() until the first write, so read first,
// keep the value in an exec local, then write. A bound on *old(pc).value() in `requires` is then
// a bound on the local, which keeps exec arithmetic on it from overflowing.
fn r3_double(c: &PCell<u64>, Tracked(pc): Tracked<&mut PointsTo<u64>>)
    requires
        old(pc).id() == c.id(),
        *old(pc).value() <= 1000,  // ◀ R3
    ensures
        final(pc).id() == c.id(),
        *final(pc).value() == *old(pc).value() * 2,
{
    // ? c.write(Tracked(pc), 0);
    let v = c.read(Tracked(pc));
    // ? assert(v == *old(pc).value());
    c.write(Tracked(pc), v * 2);
}

// R4 · `let (c, Tracked(perm)) = PCell::new(v);` makes a cell holding v and its permission:
// perm.id() == c.id() and *perm.value() == v are known. A call `f(&c, Tracked(&mut perm))` lends
// the permission to f: f's `requires` about old(..) are goals at the call, and afterwards the
// caller knows about perm only what f's `ensures` say about final(..), even that it is still the
// permission for c.
fn r4_set_one(c: &PCell<u64>, Tracked(pc): Tracked<&mut PointsTo<u64>>)
    requires
        old(pc).id() == c.id(),
    ensures
        final(pc).id() == c.id(),  // ◀ R4
        *final(pc).value() == 1,  // ◀ R4
{
    c.write(Tracked(pc), 1);
}

fn r4_use() -> (r: u64)
    ensures
        r == 1,
{
    let (c, Tracked(mut perm)) = PCell::new(5u64);
    // ? assert(perm.id() == c.id());
    r4_set_one(&c, Tracked(&mut perm));
    c.read(Tracked(&perm))
}

// ==== Part W ==================================================================================

// W1 · R4 + R3 + R1: one cell, two shared references a and b to it. The permission is lent to
// r3_double through a (R4, R3); a read through b (R1) sees the new value, because the permission
// is the same. A second cell d has its own permission pd: the permission for c does not work on d.
fn w1_aliases() -> (r: u64)
    ensures
        r == 14,
{
    let (c, Tracked(mut perm)) = PCell::new(7u64);
    let (d, Tracked(pd)) = PCell::new(0u64);
    let a = &c;
    let b = &c;
    r3_double(a, Tracked(&mut perm));  // ◀ W1
    // ? d.write(Tracked(&mut perm), 3);
    let x = b.read(Tracked(&perm));
    let y = d.read(Tracked(&pd));
    x + y
}

} // verus!
