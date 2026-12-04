/* Guide for M088 (Lazy initialization with an uninit permission).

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
  - From a terminal: `tools/check-file verus/medium/07_ghost_and_tracked_resources/M088_lazy_init_cell/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M088` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Lazy, no once-cell).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, structs, u32/u64,
spec fn), E098 (a PCell and its PointsTo, `Tracked(p)` arguments) and M087 (`.borrow_mut()` on a
Tracked field, an exec field kept in step with tracked state by a `wf`-style predicate).
*/
use vstd::prelude::*;
use vstd::cell::pcell_maybe_uninit::{PCell, PointsTo};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// These cells come from vstd::cell::pcell_maybe_uninit: a cell c: PCell<u32> may be EMPTY
// (uninitialized) or hold a value, and only the holder of its permission p: PointsTo<u32> (a
// tracked, proof-only value) may put a value in, read it, or take it out. The spec side of p:
// p.id() == c.id() says p is the permission for c; p.is_uninit() says c is empty; p.is_init()
// says c is full, and then p.value() is what it holds. All three are spec fns: exec code cannot
// call them.
//
// A Locker is a parcel locker with room for one u32 parcel. `key` is the permission for its
// cell, and `empty` is a run-time flag that exec code can test. ok() says the key is for this
// locker's cell and the flag tells the truth. Its two lines are the R1 experiments.
struct Locker {
    cell: PCell<u32>,
    key: Tracked<PointsTo<u32>>,
    empty: bool,
}

impl Locker {
    spec fn ok(&self) -> bool {
        &&& self.key@.id() == self.cell.id()  // ◀ R1
        &&& self.empty == self.key@.is_uninit()  // ◀ R1
    }
}

// ==== Part R ==================================================================================

// R1 · an exec flag that mirrors the permission changes the CONTEXT inside each branch on it.
// Exec code cannot ask the permission whether the cell is full (is_init() is a spec fn), so the
// Locker carries `empty`, and ok() says `empty == key@.is_uninit()`. Then `if l.empty` tells the
// verifier, in each branch, whether the cell is full. ok()'s other line says the key is for this
// cell. Every PCell call on a Locker needs both (read is R4, `.borrow()` is R5): the steps are
// ok()'s two lines at the top of the file.
fn r1_peek(l: &Locker) -> (r: Option<u32>)
    requires
        l.ok(),
    ensures
        r is Some <==> l.key@.is_init(),
        r is Some ==> r->0 == l.key@.value(),
{
    if l.empty {
        // ? assert(l.key@.is_uninit());
        None
    } else {
        Some(l.cell.read(Tracked(l.key.borrow())))
    }
}

// R2 · `let (c, Tracked(p)) = PCell::empty();` changes the CONTEXT: c is a new empty cell and p
// its permission, so p.id() == c.id() and p.is_uninit() are known. `PCell::new(x)` instead gives
// a full cell: p.is_init() and p.value() == x. No step here: without the line, c and p do not
// exist. The first probe shadows c and p with a full cell.
fn r2_fresh() -> (r: (PCell<u32>, Tracked<PointsTo<u32>>))
    ensures
        r.1@.id() == r.0.id(),
        r.1@.is_uninit(),
{
    let (c, Tracked(p)) = PCell::<u32>::empty();
    // ? let (c, Tracked(p)) = PCell::new(7u32);
    // ? assert(p.is_init());
    (c, Tracked(p))
}

// R3 · `c.put(Tracked(p), x);` with p: &mut PointsTo<u32> adds a GOAL, then changes the CONTEXT.
// The goal: p.id() == c.id() and p.is_uninit() (put fills an EMPTY cell only). Afterwards
// p.is_init(), p.value() == x, and p.id() is unchanged.
fn r3_fill(c: &PCell<u32>, Tracked(p): Tracked<&mut PointsTo<u32>>, x: u32)
    requires
        old(p).id() == c.id(),
        old(p).is_uninit(),  // ◀ R3
    ensures
        final(p).id() == c.id(),
        final(p).is_init(),
        final(p).value() == x,
{
    // ? assert(p.value() == x);
    c.put(Tracked(p), x);  // ◀ R3
    // ? c.put(Tracked(p), x);
}

// R4 · `c.read(Tracked(p))` with p: &PointsTo<u32> adds the GOAL p.id() == c.id() and
// p.is_init() (an empty cell has nothing to read), then changes the CONTEXT: the value returned
// is p.value(). The cell stays full. (`c.borrow(Tracked(p))` is the same, but returns &u32.)
fn r4_read(c: &PCell<u32>, Tracked(p): Tracked<&PointsTo<u32>>) -> (r: u32)
    requires
        p.id() == c.id(),
        p.is_init(),  // ◀ R4
    ensures
        r == p.value(),
{
    c.read(Tracked(p))
}

// R5 · `Tracked(l.key.borrow_mut())` as the permission argument changes the CONTEXT: it lends
// the permission that sits in the Tracked field of l (behind &mut) to the call, and afterwards
// l.key@ is the changed permission (the last probe). `Tracked(l.key.borrow())` lends it shared
// (for read). No step: without the lend there is no put. The first three probes are the other
// ways to reach the permission, and each is rejected before verification: moving it out of the
// borrowed Locker (and rustc's suggested `&l.key`), or lending its spec copy `l.key@`.
fn r5_restock(l: &mut Locker, x: u32)
    requires
        old(l).ok(),
        old(l).empty,
    ensures
        final(l).ok(),
        final(l).cell.id() == old(l).cell.id(),
        final(l).key@.value() == x,
{
    // ? let Tracked(k) = l.key;
    // ? let Tracked(k) = &l.key;
    // ? l.cell.put(Tracked(&mut l.key@), x);
    l.cell.put(Tracked(l.key.borrow_mut()), x);
    // ? assert(l.key@.is_init());
    l.empty = false;
}

// R6 · `let v = c.take(Tracked(p));` with p: &mut PointsTo<u32> adds the GOAL p.id() == c.id()
// and p.is_init(), then changes the CONTEXT: v == old(p).value(), and p.is_uninit() (the cell
// is empty again, ready for another put). read leaves the cell full; take empties it.
fn r6_clear(c: &PCell<u32>, Tracked(p): Tracked<&mut PointsTo<u32>>) -> (r: u32)
    requires
        old(p).id() == c.id(),
        old(p).is_init(),  // ◀ R6
    ensures
        final(p).id() == c.id(),
        final(p).is_uninit(),
        r == old(p).value(),
{
    let v = c.take(Tracked(p));
    // ? let w = c.take(Tracked(p));
    v
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: build a full Locker. Make an empty cell (R2), put the parcel in (R3), then wrap
// the permission back as `Tracked(key)` in the struct literal, with the flag that matches it.
fn w1_with(x: u32) -> (l: Locker)
    ensures
        l.ok(),
        l.key@.value() == x,
{
    let (cell, Tracked(mut key)) = PCell::empty();
    cell.put(Tracked(&mut key), x);  // ◀ W1
    Locker { cell, key: Tracked(key), empty: false }
}

// W2 · R1 + R5 + R6 + R3: swap the parcel. Branch on the flag (R1): if the locker is full, take
// the old parcel out through the field (R5, R6). Then put the new one in (R3) and set the flag.
fn w2_swap(l: &mut Locker, x: u32) -> (r: Option<u32>)
    requires
        old(l).ok(),
    ensures
        final(l).ok(),
        final(l).cell.id() == old(l).cell.id(),
        final(l).key@.value() == x,
        r is Some <==> old(l).key@.is_init(),
        r is Some ==> r->0 == old(l).key@.value(),
{
    let r = if l.empty {
        None
    } else {
        Some(l.cell.take(Tracked(l.key.borrow_mut())))
    };
    l.cell.put(Tracked(l.key.borrow_mut()), x);
    l.empty = false;  // ◀ W2
    r
}

} // verus!
