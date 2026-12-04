/* Guide for M089 (DMA buffer handoff).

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
  - From a terminal: `tools/check-file verus/medium/07_ghost_and_tracked_resources/M089_dma_buffer_handoff/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M089` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Dma, no device, no halving).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old/final, structs, u64, spec fn,
proof fn), E098 (PCell, PointsTo, read/write through a permission), M086 and M087 (a module with
private fields and pub closed spec fns, Tracked<T>, `let tracked`, `Tracked(..)` patterns,
.borrow_mut() on a Tracked field, an exec flag kept in step by a wf-style predicate).
*/
use vstd::prelude::*;
use vstd::cell::pcell::{PCell, PointsTo};
use vstd::cell::CellId;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Locker keeps one cell permission while its owner is away. `slot` holds it (or None), `full`
// is the exec flag, `door` is the CellId of the one cell the locker is for, and `memo` is a ghost
// note that ok(l) does not mention. ok(l) says the flag tells the truth and a permission inside
// is for door's cell. rem7 is a spec fn: exec code cannot call it.
struct Locker {
    slot: Tracked<Option<PointsTo<u64>>>,
    full: bool,
    door: Ghost<CellId>,
    memo: Ghost<u64>,
}

spec fn ok(l: &Locker) -> bool {
    &&& l.full <==> l.slot@ is Some
    &&& l.slot@ is Some ==> l.slot@->0.id() == l.door@
}

spec fn rem7(x: u64) -> u64 {
    x % 7
}

// ==== Part R ==================================================================================

// R1 · `l.memo = Ghost(e);` with e a spec expression (here about a permission: *pc.value())
// changes the CONTEXT: afterwards l.memo@ == e. Exec code cannot call value() (it is spec), but it
// may build a Ghost(..) from spec code, and that is how an exec function records a fact about a
// tracked value in a ghost field.
fn r1_note(l: &mut Locker, Tracked(pc): Tracked<&PointsTo<u64>>)
    ensures
        final(l).memo@ == *pc.value(),
{
    l.memo = Ghost(*pc.value());  // ◀ R1
}

// R2 · `l.slot = Tracked(Some(pc));` puts a permission owned here into a Tracked<Option<..>> field
// of a struct behind &mut. It changes the CONTEXT: l.slot@ == Some(pc), and pc is moved (exec code
// can no longer use it; spec code may still name it). The old content of the field is dropped
// without any error: only ok(l) (or another ensures) can notice. The exec flag must follow (the
// second step), or ok(l) fails at the return.
fn r2_leave(l: &mut Locker, Tracked(pc): Tracked<PointsTo<u64>>)
    requires
        ok(old(l)),
        !old(l).full,
        pc.id() == old(l).door@,
    ensures
        ok(final(l)),
        final(l).full,
        final(l).door == old(l).door,  // ◀ R5
{
    l.slot = Tracked(Some(pc));  // ◀ R2
    // ? assert(l.slot@ == Some(pc));
    // ? l.memo = Ghost(*pc.value());
    // ? l.slot = Tracked(None);
    l.full = true;  // ◀ R2
}

// R3 · `let tracked pc = l.slot.borrow_mut().tracked_take();` takes the permission out of the
// Option inside a Tracked field of a struct behind &mut. It adds the GOAL l.slot@ is Some (the
// requires of tracked_take), then changes the CONTEXT: pc is the permission that was there, owned
// here now, and l.slot@ is None. Here ok(l) and `full` give the goal.
fn r3_fetch(l: &mut Locker) -> (r: Tracked<PointsTo<u64>>)
    requires
        ok(old(l)),
        old(l).full,  // ◀ R3
    ensures
        ok(final(l)),
        !final(l).full,
        final(l).door == old(l).door,
        r@.id() == old(l).door@,
{
    let tracked pc = l.slot.borrow_mut().tracked_take();
    // ? assert(pc.id() == l.door@);
    // ? let tracked again = l.slot.borrow_mut().tracked_take();
    l.full = false;
    Tracked(pc)
}

// R4 · a permission owned by a tracked local `q` (from tracked_take, or a by-value parameter
// rebound with `let tracked mut q = pc;`) is lent to read as Tracked(&q) and to write as
// Tracked(&mut q). A spec fn such as rem7 cannot be called in exec code: compute its body
// (x % 7) on the value read. After the write, *q.value() is the new value.
fn r4_rem7(c: &PCell<u64>, Tracked(pc): Tracked<PointsTo<u64>>) -> (r: Tracked<PointsTo<u64>>)
    requires
        pc.id() == c.id(),
    ensures
        r@.id() == c.id(),
        *r@.value() == rem7(*pc.value()),
{
    let tracked mut q = pc;
    let x = c.read(Tracked(&q));
    // ? assert(x == *pc.value());
    c.write(Tracked(&mut q), x % 7);  // ◀ R4
    Tracked(q)
}

// R5 · a call that takes a permission by value (`r2_leave(l, Tracked(pc))`) moves it into the
// callee; a call that returns one (`let Tracked(q) = r3_fetch(l);`) hands it back, unpacked by the
// pattern. About l after each call, the caller knows only that call's ensures: that the door is
// unchanged is known only because r2_leave ensures it (R5's step is that ensures line, above).
fn r5_round(l: &mut Locker, c: &PCell<u64>, Tracked(pc): Tracked<PointsTo<u64>>) -> (r: (u64, Tracked<PointsTo<u64>>))
    requires
        ok(old(l)),
        !old(l).full,
        pc.id() == c.id(),
        c.id() == old(l).door@,
    ensures
        r.1@.id() == c.id(),
        *r.1@.value() == r.0,
{
    r2_leave(l, Tracked(pc));
    // ? assert(l.door == old(l).door);
    let Tracked(q) = r3_fetch(l);
    let x = c.read(Tracked(&q));
    (x, Tracked(q))
}

// ==== Part W ==================================================================================

// W1 · R3 + R2: move the permission from Locker a to Locker b (same door), inline. Take it out of
// a's slot (R3), put it into b's (R2), and set both flags.
fn w1_move(a: &mut Locker, b: &mut Locker)
    requires
        ok(old(a)),
        ok(old(b)),
        old(a).full,
        !old(b).full,
        old(a).door == old(b).door,
    ensures
        ok(final(a)),
        ok(final(b)),
        !final(a).full,
        final(b).full,
{
    let tracked pc = a.slot.borrow_mut().tracked_take();
    b.slot = Tracked(Some(pc));  // ◀ W1
    a.full = false;
    b.full = true;
}

} // verus!
