/* Guide for E095 (Allocate, write and read through a PPtr).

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
  - From a terminal: `tools/check-file verus/easy/E095_pptr_alloc_and_read/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E095` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no incrementing, no `read`).
Assumed: Verus basics (fn, requires/ensures, u64, spec fn, `&mut` parameters with old/final).
*/
use vstd::prelude::*;
use vstd::simple_pptr::{PPtr, PointsTo};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Every entry works on heap cells holding a u64: a pointer q: PPtr<u64> and its permission
// pq: PointsTo<u64>. The spec side of a permission: pq.pptr() (the pointer it is for),
// pq.is_init() (the cell holds a value) and pq.value() (that value).

// ==== Part R ==================================================================================

// R1 · `*q.borrow(Tracked(pq))` with a shared permission pq: &PointsTo<u64> adds two goals, then
// changes the CONTEXT. The goals: pq.pptr() == q (the permission is for this pointer) and
// pq.is_init() (the cell holds a value). Afterwards the value read is pq.value(). A parameter
// `Tracked(pq): Tracked<&PointsTo<u64>>` lends a permission to a function without giving it away.
fn r1_is_zero(q: PPtr<u64>, Tracked(pq): Tracked<&PointsTo<u64>>) -> (b: bool)
    requires
        pq.pptr() == q,  // ◀ R1
        pq.is_init(),  // ◀ R1
    ensures
        b == (pq.value() == 0),
{
    *q.borrow(Tracked(pq)) == 0
}

// R2 · `q.write(Tracked(pq), v);` with a parameter `Tracked(pq): Tracked<&mut PointsTo<u64>>`. As
// for any `&mut` parameter, old(pq) is the permission at the start and final(pq) at the return.
// write adds the goal pq.pptr() == q, then changes the CONTEXT: pq.pptr() is unchanged,
// pq.is_init(), and pq.value() == v. The old value is forgotten. No is_init() is needed: write
// also fills an empty cell.
fn r2_reset(q: PPtr<u64>, Tracked(pq): Tracked<&mut PointsTo<u64>>)
    requires
        old(pq).pptr() == q,  // ◀ R2
    ensures
        final(pq).pptr() == q,
        final(pq).is_init(),
        final(pq).value() == 0,
{
    q.write(Tracked(pq), 0);  // ◀ R2
}

// R3 · inside a function with `Tracked(pq): Tracked<&mut PointsTo<u64>>`, `q.borrow(Tracked(pq))`
// (or a call `f(q, Tracked(pq))` of a function that takes a shared permission) reads through the
// mutable permission: Rust lends it as a shared one for that call, and pq can be used again
// afterwards, by a write say. The goals are R1's, about the current pq: so a read needs
// `old(pq).is_init()` in the `requires`, while a write (R2) does not.
fn r3_clear_odd(q: PPtr<u64>, Tracked(pq): Tracked<&mut PointsTo<u64>>)
    requires
        old(pq).pptr() == q,
        old(pq).is_init(),  // ◀ R3
    ensures
        final(pq).pptr() == q,
        final(pq).is_init(),
        final(pq).value() % 2 == 0,
{
    if *q.borrow(Tracked(pq)) % 2 == 1 {
        q.write(Tracked(pq), 0);
    }
}

// R4 · `let (p, Tracked(perm)) = PPtr::new(v);` changes the CONTEXT: it allocates a cell holding
// v and returns the pointer p with the permission for it, wrapped in Tracked (a ghost value that
// no code can copy). Afterwards perm.pptr() == p, perm.is_init() and perm.value() == v are known.
// Returning `(p, Tracked(perm))` hands both to the caller, whose ensures read them as r.0 and r.1@
// (`@` unwraps the Tracked).
fn r4_new() -> (r: (PPtr<u64>, Tracked<PointsTo<u64>>))
    ensures
        r.1@.value() == 7,
{
    let (p, Tracked(perm)) = PPtr::<u64>::new(7);
    // ? assert(perm.pptr() == p);
    // ? assert(perm.value() == 7);
    (p, Tracked(perm))
}

// R5 · a call `f(p, Tracked(&mut perm))` lends a local permission (bound as `Tracked(mut perm)`)
// to a function that takes `Tracked<&mut PointsTo<u64>>`. f's `requires` about old(..) are goals
// at the call. Afterwards the caller knows about perm only what f's `ensures` say about final(..):
// even that it is still the permission for p, and still initialized.
fn r5_set_one(q: PPtr<u64>, Tracked(pq): Tracked<&mut PointsTo<u64>>)
    requires
        old(pq).pptr() == q,
    ensures
        final(pq).pptr() == q,  // ◀ R5
        final(pq).is_init(),
        final(pq).value() == 1,  // ◀ R5
{
    q.write(Tracked(pq), 1);
}

fn r5_use() -> (r: u64)
    ensures
        r == 1,
{
    let (p, Tracked(mut perm)) = PPtr::<u64>::new(5);
    r5_set_one(p, Tracked(&mut perm));
    let r = *p.borrow(Tracked(&perm));
    // ? p.free(Tracked(perm));
    r
}

// ==== Part W ==================================================================================

// W1 · R4 + R5 + R4: allocate a cell, lend its permission to a function that changes the value
// (R5), then return the pointer with the permission wrapped again (R4).
fn w1_fresh_even() -> (r: (PPtr<u64>, Tracked<PointsTo<u64>>))
    ensures
        r.1@.pptr() == r.0,
        r.1@.is_init(),
        r.1@.value() % 2 == 0,
{
    let (p, Tracked(mut perm)) = PPtr::<u64>::new(3);
    r3_clear_odd(p, Tracked(&mut perm));  // ◀ W1
    (p, Tracked(perm))
}

} // verus!
