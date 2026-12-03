/* Guide for E072 (Heap cell with a permission).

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
  - From a terminal: `tools/check-file verus/easy/E072_heap_cell_with_a_permission/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E072` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no incr, no u64 cell).
Assumed: Verus basics (fn, requires/ensures, &mut parameters with old(v), assert) and tracked
values (`tracked` parameters and `let tracked`, from E071).
*/
use vstd::prelude::*;
use vstd::simple_pptr::{PPtr, PointsTo};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// None beyond vstd: every entry works on heap cells holding a u32.

// ==== Part R ==================================================================================

// R1 · `PPtr<V>` with its permission `PointsTo<V>` changes the CONTEXT and the GOAL LIST.
// PPtr::new(v) allocates a cell and returns the address p (a plain, copyable value) together with
// a ghost permission perm, wrapped in Tracked. The context then knows perm.pptr() == p (which
// cell perm covers), perm.is_init() (the cell holds a value) and perm.value() == v. Every access
// needs the permission: p.read(Tracked(&perm)) adds the goals perm.pptr() == p and
// perm.is_init(), and afterwards the value read is perm.value().
fn r1_new(q: PPtr<u32>) -> (r: u32)
    ensures
        r == 5,
{
    let (p, Tracked(perm)) = PPtr::new(5u32);
    // ? assert(perm.pptr() == p && perm.is_init() && perm.value() == 5);
    // ? let bad = q.read(Tracked(&perm));
    p.read(Tracked(&perm))
}

fn r1_read(p: PPtr<u32>, Tracked(perm): Tracked<&PointsTo<u32>>) -> (r: u32)
    requires
        perm.pptr() == p,  // ◀ R1
        perm.is_init(),  // ◀ R1
    ensures
        r == perm.value(),
{
    p.read(Tracked(perm))
}

// R2 · a `Tracked<&mut PointsTo<V>>` parameter and `final(perm)` change the GOAL LIST: the
// function may change the permission, old(perm) is the permission at entry and final(perm) the
// one at exit, so the ensures describe the cell after the call. p.write(Tracked(perm), x) changes
// the CONTEXT: afterwards perm.value() == x and perm.is_init(), with perm.pptr() unchanged. Inside
// the body perm is a &mut: pass Tracked(&*perm) where a shared permission is wanted (read; plain
// Tracked(perm) is coerced there too), and Tracked(perm) where a &mut is wanted (write).
fn r2_set(p: PPtr<u32>, Tracked(perm): Tracked<&mut PointsTo<u32>>)
    requires
        old(perm).pptr() == p,
    ensures
        final(perm).pptr() == p,
        final(perm).is_init(),
        final(perm).value() == 9,
{
    // ? let early = p.read(Tracked(&*perm));
    p.write(Tracked(perm), 9);  // ◀ R2
    // ? assert(perm.value() == 9);
}

// R3 · moving a permission changes the CONTEXT. A permission passed by value is owned:
// `let tracked mut perm = perm;` rebinds it so it can be lent as &mut. After
// r2_set(p, Tracked(&mut perm)) the context knows r2_set's ensures about perm, and what it knew
// about perm before the call is gone (perm.value() < 9 no longer holds: it is 9 now). p.into_inner(Tracked(perm)) frees the cell, returns
// perm.value() and consumes perm: perm cannot be used after it. In the ensures, perm still means
// the permission as it was passed in, not the rebound one.
fn r3_lend_and_free(p: PPtr<u32>, Tracked(perm): Tracked<PointsTo<u32>>) -> (r: u32)
    requires
        perm.pptr() == p,
        perm.is_init(),
        perm.value() < 9,
    ensures
        r > perm.value(),
{
    let tracked mut perm = perm;
    // ? assert(perm.pptr() == p && perm.value() < 9);
    r2_set(p, Tracked(&mut perm));  // ◀ R3
    // ? assert(perm.value() < 9);
    p.into_inner(Tracked(perm))
}

// ==== Part W ==================================================================================

// W1 · R1 + R2: swap the contents of two cells, each with its own &mut permission. Read both
// through shared reborrows first, then write each the other's value.
fn w1_swap(
    p: PPtr<u32>,
    q: PPtr<u32>,
    Tracked(a): Tracked<&mut PointsTo<u32>>,
    Tracked(b): Tracked<&mut PointsTo<u32>>,
)
    requires
        old(a).pptr() == p,
        old(a).is_init(),
        old(b).pptr() == q,
        old(b).is_init(),
    ensures
        final(a).pptr() == p,
        final(a).is_init(),
        final(a).value() == old(b).value(),
        final(b).pptr() == q,
        final(b).is_init(),
        final(b).value() == old(a).value(),
{
    let x = p.read(Tracked(&*a));
    let y = q.read(Tracked(&*b));
    p.write(Tracked(a), y);  // ◀ W1
    q.write(Tracked(b), x);  // ◀ W1
}

} // verus!
