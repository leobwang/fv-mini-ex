/* Guide for E075 (Atomic invariant).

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
  - From a terminal: `tools/check-file verus/easy/E075_atomic_invariant/guide.rs` verifies the file
    as it stands; `tools/guide_sync.py -v verus E075` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no parity, no bump).
Assumed: Verus basics (fn, requires/ensures, u64, spec fn), and Tracked<&T> / Tracked<&mut T>
arguments that pass a ghost permission to an exec function (E072, Heap cell with a permission).
*/
use vstd::prelude::*;
use vstd::atomic::{PAtomicU64, PermissionU64};
use vstd::invariant::{AtomicInvariant, InvariantPredicate, open_atomic_invariant};

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// FloorPred: the constant k = (atomic id, floor). The box holds the permission of atomic k.0, and
// the atomic's value never drops below the ghost floor k.1.
pub struct FloorPred;

impl InvariantPredicate<(int, int), PermissionU64> for FloorPred {
    open spec fn inv(k: (int, int), v: PermissionU64) -> bool {
        v.view().patomic == k.0 && k.1 <= v.view().value
    }
}

// ==== Part R ==================================================================================

// R1 · `open_atomic_invariant!(inv => p => { ... })` changes the CONTEXT and the GOAL LIST. Inside
// the block, p is the permission the invariant holds, and inv.inv(p), i.e. FloorPred::inv(k, p),
// is known. At the end of the block inv.inv(p) is a goal again. The block may contain ghost code
// and exactly ONE atomic operation; a value assigned to an outer variable carries out what was
// known about it. (r starts at 0 here, so that commenting out the load gives a verifier error
// rather than Rust's "used binding isn't initialized".)
fn r1_open(a: &PAtomicU64, Tracked(inv): Tracked<&AtomicInvariant<(int, int), PermissionU64, FloorPred>>) -> (r: u64)
    requires
        inv.constant().0 == a.id(),
    ensures
        inv.constant().1 <= r,
{
    let mut r: u64 = 0;
    open_atomic_invariant!(inv => p => {
        // ? assert(inv.constant().1 <= p.view().value);
        r = a.load(Tracked(&p));  // ◀ R1
        // ? let s = a.load(Tracked(&p));
    });
    // ? assert(inv.constant().1 <= r);
    r
}

// R2 · `a.load(Tracked(&p))` has the GOAL a.id() == p.view().patomic: the permission must be for
// this atomic. The invariant says p is for atomic k.0, so a requires clause k.0 == a.id() closes
// the gap. Without it the block hands you some permission, for some atomic.
fn r2_which(a: &PAtomicU64, Tracked(inv): Tracked<&AtomicInvariant<(int, int), PermissionU64, FloorPred>>) -> (r: u64)
    requires
        inv.constant().0 == a.id(),  // ◀ R2
{
    let r;
    open_atomic_invariant!(inv => p => {
        // ? assert(p.view().patomic == a.id());
        r = a.load(Tracked(&p));
    });
    r
}

// R3 · a write through `Tracked(&mut p)` (store, swap, fetch_add_wrapping, ...) changes the
// CONTEXT: afterwards p holds the new value, and the operation's ensures say how it relates to the
// old one (swap returns the old value). The GOAL at the end of the block is then inv.inv(p) for
// the NEW value: write only what the invariant allows. Here k.1 <= v makes the swap safe.
fn r3_write(
    a: &PAtomicU64,
    Tracked(inv): Tracked<&AtomicInvariant<(int, int), PermissionU64, FloorPred>>,
    v: u64,
) -> (old: u64)
    requires
        inv.constant().0 == a.id(),
        inv.constant().1 <= v,
    ensures
        inv.constant().1 <= old,
{
    let mut old: u64 = 0;
    open_atomic_invariant!(inv => p => {
        old = a.swap(Tracked(&mut p), v);  // ◀ R3
        // ? assert(p.view().value == v);
        // ? assert(inv.inv(p));
    });
    old
}

// R3, the failing side: a block with no atomic operation is legal (it only looks). Uncomment the
// store: nothing keeps v above the floor, so the invariant cannot be shown at the end of the block.
fn r3_close(a: &PAtomicU64, Tracked(inv): Tracked<&AtomicInvariant<(int, int), PermissionU64, FloorPred>>, v: u64)
    requires
        inv.constant().0 == a.id(),
{
    open_atomic_invariant!(inv => p => {
        // ? a.store(Tracked(&mut p), v);
    });
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 twice: one atomic operation per block, but a function may open the same invariant
// again after the first block has closed. Each block hands out a fresh permission, so each value
// read gets its own fact. Two loads in ONE block are rejected (R1's second probe).
fn w1_two_reads(a: &PAtomicU64, Tracked(inv): Tracked<&AtomicInvariant<(int, int), PermissionU64, FloorPred>>) -> (r: (u64, u64))
    requires
        inv.constant().0 == a.id(),
    ensures
        inv.constant().1 <= r.0,
        inv.constant().1 <= r.1,
{
    let mut x: u64 = 0;
    let mut y: u64 = 0;
    open_atomic_invariant!(inv => p => {
        x = a.load(Tracked(&p));  // ◀ W1
    });
    open_atomic_invariant!(inv => p => {
        y = a.load(Tracked(&p));  // ◀ W1
    });
    // ? assert(x == y);
    (x, y)
}

} // verus!
