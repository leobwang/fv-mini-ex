/* Guide for E076 (Atomics with ghost state).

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
  - From a terminal: `tools/check-file verus/easy/E076_atomics_with_ghost_state/guide.rs` verifies
    the file as it stands; `tools/guide_sync.py -v verus E076` runs every experiment and prints
    what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Counter).
Assumed: Verus basics (fn, requires/ensures, u64, spec fn, proof fn, Ghost/Tracked), and E073
(GhostVarAuth/GhostVar: id, agree, update).
*/
use vstd::prelude::*;
use vstd::atomic_ghost::{AtomicU64, atomic_with_ghost};
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::resource::Loc;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// struct_with_invariants! declares a struct and a spec fn (here `ok`) that says: the struct's
// atomic field obeys the invariant written after `invariant on <field>`. In `is (v, g)`, v is the
// value stored in the atomic and g is the ghost value stored next to it.

// Even: an atomic u64 whose value is always even. Its ghost part is (): nothing.
struct_with_invariants!{
    pub struct Even {
        pub a: AtomicU64<_, (), _>,
    }

    pub open spec fn ok(&self) -> bool {
        invariant on a is (v: u64, g: ()) {
            v % 2 == 0
        }
    }
}

// Doubled: an atomic u64 that always holds twice the value of a ghost variable. The authority
// half g sits inside the atomic; whoever holds the fragment (same id) knows half the value.
// `with (id)` lets the invariant mention the struct's field id.
struct_with_invariants!{
    pub struct Doubled {
        pub a: AtomicU64<_, GhostVarAuth<int>, _>,
        pub id: Ghost<Loc>,
    }

    pub open spec fn ok(&self) -> bool {
        invariant on a with (id) is (v: u64, g: GhostVarAuth<int>) {
            g.id() == id@ && v as int == 2 * g@
        }
    }
}

// ==== Part R ==================================================================================

// R1 · `atomic_with_ghost!(&x.a => load(); ghost g => { ... })` changes the CONTEXT: it runs ONE
// atomic operation with the invariant opened around it. Inside the ghost block the invariant
// holds for the value read and for g, and what is known there stays known after the block. The
// plain method `e.a.load()` reads the same value but promises nothing about it.
fn r1_read(e: &Even) -> (r: u64)
    requires
        e.ok(),
    ensures
        r % 2 == 0,
{
    let r = e.a.load();
    // ? assert(r % 2 == 0);
    let r = atomic_with_ghost!(&e.a => load(); ghost g => { });  // ◀ R1
    r
}

// R2 · an operation that WRITES (store, swap, fetch_add, compare_exchange, ...) changes the GOAL
// LIST: at the end of the ghost block the invariant must hold again, for the new value and for g
// as the block left it. store(4) keeps the value even; store(3) does not. fetch_add(n) also has a
// precondition: the add must not overflow, and nothing bounds the value here.
// fetch_add_wrapping(n) has no such precondition, and an even value plus 2, wrapped around 2^64,
// is still even.
fn r2_write(e: &Even)
    requires
        e.ok(),
{
    atomic_with_ghost!(&e.a => store(4); ghost g => { });
    // ? atomic_with_ghost!(&e.a => store(3); ghost g => { });
    // ? atomic_with_ghost!(&e.a => fetch_add(2); ghost g => { });
    // ? atomic_with_ghost!(&e.a => fetch_add_wrapping(2); ghost g => { });
}

// ==== Part W ==================================================================================

// W1 · R1 + agree (E073): the ghost block is the one place where g, the authority, can be
// used. Agreeing it with a fragment you hold ties the value read to the fragment's value.
fn w1_read_half(d: &Doubled, Tracked(frag): Tracked<&GhostVar<int>>) -> (r: u64)
    requires
        d.ok(),
        frag.id() == d.id@,
    ensures
        r == 2 * frag@,
{
    atomic_with_ghost!(&d.a => load(); ghost g => {
        g.agree(frag);  // ◀ W1
    })
}

// W2 · R2 + update (E073): a write changes the value, so the ghost block must move g to match,
// or the invariant fails at the end of the block (the probe). Here the value becomes 0, so g
// and the fragment become 0 together, in one update.
fn w2_reset(d: &Doubled, Tracked(frag): Tracked<&mut GhostVar<int>>)
    requires
        d.ok(),
        old(frag).id() == d.id@,
    ensures
        final(frag).id() == old(frag).id(),
        final(frag)@ == 0,
{
    // ? atomic_with_ghost!(&d.a => store(0); ghost g => { });
    atomic_with_ghost!(&d.a => store(0); ghost g => { g.update(frag, 0); });  // ◀ W2
}

} // verus!
