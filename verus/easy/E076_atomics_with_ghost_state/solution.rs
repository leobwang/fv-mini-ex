// E076 | Atomics with ghost state | 2-3 min | atomic_with_ghost!, struct_with_invariants!, vstd::atomic_ghost::AtomicU64, GhostVar
// GOAL
//   A Counter is a shared atomic u64 c plus a ghost id. Its wf() is an invariant on c: the ghost
//   authority g (GhostVarAuth<int>, E073) has that id and g@ == the value in c. A thread that
//   holds the fragment view (GhostVar<int>, same id) therefore knows the counter's value: view@.
//   Implement get (return the value; it is view@) and incr (add one; view@ goes up by one), each
//   with one atomic_with_ghost! block (ops: load, store, swap, fetch_add, compare_exchange, ...).
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::atomic_ghost::{AtomicU64, atomic_with_ghost};
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::resource::Loc;

verus! {

// The macro is called by its full path, so that no macro of the same name defined elsewhere in
// this file can replace it. new_counter is complete: it shows how a Counter is built.
// BEGIN SPEC
::vstd::prelude::struct_with_invariants!{
    pub struct Counter {
        pub c: AtomicU64<_, GhostVarAuth<int>, _>,
        pub id: Ghost<Loc>,
    }

    pub open spec fn wf(&self) -> bool {
        invariant on c with (id) is (v: u64, g: GhostVarAuth<int>) {
            g.id() == id@ && g@ == v as int
        }
    }
}

fn new_counter() -> (r: (Counter, Tracked<GhostVar<int>>))
    ensures
        r.0.wf(),
        r.1@.id() == r.0.id@,
        r.1@@ == 0,
{
    let tracked (auth, view) = GhostVarAuth::<int>::new(0);
    let ghost id = auth.id();
    let c = AtomicU64::new(Ghost(Ghost(id)), 0, Tracked(auth));
    (Counter { c, id: Ghost(id) }, Tracked(view))
}
// END SPEC

/* SKELETON · get
  1. One atomic_with_ghost! block around a load of ctr.c. Inside its ghost block the invariant
     holds for the value read and for g, the authority.                                        R1
  2. In the ghost block, tie the value to view: view and g have the same id, so one E073 call
     makes the verifier know g@ == view@.                                                      W1
  Checkpoints. Without step 2: "postcondition not satisfied" on `r == view@`. With the plain
  method ctr.c.load() instead of the macro: the same error (that method promises nothing about
  the value).
*/
// BEGIN SPEC
fn get(ctr: &Counter, Tracked(view): Tracked<&GhostVar<int>>) -> (r: u64)
    requires
        ctr.wf(),
        view.id() == ctr.id@,
    ensures
        r == view@,
// END SPEC
{
    atomic_with_ghost!(&ctr.c => load(); ghost g => {
        g.agree(view);
    })
}

/* SKELETON · incr
  1. One atomic_with_ghost! block around fetch_add(1) on ctr.c.                                R1
  2. At the end of the ghost block the invariant must hold again, for the NEW value. The value
     went up by one, so move g and view up by one together (the E073 call that writes).        R2
     That call also tells the verifier the old value was view@, and view@ < 1000 (the requires)
     is what proves that the add cannot overflow.
  Checkpoints. Without step 2, three errors: "Cannot show invariant holds at end of block" and
  "precondition not satisfied" (the add may overflow) on the atomic_with_ghost! line, and
  "postcondition not satisfied" on `final(view)@ == old(view)@ + 1`. With the ghost value
  moved by 2 instead of 1: the first and the last of those.
*/
// BEGIN SPEC
fn incr(ctr: &Counter, Tracked(view): Tracked<&mut GhostVar<int>>)
    requires
        ctr.wf(),
        old(view).id() == ctr.id@,
        old(view)@ < 1000,
    ensures
        final(view).id() == old(view).id(),
        final(view)@ == old(view)@ + 1,
// END SPEC
{
    atomic_with_ghost!(&ctr.c => fetch_add(1); ghost g => {
        g.update(view, view@ + 1);
    });
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The plain methods of AtomicU64 promise nothing about the value. Open the invariant with
    atomic_with_ghost! (R1); its ghost block is where g, the authority, is in your hands.
H2. get: load, and in the ghost block agree g with view (W1). incr: fetch_add(1), and in the
    ghost block update g and view to the new value, or the invariant fails at the end of the
    block (R2, W2).
H3. get:  atomic_with_ghost!(&ctr.c => load(); ghost g => { g.agree(view); })
    incr: the same shape with fetch_add(1); and { g.update(view, view@ + 1); } as the block.
*/
