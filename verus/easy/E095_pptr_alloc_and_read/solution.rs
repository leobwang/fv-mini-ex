// E095 | Allocate, write and read through a PPtr | 2-3 min | vstd::simple_pptr PPtr and PointsTo, PPtr::new, borrow, write, Tracked permission parameters
// GOAL
//   A PPtr<u64> p points to a heap cell. Using the cell needs its permission perm: PointsTo<u64>,
//   a ghost value passed as Tracked(perm). Spec code reads it with perm.pptr() (the pointer it is
//   for), perm.is_init() (the cell holds a value) and perm.value() (that value); old(perm) and
//   final(perm) are a `&mut` permission at the start and at the return. read(p) returns the value,
//   incr(p) adds 1 to it in place, and alloc_inc(x) allocates a new cell holding x + 1 and returns
//   the pointer with its permission (r.0 and r.1@).
//
// GUIDE
//   Entries R1–R5 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::simple_pptr::{PPtr, PointsTo};

verus! {

/* SKELETON · read
  1. One expression: borrow the cell through the permission and dereference it (R1). The two
     `requires` are exactly the two goals that borrow adds.
  Checkpoint (measured on the solution). The stub `0`: "postcondition not satisfied" on
  `r == perm.value()`.
*/
// BEGIN SPEC
fn read(p: PPtr<u64>, Tracked(perm): Tracked<&PointsTo<u64>>) -> (r: u64)
    requires
        perm.pptr() == p,
        perm.is_init(),
    ensures
        r == perm.value(),
// END SPEC
{
    *p.borrow(Tracked(perm))
}

/* SKELETON · incr
  1. Read the current value through the mutable permission: call read, lending perm to it as a
     shared permission (R3). The first two `requires` are read's two goals.
  2. Write the value plus 1 back through the same permission (R2). The bound in `requires` keeps
     `+ 1` from overflowing. After the write, the three `ensures` are write's own facts.
  Checkpoint (measured on the solution). Without the write: "postcondition not satisfied" on
  `final(perm).value() == old(perm).value() + 1` only; the other two clauses still hold.
*/
// BEGIN SPEC
fn incr(p: PPtr<u64>, Tracked(perm): Tracked<&mut PointsTo<u64>>)
    requires
        old(perm).pptr() == p,
        old(perm).is_init(),
        old(perm).value() < u64::MAX,
    ensures
        final(perm).pptr() == p,
        final(perm).is_init(),
        final(perm).value() == old(perm).value() + 1,
// END SPEC
{
    let v = read(p, Tracked(perm));
    p.write(Tracked(perm), v + 1);
}

/* SKELETON · alloc_inc
  1. Allocate a cell holding x, binding the permission mutably: `Tracked(mut perm)` (R4).
  2. Lend the permission to incr (R5). Afterwards you know what incr's `ensures` say.
  3. Return the pointer with the permission wrapped again (R4). W1 has the same shape.
  Checkpoints (measured on the solution). Without step 2: "postcondition not satisfied" on
  `r.1@.value() == x + 1` only. The stub `PPtr::new(0)` gives the same error.
*/
// BEGIN SPEC
fn alloc_inc(x: u64) -> (r: (PPtr<u64>, Tracked<PointsTo<u64>>))
    requires
        x < u64::MAX,
    ensures
        r.1@.pptr() == r.0,
        r.1@.is_init(),
        r.1@.value() == x + 1,
// END SPEC
{
    let (p, Tracked(mut perm)) = PPtr::new(x);
    incr(p, Tracked(&mut perm));
    (p, Tracked(perm))
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every access to the cell goes through p and its permission: borrow to read (R1), write to
    store (R2). alloc_inc allocates with PPtr::new (R4) and can reuse incr (R5).
H2. read is one borrow. incr calls read, passing its `&mut` permission as `Tracked(perm)` (R3),
    then writes the value plus 1. alloc_inc: PPtr::new(x), then incr on `Tracked(&mut perm)`,
    then return `(p, Tracked(perm))`.
H3. read: `*p.borrow(Tracked(perm))`.
    incr: `let v = read(p, Tracked(perm));`, then write `v + 1` with `p.write(Tracked(perm), …)`.
    alloc_inc: `let (p, Tracked(mut perm)) = PPtr::new(x);`, then call incr (W1's shape).
*/
