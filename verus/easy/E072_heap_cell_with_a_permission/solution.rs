// E072 | Heap cell with a permission | 2-3 min | PPtr, PointsTo, Tracked<&mut T>, into_inner
// GOAL
//   A PPtr<u64> p is a plain heap address. Reading or writing its cell needs a ghost permission
//   perm: PointsTo<u64>, where perm.pptr() is the cell it covers, perm.is_init() says the cell
//   holds a value, and perm.value() is that value. old(perm) / final(perm) are the permission at
//   entry / exit. incr adds 1 to the cell. bump_twice_and_free adds 2 with two incr calls, then
//   frees the cell and returns its last value.
//   The check does not see the writes and the free in bump_twice_and_free, only the returned number:
//   a body that reads the cell and adds 2 passes too.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::simple_pptr::{PPtr, PointsTo};

verus! {

/* SKELETON · incr
  1. Read the cell: p.read(Tracked(&*perm)), a shared reborrow of the &mut permission.     R1, R2
  2. Write the value + 1 back: p.write(Tracked(perm), …). The requires rule out overflow.      R2
  Checkpoints. Without the write: "postcondition not satisfied" on the clause
  final(perm).value() == old(perm).value() + 1 (the cell and is_init are unchanged).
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
    let x = p.read(Tracked(&*perm));
    p.write(Tracked(perm), x + 1);
}

/* SKELETON · bump_twice_and_free
  1. Take the permission into a mutable tracked variable: let tracked mut perm = perm;         R3
  2. Lend it to incr twice: incr(p, Tracked(&mut perm));                                        R3
  3. Free the cell and get its value: p.into_inner(Tracked(perm)) (this consumes perm).        R3
  Checkpoints. With only one incr call: "postcondition not satisfied" on
  r == perm.value() + 2 (in the ensures, perm is the permission as passed in).
*/
// BEGIN SPEC
fn bump_twice_and_free(p: PPtr<u64>, Tracked(perm): Tracked<PointsTo<u64>>) -> (r: u64)
    requires
        perm.pptr() == p,
        perm.is_init(),
        perm.value() < u64::MAX - 1,
    ensures
        r == perm.value() + 2,
// END SPEC
{
    // WHY: perm arrives by value; lending it as &mut needs a mutable tracked binding.
    let tracked mut perm = perm;
    incr(p, Tracked(&mut perm));
    incr(p, Tracked(&mut perm));
    p.into_inner(Tracked(perm))
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. incr: read the cell, then write. bump_twice_and_free: incr needs a &mut permission, but
    perm arrives by value (R3).
H2. Inside incr, perm is a &mut: pass Tracked(&*perm) to read and Tracked(perm) to write (R2).
    In bump_twice_and_free, rebind perm as a mutable tracked variable, lend it with
    Tracked(&mut perm), then give it up to into_inner (R3).
H3. incr starts with  let x = p.read(Tracked(&*perm));  and then writes x + 1.
    bump_twice_and_free starts with  let tracked mut perm = perm;  and ends with
    p.into_inner(Tracked(perm)).
*/
