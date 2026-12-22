// E099 | Hand back a thread's promise | 2-3 min | vstd::thread::spawn, PointsTo moved through a thread, closure ensures, JoinHandle::predicate
// GOAL
//   A heap cell at address p: PPtr<u64> may be read or written only by whoever owns its ghost
//   permission perm: PointsTo<u64> (perm.pptr() is the cell it covers, perm.is_init() says the cell
//   holds a value, perm.value() is that value). double_in_thread(p, perm) starts a thread that owns
//   perm, doubles the number in the cell in place, and gives the permission back as its result t (a
//   Tracked value; t@ is the permission inside). It returns the thread's JoinHandle h, and
//   h.predicate(t) is what is promised about any t the thread returns. double_via_thread is given:
//   it joins the thread (waits for its result) and uses that promise to read the cell again.
//
// GUIDE
//   Entries R1–R2 and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::simple_pptr::{PPtr, PointsTo};
use vstd::thread::{spawn, JoinHandle};

verus! {

/* SKELETON · double_in_thread
  1. Keep the one spawn call and its `move` closure. In the closure body, rebind the
     permission so that the thread can change it: let tracked mut mine = perm;                 R1
  2. Read the cell with mine, write the sum of the number with itself, and return
     Tracked(mine). The requires hold inside the closure too: no overflow.                 R1, R2
  3. Between the closure's result type and its body, add an ensures: which cell t@ covers,
     that the cell holds a value, and which value (perm still means the permission as it
     was passed in).                                                                           R2
  Checkpoints. Without the closure's ensures: "postcondition not satisfied" on the
  forall … h.predicate(t) clause, with ✘ on all three parts in the tree. With the ensures but no
  write: "unable to prove post-condition of closure" on the closure's clause about t@.value().
  Writing with &mut perm instead of mine: "Verus does not currently support closures capturing a
  mutable reference".
*/
// BEGIN SPEC
fn double_in_thread(p: PPtr<u64>, Tracked(perm): Tracked<PointsTo<u64>>) -> (h: JoinHandle<
    Tracked<PointsTo<u64>>,
>)
    requires
        perm.pptr() == p,
        perm.is_init(),
        perm.value() <= u32::MAX,
    ensures
        forall|t: Tracked<PointsTo<u64>>| #[trigger]
            h.predicate(t) ==> t@.pptr() == p && t@.is_init() && t@.value() == 2 * perm.value(),
// END SPEC
{
    spawn(
        move || -> (t: Tracked<PointsTo<u64>>)
            ensures
                t@.pptr() == p,
                t@.is_init(),
                t@.value() == 2 * perm.value(),
        {
            // WHY: a closure cannot take &mut of a captured variable, so give the thread its own.
            let tracked mut mine = perm;
            let x = p.read(Tracked(&mine));
            p.write(Tracked(&mut mine), x + x);
            Tracked(mine)
        },
    )
}

// Given: what the promise buys. Without the permission from the thread, p could not be read again.
// None means that the thread failed: then nothing is known, and the permission is lost.
// BEGIN SPEC
fn double_via_thread(x: u32) -> (r: Option<u64>)
    ensures
        r matches Some(v) ==> v == 2 * x,
{
    let (p, Tracked(perm)) = PPtr::new(x as u64);
    let h = double_in_thread(p, Tracked(perm));
    match h.join() {
        Ok(t) => {
            let Tracked(back) = t;
            Some(p.into_inner(Tracked(back)))
        },
        Err(_) => None,
    }
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The caller learns nothing about the thread except the closure's ensures (R2). The stub's
    closure has none, and it hands the permission back without touching the cell.
H2. The thread owns perm but must rebind it before it can write (R1). Promise three things about
    the returned permission: the cell it covers, is_init, and the new value in terms of
    perm.value() (R2). W1 has the same shape.
H3. ensures t@.pptr() == p, t@.is_init(), t@.value() == 2 * perm.value(),
    body: let tracked mut mine = perm; let x = p.read(Tracked(&mine));
          p.write(Tracked(&mut mine), x + x); Tracked(mine)
*/
