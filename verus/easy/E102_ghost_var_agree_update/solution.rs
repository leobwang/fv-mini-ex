// E102 | Ghost view: agree, then update | 2-3 min | GhostVarAuth/GhostVar, Tracked(auth) taken out of an owned pair and put back, agree on a path without update
// GOAL
//   A bank balance is protected by a lock. While a thread holds the lock it owns the payload
//   p = (balance, Tracked(auth)): a u64 and the authority half auth of a ghost variable. The lock
//   promises lock_inv(p, id): auth has the ghost variable's id (a Loc, vstd's type for such names)
//   and auth@ is the balance. The thread keeps the other half, view (GhostVar<int>, same id).
//   Implement withdraw, the code that runs while the lock is held (the lock itself is not modelled):
//   take amt from the balance if it covers amt, and return (ok, new payload), where the new payload
//   satisfies lock_inv again. The spec speaks only about view, which running code cannot read: ok
//   says whether view@ covered amt, and view@ goes down by amt exactly when ok.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::resource::Loc;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};

verus! {

/* SKELETON · withdraw
  1. Take the payload apart with one `let`: the balance is an ordinary u64, the authority a
     proof-only variable that you now own.                                                      R1
  2. Before any test, make the authority agree with view. The test in step 3 reads the
     balance, and the spec asks about view@: only this connects them when nothing is written.   R2
  3. Test whether the balance covers amt.
       It does: update both ghost halves to the new balance (R3), and return true with a
       payload holding the new balance and the authority (R1).
       It does not: return false with the old balance and the authority. No update.
  Checkpoints. Without step 2: "postcondition not satisfied" on `r.0 == (old(view)@ >= amt)`.
  Without the update: the same error on `lock_inv(r.1, old(view).id())` and on the
  `final(view)@ == …` clause. With the update but the old balance in the returned payload: the
  same error on the lock_inv clause only.
*/
// BEGIN SPEC
spec fn lock_inv(p: (u64, Tracked<GhostVarAuth<int>>), id: Loc) -> bool {
    p.1@.id() == id && p.1@@ == p.0
}

fn withdraw(
    p: (u64, Tracked<GhostVarAuth<int>>),
    amt: u64,
    Tracked(view): Tracked<&mut GhostVar<int>>,
) -> (r: (bool, (u64, Tracked<GhostVarAuth<int>>)))
    requires
        lock_inv(p, old(view).id()),
    ensures
        lock_inv(r.1, old(view).id()),
        final(view).id() == old(view).id(),
        r.0 == (old(view)@ >= amt),
        final(view)@ == if r.0 { old(view)@ - amt } else { old(view)@ },
// END SPEC
{
    let (bal, Tracked(mut auth)) = p;
    // WHY: the else branch has no update, so only this ties its `false` to view@.
    proof { auth.agree(view); }
    if bal >= amt {
        proof { auth.update(view, bal - amt); }
        (true, (bal - amt, Tracked(auth)))
    } else {
        (false, (bal, Tracked(auth)))
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. You own the payload, so you can take the authority out, use it, and put it back (R1). The
    test reads the balance; what makes its answer an answer about view@ (R2)?
H2. Agree once, before the `if` (R2): the refusing path writes nothing, so no update tells you
    there what view@ is. On the paying path, update the two halves to the new balance (R3)
    and return that same balance next to the authority (R1).
H3. let (bal, Tracked(mut auth)) = p;   proof { auth.agree(view); }
    then `if bal >= amt`, with proof { auth.update(view, bal - amt); } in the first branch.
*/
