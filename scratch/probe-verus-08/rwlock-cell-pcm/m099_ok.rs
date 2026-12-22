use vstd::prelude::*;
use vstd::rwlock::{RwLock, RwLockPredicate};
use vstd::resource::Loc;
use vstd::resource::ghost_var::{GhostVarAuth, GhostVar};
verus! {
type BankV = (u64, u64, Tracked<GhostVarAuth<(int, int)>>);
pub struct Bank { pub id: Loc, pub total: int }
impl RwLockPredicate<(u64, u64, Tracked<GhostVarAuth<(int, int)>>)> for Bank {
    open spec fn inv(self, v: (u64, u64, Tracked<GhostVarAuth<(int, int)>>)) -> bool {
        &&& v.2@.id() == self.id
        &&& v.2@@ == (v.0 as int, v.1 as int)
        &&& v.0 + v.1 == self.total
        &&& self.total <= u64::MAX
    }
}
fn transfer(l: &RwLock<BankV, Bank>, amt: u64, Tracked(view): Tracked<&mut GhostVar<(int, int)>>) -> (ok: bool)
    requires old(view).id() == l.pred().id,
    ensures
        final(view).id() == old(view).id(),
        ok == (old(view)@.0 >= amt),
        ok ==> final(view)@ == (old(view)@.0 - amt, old(view)@.1 + amt),
        !ok ==> final(view)@ == old(view)@,
{
    let ((a, b, Tracked(mut auth)), handle) = l.acquire_write();
    proof { auth.agree(view); }
    if a >= amt {
        proof { auth.update(view, (a - amt, b + amt)); }
        handle.release_write((a - amt, b + amt, Tracked(auth)));
        true
    } else {
        handle.release_write((a, b, Tracked(auth)));
        false
    }
}
fn client() {
    let tracked (a, mut f) = GhostVarAuth::<(int, int)>::new((10, 0));
    let l = RwLock::<BankV, Bank>::new((10, 0, Tracked(a)), Ghost(Bank { id: a.id(), total: 10 }));
    let ok = transfer(&l, 4, Tracked(&mut f));
    assert(ok && f@ == (6int, 4int));
}
}
